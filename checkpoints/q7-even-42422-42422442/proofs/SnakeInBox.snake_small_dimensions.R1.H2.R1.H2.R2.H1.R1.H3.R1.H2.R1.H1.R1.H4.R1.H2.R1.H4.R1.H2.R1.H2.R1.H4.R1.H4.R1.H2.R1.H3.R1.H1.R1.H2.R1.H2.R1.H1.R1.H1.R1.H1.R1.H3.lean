import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012347
namespace Cert012347
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012347
namespace Q7.Orbit012347
open Cert012347
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539273) (lf 9002947947960004640806) (lf 57349)) (node (lf 127005875314855) (lf 8265006119719660945432) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 9371954907919625748556) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 17181376524) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370119) (lf 3441023) (lf 1062957271447273520) (lf 110511187370119)) (node (lf 59926403915789) (lf 9371900839435329765406) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 2097235) (lf 15772278987) (lf 15772278987)) (node (lf 7449960491) (lf 6936714443421567451156) (lf 7449960491) (lf 7449960491))) (node (node (lf 26939175837705) (lf 12483584058) (lf 8781532987974186729532) (lf 26939175837705)) (node (lf 1387172460931350548) (lf 864793387331960878) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 14027432081) (lf 12349145096) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 12751192112) (lf 2023543) (lf 2023543))) (node (node (lf 972861642219094152) (lf 8264961079325340647440) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575931) (lf 7600923351756606799930) (lf 4362575931) (lf 4362575931)) (node (lf 14564368537) (lf 140747420631052) (lf 14564368537) (lf 14564368537)) (node (lf 3457297) (lf 801730896981262372) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3539285) (lf 828760199379959850) (lf 1335443)) (node (lf 57727649128485) (lf 116558433779736) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172896167502018) (lf 15033368672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 140753461166092) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399556) (lf 1144003925751349272) (lf 882806693980307506) (lf 7379454317793767399556)) (node (lf 34637904994343) (lf 100066832859176) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132676) (lf 140752455024682) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726061) (lf 9002812830075578630164) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422724115) (lf 14228414548) (lf 1153035866970128452) (lf 3422724115)) (node (lf 105015642841255) (lf 109959216431150) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974708232082422267924) (lf 828753600028393480) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988264484952) (lf 13154844740) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12550627467) (lf 109960827043856) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 113262180548666) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 90163174998028) (lf 1810635) (lf 1810635)) (node (lf 3178789) (lf 1044936279626416164) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 8707746001783609655338) (lf 13221568645)) (node (lf 1044936279962452104) (lf 1008893184392413214) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259987013) (lf 122606552645644) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 828753600431046670) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797121270329483274) (lf 837761900606865448) (lf 1153051258925187122) (lf 9887797121270329483274)) (node (lf 26941189333009) (lf 9371864816135868874792) (lf 26941189333009) (lf 26941189333009)) (node (lf 8191291231262545068174) (lf 129756533555308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960233) (lf 12349374500) (lf 16040960233) (lf 16040960233))) (node (node (lf 10268876933) (lf 6862873421732043227152) (lf 10268876933) (lf 10268876933)) (node (lf 864792845495894168) (lf 15033172014) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778263) (lf 1044936277747367944) (lf 778263) (lf 778263)) (node (lf 141304358985967) (lf 127556100358206) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 105014032031887) (lf 7526983234382605828120) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117051) (lf 9371846814931498893376) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305045) (lf 140748628738060) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 1153051257985663012) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208417415) (lf 3342703) (lf 103366441533488) (lf 11208417415)) (node (lf 26941055131661) (lf 837756400163045406) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 14161313828) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755017) (lf 9003083042754686468110) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113810124972175) (lf 13087211566) (lf 1062963873617641552) (lf 113810124972175)) (node (lf 1089973376418857106) (lf 102266124582956) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12396644407632368042000) (lf 747672307484426248) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7852679219) (lf 129753513033766) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282224791) (lf 8264898028930557345808) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648939) (lf 9371810780636921724982) (lf 103916399648939) (lf 103916399648939)) (node (lf 1630359) (lf 1153049057083326472) (lf 1630359) (lf 1630359)) (node (lf 3195139) (lf 134156257230956) (lf 3195139) (lf 3195139))) (node (node (lf 3020234789) (lf 83570937151512) (lf 3020234789) (lf 3020234789)) (node (lf 1441187619047702576) (lf 123158187999296) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12986944728738600517712) (lf 127550328537100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 8560090982201348735014) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1153051258119880742) (lf 1106053)) (node (lf 1035927981128999074) (lf 7822320290746845429784) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 46734412161093) (lf 116562057658446) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 140750239547404) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499205) (lf 878296495001272336) (lf 1098992666072973360) (lf 110510650499205)) (node (lf 130304812884139) (lf 1144001175227400222) (lf 130304812884139) (lf 130304812884139)) (node (lf 1679437) (lf 122606552743972) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 1153011674492731412) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389073414974177288) (lf 918844288233209928) (lf 8781695117560772362300) (lf 10035389073414974177288)) (node (lf 11437512784544503578662) (lf 102262634922030) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101206673) (lf 127552476479496) (lf 15101206673) (lf 15101206673)) (node (lf 8523800631) (lf 15838576688) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878684850651272) (lf 7527109330774125920272) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115557187757) (lf 9371810782835944980538) (lf 106115557187757) (lf 106115557187757)) (node (lf 1008925627771322520) (lf 393228) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3375385) (lf 936838887815643172) (lf 3375385) (lf 3375385)))) (node (node (node (lf 872488965) (lf 3490135) (lf 1153019372550635562) (lf 872488965)) (node (lf 92919941079177) (lf 10201530392) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 14966390792) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 91268994875406) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 107212987285534) (lf 1098979476094484530) (lf 2885804043)) (node (lf 61026184060943) (lf 102265856147496) (lf 61026184060943) (lf 61026184060943)) (node (lf 1062970472097464516) (lf 127558314950704) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 936849887495585812) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013707411) (lf 15033720928) (lf 9003056057440805912656) (lf 12013707411)) (node (lf 105015642742935) (lf 1008918473160097838) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 1153014972222357512) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816755) (lf 15973417070) (lf 17114816755) (lf 17114816755))) (node (node (lf 14765211796) (lf 918813496874467344) (lf 14765211796) (lf 14765211796)) (node (lf 34638576148527) (lf 9371900854828492554298) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826971) (lf 882795691481792524) (lf 1826971) (lf 1826971)) (node (lf 3309861) (lf 140749837729828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 882795696851320965) (lf 3178857) (lf 1153049059365027882) (lf 882795696851320965)) (node (lf 90068884478223274941366282) (lf 7084369466302363254814) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 14966784012) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 936826793187737614) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603766799) (lf 1144021519011135528) (lf 936852088934760508) (lf 25840603766799)) (node (lf 35737416572945) (lf 116559507521576) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 17181696184) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 127554355527716) (lf 16040927441) (lf 16040927441))) (node (node (lf 954846693886673028) (lf 6198817656675055681552) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532782744) (lf 7084387493895012302902) (lf 105565532782744) (lf 105565532782744)) (node (lf 103367511432038938879508502) (lf 7674692286165279014920) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 140204578824383) (lf 114362363281476) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999903581552459918) (lf 711652312061558808) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015911309471) (lf 112163071557696) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810645) (lf 846770192460890124) (lf 1810645) (lf 1810645)) (node (lf 3391797) (lf 6567806593440074252326) (lf 3391797) (lf 3391797)))) (node (node (node (lf 22541666164743) (lf 3408249) (lf 129754720993328) (lf 22541666164743)) (node (lf 59926403964965) (lf 7600923336363444011038) (lf 59926403964965) (lf 59926403964965)) (node (lf 7969930299079227113608) (lf 1826864) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 9932505108) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600770206283894702214) (lf 1597486) (lf 1071984267011932264) (lf 7600770206283894702214)) (node (lf 7852236851) (lf 113261241024556) (lf 7852236851) (lf 7852236851)) (node (lf 114912858316945) (lf 1044909887320064008) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577880243) (lf 11408900138) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 774698308798349328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001394393259) (lf 8265069186607118663734) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288981) (lf 9529573388) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 17181868148) (lf 3350935) (lf 3350935))) (node (node (lf 774711505958748292) (lf 7527091320773662916632) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 175926223011888) (lf 112163608428616) (lf 175926223011888) (lf 175926223011888)) (node (lf 9445746397716005191888) (lf 101167015542796) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522881) (lf 936849888703545382) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 101166478655530) (lf 1597573)) (node (lf 1384489) (lf 8265060162915189489688) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 1144027563506466894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1062963868517138444) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 1008913528579162128) (lf 140753058463792) (lf 110511187435657)) (node (lf 129753983303844) (lf 837761893560336424) (lf 129753983303844) (lf 129753983303844)) (node (lf 59928820162573) (lf 1044951123033391140) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 8707628896098669903892) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059465) (lf 927853686511222860) (lf 7674728344649111994430) (lf 114908697059465)) (node (lf 101717107957927) (lf 927847081589604398) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 17180983304) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 12349489202) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302683) (lf 7379562399781945344016) (lf 1302683) (lf 1302683)) (node (lf 105565801365676) (lf 900822188109135930) (lf 105565801365676) (lf 105565801365676)) (node (lf 761883) (lf 13153894412) (lf 761883) (lf 761883)) (node (lf 3490073) (lf 140748494602276) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1098979475557613610) (lf 1409392645)) (node (lf 101716168319113) (lf 756691606870229022) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893181639) (lf 122607895642120) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 103363622961166) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476885643) (lf 1008913529518686238) (lf 8560136024794692288562) (lf 11476885643)) (node (lf 61027123585067) (lf 8265006128515753967656) (lf 61027123585067) (lf 61027123585067)) (node (lf 100948774286038799349235726) (lf 950367285460631602) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503584176538450182190) (lf 9002857866071852417044) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1220629) (lf 1335416) (lf 9003083092232709718120) (lf 1220629)) (node (lf 9076653869361651925142) (lf 1008919572671741998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9002984002601856041108) (lf 1044909887320358920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846250171) (lf 107764756545596) (lf 16846250171) (lf 16846250171))) (node (node (lf 14765490324) (lf 116557896908816) (lf 14765490324) (lf 14765490324)) (node (lf 69823216705583) (lf 12483231802) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056395) (lf 140748494503948) (lf 2056395) (lf 2056395)) (node (lf 3227943) (lf 1153024869706203172) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 1153055656434892842) (lf 4764852231)) (node (lf 837764100167843978) (lf 100066161770526) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135164195684672269221896) (lf 134154579509260) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 882806691564388366) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794823) (lf 11543085091) (lf 1098982775032021054) (lf 43432789794823)) (node (lf 1466419) (lf 11275272232) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 1099005866588143720) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248919761) (lf 17181212708) (lf 17248919761) (lf 17248919761))) (node (node (lf 3691241495) (lf 7084261372214724771856) (lf 3691241495) (lf 3691241495)) (node (lf 67623924949035) (lf 837769594302578742) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023641) (lf 7231979435594699227144) (lf 2023641) (lf 2023641)) (node (lf 9445881518900173848766) (lf 127557308317776) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 319523) (lf 7084306412609045069848) (lf 319523) (lf 319523)) (node (lf 864796144299327646) (lf 927847084408291392) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1040479) (lf 1062942977795899404) (lf 1040479) (lf 1040479)) (node (lf 3408183) (lf 801731996492890150) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40134926016521) (lf 3506553) (lf 882808885621522480) (lf 40134926016521)) (node (lf 33538393350181) (lf 9371810767442782191646) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443753096) (lf 1728696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257833) (lf 104463537258516) (lf 15638257833) (lf 15638257833))) (node (node (lf 927828394254614662) (lf 954870335600754742) (lf 1099008063799459948) (lf 927828394254614662)) (node (lf 4093943829) (lf 11543707692) (lf 4093943829) (lf 4093943829)) (node (lf 15101206735) (lf 78074452492296) (lf 15101206735) (lf 15101206735)) (node (lf 8121131109) (lf 107763548586026) (lf 8121131109) (lf 8121131109))) (node (node (lf 1261056275853246472) (lf 864770297587679248) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 138001260109995) (lf 9371900852629469298742) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 140747017928716) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 1153012775078117412) (lf 3178765) (lf 3178765))) (node (node (lf 1026915284114751620) (lf 7527109335172172431384) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197728441) (lf 123158724870216) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564909264) (lf 140749434142732) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227973) (lf 140749837746214) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1044928579018031146) (lf 1597575)) (node (lf 26940786663433) (lf 927825094175735832) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111478853765) (lf 9371954912317672259668) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 1099005860212703244) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379382255801213173892) (lf 918841536568459288) (lf 140753461166128) (lf 7379382255801213173892)) (node (lf 26941189349415) (lf 92367030173736) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344237589254090412032012) (lf 140751649669156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 1098959680723877908) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13959831694) (lf 112163273244748) (lf 1153035866567475262) (lf 13959831694)) (node (lf 105015777091735) (lf 12885426222) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 8560027915313891016712) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466164312) (lf 134152364916786) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579283) (lf 105562780467216) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 8265060181606887161914) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007643) (lf 15972810764) (lf 1007643) (lf 1007643)) (node (lf 3440927) (lf 9002812838871671652388) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 1153024870108856362) (lf 4630683653)) (node (lf 828755251310133384) (lf 837756396002197534) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893165191) (lf 116008409006092) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 129751902421006) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217707533) (lf 1144021518340046878) (lf 1153035865762168882) (lf 42334217707533)) (node (lf 26941189365801) (lf 9371846801737359360040) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858300559) (lf 140749434413106) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718439) (lf 1153055654958497812) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182981044251920580612) (lf 17047249022) (lf 1153055660998295662) (lf 10182981044251920580612)) (node (lf 106115288719529) (lf 116556286296110) (lf 106115288719529) (lf 106115288719529)) (node (lf 974937) (lf 9002812823478508863496) (lf 974937) (lf 974937)) (node (lf 14093884496544902398014) (lf 134153036005436) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10551960982613777399830) (lf 139647641436176) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216672799) (lf 7822320312737077985344) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 882796790993436684) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 8781587017975575740452) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 1062947375842476080) (lf 13355786375)) (node (lf 1053944578863022218) (lf 7527109338470707314718) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 110514274869385) (lf 950367283447365652) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 7674701296663068655630) (lf 16577781927) (lf 16577781927))) (node (node (lf 87420906365067) (lf 100066497314862) (lf 1071964475802632260) (lf 87420906365067)) (node (lf 133603213631667) (lf 94566053429292) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535388905489) (lf 140753864646772) (lf 44535388905489) (lf 44535388905489)) (node (lf 140753462198480) (lf 103365233573926) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 12282175639) (lf 9371657637358869921808) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 7527136373262611120182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728663) (lf 8560226073697495678984) (lf 1728663) (lf 1728663)) (node (lf 141304358772929) (lf 17181573200) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1368227) (lf 837753097467314200) (lf 1368227) (lf 1368227)) (node (lf 1144019871287656606) (lf 954868682172563520) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2089183) (lf 12348424204) (lf 2089183) (lf 2089183)) (node (lf 3359035) (lf 1062940778772693030) (lf 3359035) (lf 3359035)))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 140750105313328) (lf 84122371432583)) (node (lf 59927477755949) (lf 7822347315643144585246) (lf 59927477755949) (lf 59927477755949)) (node (lf 5302214667) (lf 13959323728) (lf 5302214667) (lf 5302214667)) (node (lf 1049465172316979368) (lf 17181081620) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44531361898509) (lf 1144021519950659638) (lf 140753864425588) (lf 44531361898509)) (node (lf 1387141673934684180) (lf 900819985864507438) (lf 1387141673934684180) (lf 1387141673934684180)) (node (lf 14027432137) (lf 91268592222216) (lf 14027432137) (lf 14027432137)) (node (lf 16443654356) (lf 17181261866) (lf 16443654356) (lf 16443654356))) (node (node (lf 119307280490633) (lf 1143993478645399568) (lf 119307280490633) (lf 119307280490633)) (node (lf 9224227824150619963546) (lf 12214796342) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973286937) (lf 101165002031116) (lf 5973286937) (lf 5973286937)) (node (lf 3326221) (lf 7674611236765148987428) (lf 3326221) (lf 3326221))) (node (node (lf 88859811120685952419553314) (lf 102264782405656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140750441922744) (lf 113263388508236) (lf 140750441922744) (lf 140750441922744)) (node (lf 106994141370981130044981282) (lf 127555697704972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375433) (lf 8560172046994641551398) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 1153035864956862502) (lf 90117)) (node (lf 127004935774343) (lf 864774699392434200) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 13691191372) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 936852081955274764) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111943) (lf 3473791) (lf 140750642249776) (lf 110512261111943)) (node (lf 59927477723149) (lf 123155906297886) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 2097247) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 7231862348601457147924) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 13087752250) (lf 1153029269363392572) (lf 44531361882121)) (node (lf 1499191) (lf 900822184887795758) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 103363220307976) (lf 15101206729) (lf 15101206729)) (node (lf 8121147507) (lf 13153894448) (lf 8121147507) (lf 8121147507))) (node (node (lf 972878684850667668) (lf 100065222246416) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738222026797) (lf 8265006138411358617658) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272265) (lf 11006148620) (lf 15101272265) (lf 15101272265)) (node (lf 3522833) (lf 101166076002340) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597587) (lf 3359063) (lf 7010564482205951082538) (lf 1597587)) (node (lf 57727112224777) (lf 9371900836136794882072) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 1144037459111116896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 140753863868428) (lf 7315693637) (lf 7315693637))) (node (node (lf 1138699) (lf 1144021517937393688) (lf 936849889508851762) (lf 1138699)) (node (lf 26941189316623) (lf 9371765736944066543656) (lf 26941189316623) (lf 26941189316623)) (node (lf 990906280989769924) (lf 14161477680) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15906676941) (lf 1153019371074240532) (lf 15906676941) (lf 15906676941))) (node (node (lf 82814444134824463330082835) (lf 14228676692) (lf 1153051260133146692) (lf 82814444134824463330082835)) (node (lf 105015642841239) (lf 13422362670) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 6936723444023752441864) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988130267224) (lf 13960151120) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12684845205) (lf 9371846788543219826704) (lf 12684845205) (lf 12684845205)) (node (lf 35738356146207) (lf 8265096210403906191418) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056413) (lf 801730896981164044) (lf 2056413) (lf 2056413)) (node (lf 3195173) (lf 1062950678135930916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 1153029268155433002) (lf 11074183301)) (node (lf 32438747504683) (lf 10603577374) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 122606686879756) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 828755799454334990) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270128132100) (lf 900827139132686376) (lf 1153052358436831282) (lf 9887797121270128132100)) (node (lf 35737416622097) (lf 8265069178910537269288) (lf 35737416622097) (lf 35737416622097)) (node (lf 8781650092566125297806) (lf 129757338861676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248936173) (lf 103365099356196) (lf 17248936173) (lf 17248936173))) (node (node (lf 14295441557) (lf 7084234350616960499728) (lf 14295441557) (lf 14295441557)) (node (lf 105565532897448) (lf 983086) (lf 105565532897448) (lf 105565532897448)) (node (lf 974919) (lf 1098979473275912200) (lf 974919) (lf 974919)) (node (lf 141304358985919) (lf 129755123646526) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 105014031999119) (lf 7600770210677578252312) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691372703) (lf 7600977398250670227520) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 93461709930508) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 9003083054849314373668) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 104465953177648) (lf 13356032135)) (node (lf 59926672416811) (lf 102265185058846) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502109321) (lf 14966620196) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500738633) (lf 1153055654555844622) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113810124955787) (lf 376867) (lf 1071971072872398928) (lf 113810124955787)) (node (lf 8929061901273685835922) (lf 105564659515436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 74770012012552) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577896691) (lf 130853024677926) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 92368640737296) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 109963377180726) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023575) (lf 1153051256106614792) (lf 2023575) (lf 2023575)) (node (lf 3227907) (lf 17181802604) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 10200924184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 175926223028284) (lf 12885884992) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457348696) (lf 129749620228108) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440961) (lf 8781451911086266007590) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 9003083055948826001446) (lf 1138821)) (node (lf 1035920284480454790) (lf 109961363914776) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 97926681115943860034904130) (lf 1008919574282502222) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 1044942872669356044) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325701) (lf 107212047761424) (lf 140751447654448) (lf 92919001325701)) (node (lf 130304812884133) (lf 139648580960286) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388921925) (lf 116010826104868) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 747678905225494548) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750796) (lf 927851487487967304) (lf 1153049060572987452) (lf 10035389090457605750796)) (node (lf 11437512784544503578646) (lf 12482723886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8265082710607389065360) (lf 129751499767816) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783987) (lf 15972810800) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 7822257235954015617040) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 7527172404258653405242) (lf 12953559227) (lf 12953559227)) (node (lf 778333) (lf 11945787404) (lf 778333) (lf 778333)) (node (lf 3408153) (lf 1044925280483147812) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 882806693443436586) (lf 1409359877)) (node (lf 128104447402149) (lf 1143997876692516888) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 950349690455752712) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 9529851918) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403045515) (lf 819744752982736926) (lf 140749837844530) (lf 10403045515)) (node (lf 34637770743847) (lf 9371783751342576058408) (lf 34637770743847) (lf 34637770743847)) (node (lf 1062970472298815684) (lf 17181696048) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1957999) (lf 1062950677062189076) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 15033172035) (lf 1153052360450097232) (lf 12013723795)) (node (lf 135802505322663) (lf 112158239719470) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406084) (lf 101164196954120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114816747) (lf 16376070260) (lf 17114816747) (lf 17114816747))) (node (node (lf 120958896783508) (lf 112159850332176) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638576148511) (lf 1008908579166224442) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 936838887815544844) (lf 1728715) (lf 1728715)) (node (lf 3326245) (lf 7674692301558441803812) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 9003074050948594499626) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 7822239229252087496734) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120437257) (lf 122608297689100) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1098956382188994574) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789811215) (lf 107213926809644) (lf 1044938479991849020) (lf 43432789811215)) (node (lf 11215908654132681343016) (lf 1008898683561574440) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 44535523156041) (lf 1044957721847988286) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248936145) (lf 129753378816036) (lf 17248936145) (lf 17248936145))) (node (node (lf 1237015) (lf 711647909048991760) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 7600896327959819272246) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 8560136001704948105224) (lf 1777875) (lf 1777875)) (node (lf 9445881521099734106334) (lf 129755526299716) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 999903581552427150) (lf 86871619387416) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551866551) (lf 9371864829330008408128) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810637) (lf 882798990016725004) (lf 1810637) (lf 1810637)) (node (lf 3506485) (lf 828755801064947750) (lf 3506485) (lf 3506485)))) (node (node (node (lf 22541666164741) (lf 3424633) (lf 130854232637488) (lf 22541666164741)) (node (lf 33538124898317) (lf 7822284265248361283614) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560226109437932765320) (lf 14161428530) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757367775272) (lf 97866467393556) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 927820697673220230) (lf 139651063988270) (lf 1099005864776204392) (lf 927820697673220230)) (node (lf 3422855189) (lf 8265096202707324796972) (lf 3422855189) (lf 3422855189)) (node (lf 123709085573321) (lf 1062924286097981448) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846315699) (lf 97867943788586) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261056275853262868) (lf 94567664025616) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105015911276715) (lf 113261912113206) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 801718802353078284) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 747687701318516772) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284316102818) (lf 819738703118647320) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691421881) (lf 113263120072776) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976714764496) (lf 1044932977064558604) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3547567) (lf 1044936279760633894) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 846770192460939306) (lf 1138823)) (node (lf 26940786663461) (lf 918817894920978456) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 139651802185806) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 1098992666072973324) (lf 1990819) (lf 1990819))) (node (node (lf 110512261177481) (lf 13087408144) (lf 1099008059235991600) (lf 110512261177481)) (node (lf 129754989961386) (lf 864783491727212584) (lf 129754989961386) (lf 129754989961386)) (node (lf 59929625468997) (lf 1044957720103157796) (lf 59929625468997) (lf 59929625468997)) (node (lf 9224444023324234301610) (lf 801722100888240148) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731948680) (lf 954875282128011340) (lf 8560172060188781084734) (lf 9731948680)) (node (lf 101717107957911) (lf 954868679756480558) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 6125057697579801018376) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 103366038880306) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 7600923328666862616592) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 109963645616186) (lf 1564735) (lf 1564735)) (node (lf 1007699) (lf 13959299084) (lf 1007699) (lf 1007699)) (node (lf 3522841) (lf 828760198977306660) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 140749837778986) (lf 2483134469)) (node (lf 128105521160357) (lf 92369580261406) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 1044951121154342920) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 104463134605326) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 107212987891742) (lf 9002857882564526833714) (lf 13624500363)) (node (lf 61026049810447) (lf 105564391079976) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 1044951123972915250) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503516619794991923246) (lf 1153025968144105492) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677893651) (lf 1597560) (lf 1153052362060709992) (lf 1677893651)) (node (lf 9076626847213796245654) (lf 113257751363630) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 1062924286098276360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144052310303654074) (lf 114361826410556) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1302559) (lf 1008885489422041104) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 1144016568390189114) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 91262686642188) (lf 1663131) (lf 1663131)) (node (lf 3309863) (lf 1153025969217847332) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 101167015542832) (lf 9597689991)) (node (lf 1053944578930204834) (lf 9371765731446508404766) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135754527527676485877768) (lf 17181696012) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 1044936278150021134) (lf 16577847527) (lf 16577847527))) (node (node (lf 43433863667727) (lf 11544059948) (lf 140750240546878) (lf 43433863667727)) (node (lf 3959873587) (lf 1144006672785539112) (lf 3959873587) (lf 3959873587)) (node (lf 44535523123217) (lf 1099005867393450088) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248886993) (lf 93469628776486) (lf 17248886993) (lf 17248886993))) (node (node (lf 10268893331) (lf 7600770206279531741200) (lf 10268893331) (lf 10268893331)) (node (lf 94902964506261946789871642) (lf 102266795671606) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777815) (lf 8560145008904202862600) (lf 1777815) (lf 1777815)) (node (lf 9408965512754617893054) (lf 129756331606096) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 352291) (lf 92369177608216) (lf 352291) (lf 352291)) (node (lf 1144019871287689398) (lf 113262583201856) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 778271) (lf 1098971775351734284) (lf 778271) (lf 778271)) (node (lf 3424567) (lf 101166210220070) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926082057) (lf 3539321) (lf 936852081955274800) (lf 40134926082057)) (node (lf 26941055082509) (lf 109961766567966) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1507423) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 114359142055956) (lf 15638241481) (lf 15638241481))) (node (node (lf 1187857) (lf 1008913531129298998) (lf 140753327554668) (lf 1187857)) (node (lf 7852236837) (lf 139649520484396) (lf 7852236837) (lf 7852236837)) (node (lf 123709085573265) (lf 8559928836122088685576) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121131093) (lf 129753781469226) (lf 8121131093) (lf 8121131093))) (node (node (lf 84122774184073) (lf 1008885487811018768) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010609527555859234970) (lf 1008906380142968886) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120967257) (lf 9932275724) (lf 8120967257) (lf 8120967257)) (node (lf 3195149) (lf 765702099828031524) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 7822257240352062128152) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 13422755912) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 103366441533452) (lf 843877) (lf 843877)) (node (lf 3293509) (lf 7231970444888118886438) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 1062942977795948586) (lf 1204363)) (node (lf 57727649128487) (lf 113259898847256) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377247941) (lf 14228062292) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 140753058463756) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454313395251101828) (lf 107212585238552) (lf 140753863868464) (lf 7379454313395251101828)) (node (lf 34637904994347) (lf 11274666024) (lf 34637904994347) (lf 34637904994347)) (node (lf 114912724082885) (lf 140752454975524) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429720636300764741676) (lf 140747420860436) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114358941237384) (lf 13691805772) (lf 1153049060707205182) (lf 114358941237384)) (node (lf 135802505339063) (lf 1144019866924613678) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 8707601867903835865096) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583272) (lf 17181327410) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10671579275) (lf 9371810759746200797200) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956091) (lf 112162668904506) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584825608356753915930) (lf 16375513100) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473695) (lf 1153019372147982372) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 8560145027595900534826) (lf 4630814725)) (node (lf 1044936279962468516) (lf 864777994169073694) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8486430125394151096454) (lf 679948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 130851414065166) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652990688889487364) (lf 107213658374184) (lf 8781695112063214223410) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 7600977385056530694184) (lf 35737416622125) (lf 35737416622125)) (node (lf 113813078204559) (lf 140751649783858) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 93469494558756) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876947) (lf 5829855753602429288464) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719513) (lf 14227767342) (lf 106115288719513) (lf 106115288719513)) (node (lf 729111) (lf 1153019370268934152) (lf 729111) (lf 729111)) (node (lf 14093884496544365527102) (lf 17181409340) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10551960982613777399822) (lf 711652307095502872) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216607263) (lf 8265042170506912530496) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321749) (lf 1044926379994693644) (lf 6510321749) (lf 6510321749)) (node (lf 3244331) (lf 1153035864822644772) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134610055) (lf 3342701) (lf 1071954575231434800) (lf 10134610055)) (node (lf 1417261) (lf 7600896314765679738910) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 1062965520469164052) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 8560145012202737745934) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 107214597963822) (lf 1098986073566904388) (lf 113809185431691)) (node (lf 837769598262853778) (lf 11543101484) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53331750395921) (lf 140753864745076) (lf 53331750395921) (lf 53331750395921)) (node (lf 140753462165712) (lf 104464745218086) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10671546515) (lf 756683905322778640) (lf 10671546515) (lf 10671546515)) (node (lf 105016045559987) (lf 7822284278442500816950) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023647) (lf 9002947931467330224136) (lf 2023647) (lf 2023647)) (node (lf 17248821441) (lf 129757942218856) (lf 17248821441) (lf 17248821441))) (node (node (lf 1400995) (lf 864774695634190360) (lf 1400995) (lf 1400995)) (node (lf 1144019321196298398) (lf 116561118134336) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1826975) (lf 103358119936012) (lf 1826975) (lf 1826975)) (node (lf 3391803) (lf 1098969576328527910) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92918464454791) (lf 3359103) (lf 936853181466918960) (lf 92918464454791)) (node (lf 59926672416781) (lf 113260301500446) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214411) (lf 15839518828) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 738671705970737172) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854089) (lf 900827140340645946) (lf 9002866895261339729980) (lf 26939175854089)) (node (lf 1387172460931465236) (lf 927841584031383598) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 114912724066449) (lf 93467615510536) (lf 114912724066449) (lf 114912724066449)) (node (lf 134706416615636) (lf 11945787440) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 119309428007061) (lf 6863008529720864587792) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224218816401005428890) (lf 1144014369366933558) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901657) (lf 882786895388639244) (lf 8120901657) (lf 8120901657)) (node (lf 3162383) (lf 8707628904894762926116) (lf 3162383) (lf 3162383))) (node (node (lf 88859811084653856798556166) (lf 7379562404179991855128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441906360) (lf 116561923440716) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892581) (lf 129754720993292) (lf 1892581) (lf 1892581)) (node (lf 3408201) (lf 8781532975879558823974) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 9003056034351061729318) (lf 90119)) (node (lf 127005875298439) (lf 105563317338136) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 139651667968076) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 1062952873400696844) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432581) (lf 3506559) (lf 1044949469739221040) (lf 84122371432581)) (node (lf 103915460059301) (lf 9371954882630858309662) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772246155) (lf 2097375) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 8707601874500905631764) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398541) (lf 12886237248) (lf 8560226102284798001212) (lf 44533509398541)) (node (lf 34638307680295) (lf 954865381221548078) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085524113) (lf 107761266884616) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 13959299120) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822186296669536392) (lf 9371765723749927010320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094124077) (lf 864793391090106426) (lf 4094124077) (lf 4094124077)) (node (lf 15101272217) (lf 11140382732) (lf 15101272217) (lf 15101272217)) (node (lf 3391763) (lf 846766893926055972) (lf 3391763) (lf 3391763)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 8560090984400371990570) (lf 7158066364012550996100)) (node (lf 57727649128457) (lf 1008889887468552216) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412634141899923931268) (lf 139653010145376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 81373390077966) (lf 7315693605) (lf 7315693605))) (node (node (lf 1006739467) (lf 878294296917508126) (lf 1044936280565940274) (lf 1006739467)) (node (lf 61026184060967) (lf 8264979106917989695528) (lf 61026184060967) (lf 61026184060967)) (node (lf 1062963875027697860) (lf 14966784048) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676909) (lf 846777894948012052) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 123158389522528) (lf 1153052359644790852) (lf 10134659219)) (node (lf 135802505322675) (lf 1144024264971190318) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771093) (lf 8560036922513145774088) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056315) (lf 15570763880) (lf 2056315) (lf 2056315))) (node (node (lf 14832607381) (lf 7600977371862391160848) (lf 14832607381) (lf 14832607381)) (node (lf 69823350956079) (lf 954865383637680186) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810587) (lf 101166075904012) (lf 1810587) (lf 1810587)) (node (lf 3227941) (lf 1071957877390688292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 1153035865225297962) (lf 13221666949)) (node (lf 25841543503883) (lf 1144001175226794014) (lf 25841543503883) (lf 25841543503883)) (node (lf 57729796874311) (lf 116010422517772) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 8560054940210190172174) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270329483268) (lf 1008913530189774888) (lf 1153055656971763762) (lf 9887797121270329483268)) (node (lf 35737416605737) (lf 113260972589096) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125265038) (lf 134154580066420) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040960209) (lf 107763145932836) (lf 16040960209) (lf 16040960209))) (node (node (lf 117108257235077) (lf 684626316250775568) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532897432) (lf 139646433427502) (lf 105565532897432) (lf 105565532897432)) (node (lf 581655) (lf 140749837500424) (lf 581655) (lf 581655)) (node (lf 141304358953151) (lf 134153170223166) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 999886538786652302) (lf 7822131139562495524888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200686117047) (lf 8265060184905422045248) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843421) (lf 801734195516096524) (lf 1843421) (lf 1843421)) (node (lf 3244337) (lf 1153052357497307172) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 107764488110128) (lf 7305658333200028598407)) (node (lf 33538124898341) (lf 9371783745845017919518) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595131529) (lf 14161362986) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 90169885884436) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124955783) (lf 1335342) (lf 1098992670636671056) (lf 113810124955783)) (node (lf 4094058533) (lf 109962706092076) (lf 4094058533) (lf 4094058533)) (node (lf 123709085573325) (lf 101164196659208) (lf 123709085573325) (lf 123709085573325)) (node (lf 16846332147) (lf 134151559610406) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253401) (lf 9371702673355143708688) (lf 1253401) (lf 1253401)) (node (lf 138001394393267) (lf 8265060179407863906358) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798002143725928598) (lf 1153052355618258952) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3252619) (lf 134156391448686) (lf 3252619) (lf 3252619))) (node (node (lf 95119098552453) (lf 6863008534118911098904) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702576) (lf 1144019866925072448) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 134148203610124) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473729) (lf 1153019372282200102) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 1153055656166457382) (lf 1204357)) (node (lf 8486322021408760414342) (lf 9371846792941266337816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 123159127523406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1098986069003108364) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 878301992559493136) (lf 1062977062656868400) (lf 110511187370117)) (node (lf 103365704237220) (lf 94569274638376) (lf 103365704237220) (lf 103365704237220)) (node (lf 59928820162629) (lf 122607895871524) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 7674593213570546450452) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750792) (lf 109964249989192) (lf 1153051259596275772) (lf 10035389090457605750792)) (node (lf 11437512784544503480342) (lf 1144016568389681198) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 696403) (lf 130851011411976) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 16375513136) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080595979) (lf 8264979093723850162192) (lf 2080595979) (lf 2080595979)) (node (lf 12685107373) (lf 7822320309438543102010) (lf 12685107373) (lf 12685107373)) (node (lf 761931) (lf 1507340) (lf 761931) (lf 761931)) (node (lf 3424537) (lf 1062939679261065252) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 1044936280029069354) (lf 2483101701)) (node (lf 101716168335497) (lf 139648178307096) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302198343) (lf 1004392885984198664) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 97866064740366) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 878301993499017246) (lf 7010609522600271380530) (lf 11476787339)) (node (lf 25841409253391) (lf 7379562412976084877352) (lf 25841409253391) (lf 25841409253391)) (node (lf 1695823) (lf 116010826219570) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 1098979474081218580) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12013756563) (lf 15033983072) (lf 1153055658985029712) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 13690830894) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8117540287063797563540) (lf 846751500763267080) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114816699) (lf 2097336) (lf 17114816699) (lf 17114816699))) (node (node (lf 14765490330) (lf 927820696129224720) (lf 14765490330) (lf 14765490330)) (node (lf 69823216705591) (lf 123157785346106) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 1062939679260966924) (lf 2056403) (lf 2056403)) (node (lf 3162407) (lf 8707709969688055742500) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3228009) (lf 1153051258388316202) (lf 4764803079)) (node (lf 102815948431499) (lf 8264961087021922041886) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259970569) (lf 122608700391436) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 140747018207246) (lf 7449927719) (lf 7449927719))) (node (node (lf 43433863553039) (lf 918841537910636588) (lf 1098981675520393276) (lf 43433863553039)) (node (lf 11215841098488869093392) (lf 123156577386536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412365) (lf 140752455188542) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248919785) (lf 130852890460196) (lf 17248919785) (lf 17248919785))) (node (node (lf 2080579607) (lf 6715326490739862650896) (lf 2080579607) (lf 2080579607)) (node (lf 34638710399027) (lf 7822257256844736544822) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 8781496930589865377800) (lf 1827033) (lf 1827033)) (node (lf 9445881521099733975230) (lf 134153572876356) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140077751713934) (lf 9371657641756916432920) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 7822347334334842257472) (lf 140200551866527) (lf 140200551866527)) (node (lf 794719) (lf 936842186350477324) (lf 794719) (lf 794719)) (node (lf 3522869) (lf 9002776811174164250662) (lf 3522869) (lf 3522869)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 134152767569968) (lf 22541666230281)) (node (lf 59927477723179) (lf 8265006123018195828766) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262138234951729288) (lf 14966734898) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757233557544) (lf 12349243412) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 927828394321764490) (lf 900827140072210486) (lf 140753059119208) (lf 927828394321764490)) (node (lf 7852154917) (lf 116559775957036) (lf 7852154917) (lf 7852154917)) (node (lf 14027448521) (lf 1098953083653816328) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 12349423658) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 819734300642885648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015911211163) (lf 8265096208204882935862) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901717) (lf 101164599328780) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 828753601907441700) (lf 3547567) (lf 3547567))) (node (node (lf 8412490009117514285188) (lf 100065759117336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744829) (lf 8265096218100487585864) (lf 141300197744829) (lf 141300197744829)) (node (lf 1153045214564942040) (lf 1062947375842476044) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178821) (lf 1071957877524906022) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 882798990016774186) (lf 1204359)) (node (lf 22542605918217) (lf 112160387203096) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840344261) (lf 1008922872817385556) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 140751447654412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261243017) (lf 1144021517400522768) (lf 140753326932016) (lf 110512261243017)) (node (lf 1062952877763674276) (lf 900812289283047464) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 1062965521542905892) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 101165002260500) (lf 1941613) (lf 1941613))) (node (node (lf 114358941237384) (lf 954875284275494988) (lf 8560226103384309628990) (lf 114358941237384)) (node (lf 135802102669491) (lf 1008911876090232878) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728659) (lf 738665108900970504) (lf 1728659) (lf 1728659)) (node (lf 1144050111280365750) (lf 104465550524466) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1269899) (lf 8265006115321614434320) (lf 1269899) (lf 1269899)) (node (lf 35738356244535) (lf 7600977394952135344186) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007691) (lf 15570108428) (lf 1007691) (lf 1007691)) (node (lf 3359007) (lf 6936777502612443775012) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 7674692304856976687146) (lf 4630618117)) (node (lf 128104447385737) (lf 94568603549726) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 1044957718224109576) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 114358739402766) (lf 16443613413) (lf 16443613413))) (node (node (lf 909820593553129611) (lf 10940039198) (lf 1153024870645727282) (lf 909820593553129611)) (node (lf 61027123585063) (lf 8265042157312772997160) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929432590) (lf 1044957721042681906) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718443) (lf 8560226080294565445652) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677893637) (lf 139651063988344) (lf 1153055660595642472) (lf 1677893637)) (node (lf 9076653869361651826838) (lf 13825065006) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778329) (lf 140746615554056) (lf 778329) (lf 778329)) (node (lf 2089087) (lf 127555966140476) (lf 2089087) (lf 2089087))) (node (node (lf 34636696838159) (lf 123154966773776) (lf 34636696838159) (lf 34636696838159)) (node (lf 34638307647519) (lf 139650460008506) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 801731996492808204) (lf 2056347) (lf 2056347)) (node (lf 3326247) (lf 1153029267752779812) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 846774590507466800) (lf 10134560903)) (node (lf 1053936882281627786) (lf 7084387480700872769566) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485861384) (lf 14161182740) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 1062950676659535886) (lf 16040911047) (lf 16040911047))) (node (node (lf 81604190059559036492267526) (lf 11543273516) (lf 936856486981271620) (lf 81604190059559036492267526)) (node (lf 7717969971) (lf 139649252048936) (lf 7717969971) (lf 7717969971)) (node (lf 53331750412305) (lf 1099008065611399276) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753462198504) (lf 11140464678) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10671562903) (lf 8264852992934283558928) (lf 10671562903) (lf 10671562903)) (node (lf 94905178124558541550665770) (lf 9371783759039157452854) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728711) (lf 1153025967338799112) (lf 1728711) (lf 1728711)) (node (lf 17249067233) (lf 130855843250256) (lf 17249067233) (lf 17249067233))) (node (node (lf 417827) (lf 9371702677753190219800) (lf 417827) (lf 417827)) (node (lf 9371810785588751548574) (lf 9371873836529263165504) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843423) (lf 140748897206284) (lf 1843423) (lf 1843423)) (node (lf 3506487) (lf 846767993437683750) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 1044938474622779440) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 7600977379558972555294) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 1827000) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 129752305074196) (lf 15638241449) (lf 15638241449))) (node (node (lf 9346855575561) (lf 12215148598) (lf 1099009163311087726) (lf 9346855575561)) (node (lf 7852236821) (lf 837769590141796398) (lf 7852236821) (lf 7852236821)) (node (lf 14027448465) (lf 1153002877594271752) (lf 14027448465) (lf 14027448465)) (node (lf 134706416615636) (lf 130853293113386) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 101715094462613) (lf 79172890640400) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150620029098) (lf 123157516910646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288921) (lf 738671705165299724) (lf 6510288921) (lf 6510288921)) (node (lf 3244301) (lf 828755800930730020) (lf 3244301) (lf 3244301))) (node (node (lf 30239724216359) (lf 8264979098121896673304) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151800) (lf 139651399532616) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876645) (lf 107764488110092) (lf 876645) (lf 876645)) (node (lf 3342661) (lf 8560136018197622521894) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335435) (lf 3473749) (lf 1098971775351783466) (lf 1335435)) (node (lf 57727112241161) (lf 8265096191712208519192) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111747289221) (lf 1144030862041350228) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1099008059235991564) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793297612932) (lf 10939990040) (lf 846777896961278002) (lf 7379454317793297612932)) (node (lf 26941189349391) (lf 1144006672784932904) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510062301381) (lf 122607895887910) (lf 121510062301381) (lf 121510062301381)) (node (lf 1639370194458083372) (lf 828760197903564820) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 13959831688) (lf 13826023502) (lf 1153052359242137662) (lf 13959831688)) (node (lf 101717107859607) (lf 954873077803057198) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 1153011673687425032) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1693419988264583256) (lf 12617973820) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12550660251) (lf 7527172381168909221904) (lf 12550660251) (lf 12550660251)) (node (lf 35738356211759) (lf 7822347331036307374138) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827037) (lf 2097164) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 846777896021753892) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 1153025969620500522) (lf 10000343173)) (node (lf 1044928033423917192) (lf 918821190502826014) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 1826828) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 134149948997646) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797105876965343236) (lf 819747502097350696) (lf 9003056040948131495986) (lf 9887797105876965343236)) (node (lf 26941189365777) (lf 8265060171711282511912) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405532717199) (lf 140752455090226) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718415) (lf 11006246948) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235091) (lf 684626311284719632) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107875993) (lf 1144030862041055278) (lf 101717107875993) (lf 101717107875993)) (node (lf 974931) (lf 882806691161735176) (lf 974931) (lf 974931)) (node (lf 14093884494345342271550) (lf 107764890763326) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10551960982613777367054) (lf 6715326495137909162008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691405495) (lf 900825486644019264) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 1071947978161569804) (lf 6510321741) (lf 6510321741)) (node (lf 3309867) (lf 1153049058962374692) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3162479) (lf 1098976173398310960) (lf 11208351879)) (node (lf 26941055131685) (lf 7822257243650597011486) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 1098959680724262932) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 8707718964792682594318) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87420906365063) (lf 109962102112302) (lf 140750643200068) (lf 87420906365063)) (node (lf 1089973376620322978) (lf 7822239236948668891180) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53331750363153) (lf 9126903816) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753327947984) (lf 107763280150566) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 12282159251) (lf 7084306408210998558736) (lf 12282159251) (lf 12282159251)) (node (lf 105016045559979) (lf 864791192066850870) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826967) (lf 1153035862943596552) (lf 1826967) (lf 1826967)) (node (lf 141304291655872) (lf 134155988795496) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1466531) (lf 918817891967942680) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 9371900858127027437632) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 107756703318028) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 140748628820006) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 140750239547440) (lf 110510650499207)) (node (lf 33538124849165) (lf 9371873817837565493278) (lf 33538124849165) (lf 33538124849165)) (node (lf 15772262603) (lf 16376291444) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 6567779561946705330196) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 954870335869190202) (lf 7674728343549600366652) (lf 44531361898505)) (node (lf 1387172460260261908) (lf 1008906378532012078) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 15101206733) (lf 9127198728) (lf 15101206733) (lf 15101206733)) (node (lf 134706416615636) (lf 1507376) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 119309428007049) (lf 7600878292670588829712) (lf 119309428007049) (lf 119309428007049)) (node (lf 9224227823600260169882) (lf 139650191573046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 936830091722391564) (lf 15101272277) (lf 15101272277)) (node (lf 3211535) (lf 9002776810074652622884) (lf 3211535) (lf 3211535))) (node (node (lf 88859811120682653817520134) (lf 7527136356769936703512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 1008918474770874444) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 130854232637452) (lf 1925349) (lf 1925349)) (node (lf 3424585) (lf 1153029267886997542) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 1153049059096592422) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 9371810764144247308312) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1613893) (lf 8265096221399022469198) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 140750105313292) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454789) (lf 3539327) (lf 1062963868517138480) (lf 92918464454789)) (node (lf 130303739125925) (lf 10604183582) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 116009482977316) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 9002749779680795328532) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398537) (lf 13087801408) (lf 1153035866433257532) (lf 44533509398537)) (node (lf 11437260579116744491030) (lf 1008908577555300398) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14027399313) (lf 114358336749576) (lf 14027399313) (lf 14027399313)) (node (lf 8121147447) (lf 15570108464) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684850667656) (lf 7379535378184181071888) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575917) (lf 105565599039546) (lf 4362575917) (lf 4362575917)) (node (lf 14564270233) (lf 11408850956) (lf 14564270233) (lf 14564270233)) (node (lf 3277077) (lf 855774093315014692) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3473751) (lf 8707664936990316838954) (lf 1089541)) (node (lf 101716168335525) (lf 123155503644696) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670170696942895236) (lf 17046683768) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 90169483231246) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885787659) (lf 878296495940796446) (lf 1062950679075455026) (lf 2885787659)) (node (lf 34637904994319) (lf 837761897721184296) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062970472298815690) (lf 122608297689136) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906480301) (lf 882806691967041556) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403094675) (lf 15033172003) (lf 1153055658179723332) (lf 10403094675)) (node (lf 100617327796375) (lf 927853678659469358) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206549) (lf 1153012773199069192) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833403) (lf 15839199340) (lf 8523833403) (lf 8523833403))) (node (node (lf 12617728148) (lf 8265060158517142978576) (lf 12617728148) (lf 12617728148)) (node (lf 69823350956063) (lf 116560715481146) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 846766893925957644) (lf 2056415) (lf 2056415)) (node (lf 3260709) (lf 1098979475154960420) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 9003056036550084984874) (lf 13221798021)) (node (lf 58827026571307) (lf 6863008537417445982238) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729259986953) (lf 14161477644) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 101164599607310) (lf 7986815079) (lf 7986815079))) (node (node (lf 1171471) (lf 13087604776) (lf 882808893406216252) (lf 1171471)) (node (lf 35737416605713) (lf 8265096200508301541416) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092016033906830) (lf 134155385372788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248936169) (lf 114360215797796) (lf 17248936169) (lf 17248936169))) (node (node (lf 14295408773) (lf 83572547584016) (lf 14295408773) (lf 14295408773)) (node (lf 101717040758936) (lf 17046683694) (lf 101717040758936) (lf 101717040758936)) (node (lf 974871) (lf 7231970428395444469768) (lf 974871) (lf 974871)) (node (lf 141304358887615) (lf 17181425726) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999903581552459926) (lf 8264852997332330070040) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117023) (lf 918839885153534016) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 101166478606348) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 1153055656032239652) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3375481) (lf 127555697705008) (lf 1122313)) (node (lf 24741897609229) (lf 7527136360068471586846) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443769540) (lf 1728560) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282196222757368004648) (lf 93468420816916) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 711647915559436422) (lf 548910) (lf 140751448506448) (lf 711647915559436422)) (node (lf 4094058517) (lf 112161729380396) (lf 4094058517) (lf 4094058517)) (node (lf 14027448525) (lf 846751500762972168) (lf 14027448525) (lf 14027448525)) (node (lf 16443662515) (lf 17181229094) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261021641035644936) (lf 774698303832293392) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 103916399583387) (lf 112162400469046) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777753) (lf 1153055654153191432) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 17181818990) (lf 3293443) (lf 3293443))) (node (node (lf 125905692598437) (lf 7084369463003828371480) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223028272) (lf 139650862661696) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 17180262412) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506497) (lf 882806693175001126) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 801734195516145706) (lf 1335429)) (node (lf 1035927981061849222) (lf 7600977376260437671960) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 13825409102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 140750642249740) (lf 1925283) (lf 1925283))) (node (node (lf 92919001391241) (lf 878307490117713936) (lf 1099005860212703280) (lf 92919001391241)) (node (lf 1062952877763674276) (lf 819747494782418984) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 1004407181514620964) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 828755799856988180) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605734408) (lf 13423370312) (lf 1153055657642852412) (lf 10035389090457605734408)) (node (lf 105015777091763) (lf 918839882200645678) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 134149546344456) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 2097200) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959676955) (lf 102264245534736) (lf 3959676955) (lf 3959676955)) (node (lf 12953559213) (lf 8265042167208377647162) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 12616957964) (lf 1007709) (lf 1007709)) (node (lf 3473689) (lf 1098968476816900132) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 1062950678538584106) (lf 4630585349)) (node (lf 128105521160359) (lf 8264898036627138740254) (lf 128105521160359) (lf 128105521160359)) (node (lf 98531217785703672605851654) (lf 122604673695752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 12349194254) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 918841536971112478) (lf 7231970451485188653106) (lf 13624270987)) (node (lf 61026049810471) (lf 7527136365566029725736) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465414) (lf 122607895986226) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438094895) (lf 140749837598740) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7748434236364146507923) (lf 1144037463741677664) (lf 1153051262549065832) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1144026463994478638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 936823494652854280) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315707) (lf 104466221613116) (lf 16846315707) (lf 16846315707))) (node (node (lf 120958896783508) (lf 113259361976336) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638576082975) (lf 9371954898024021098554) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 1098968476816801804) (lf 1728667) (lf 1728667)) (node (lf 3211559) (lf 9002857874867945439268) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 9003083058147849257002) (lf 2617368583)) (node (lf 129205167038635) (lf 819742001653530654) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874249) (lf 127558314950668) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 8781451897892126474254) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750411) (lf 107213927415852) (lf 140750106329148) (lf 25840603750411)) (node (lf 11215908654132547092496) (lf 9371954888128416448552) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535523155985) (lf 1098994320709419076) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906709713) (lf 134151425392676) (lf 15906709713) (lf 15906709713))) (node (node (lf 3691192343) (lf 6862900443329807499280) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 8264979114614571089974) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 1153024867827154952) (lf 1777863) (lf 1777863)) (node (lf 9445881521099197104318) (lf 17181474884) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 303139) (lf 756688303369289752) (lf 303139) (lf 303139)) (node (lf 140200551833759) (lf 8265069192104676802624) (lf 140200551833759) (lf 140200551833759)) (node (lf 778319) (lf 1044928579017981964) (lf 778319) (lf 778319)) (node (lf 3359031) (lf 1153014974235623462) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 17181376560) (lf 40133852274697)) (node (lf 59926403964941) (lf 105563719991326) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769480) (lf 1507411) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 103364025614356) (lf 15638257865) (lf 15638257865))) (node (node (lf 927828394321764486) (lf 918841538581725238) (lf 1071986466035187820) (lf 927828394321764486)) (node (lf 7852154901) (lf 123156845821996) (lf 7852154901) (lf 7852154901)) (node (lf 114912858284177) (lf 140746615259144) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 103365502009386) (lf 2007157) (lf 2007157))) (node (node (lf 1261056275853262856) (lf 837748699420803088) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 138001528610987) (lf 116560447045686) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385241) (lf 855761998686830604) (lf 5973385241) (lf 5973385241)) (node (lf 3293449) (lf 8560036937906308562980) (lf 3293449) (lf 3293449))) (node (node (lf 1026913085091496068) (lf 9371765728147973521432) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197744825) (lf 116561655005256) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942032) (lf 1071954575231434764) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195205) (lf 1098979475289178150) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 936842186350526506) (lf 1335431)) (node (lf 57727112241189) (lf 9371864807339775852568) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 123159530176596) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1071984262045827084) (lf 1876069) (lf 1876069))) (node (node (lf 6198790635083801870468) (lf 878288798956634136) (lf 1099009158747635760) (lf 6198790635083801870468)) (node (lf 129754989961380) (lf 1008898681950552104) (lf 129754989961380) (lf 129754989961380)) (node (lf 100344827939109294114947140) (lf 1071972720797663268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639370194860933164) (lf 1062930883168043028) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 114358941237384) (lf 1008918479804039244) (lf 9002947961154144174142) (lf 114358941237384)) (node (lf 105015777091751) (lf 105561169854510) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 828752500516749320) (lf 1744981) (lf 1744981)) (node (lf 66528440393833) (lf 114361155321906) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1532059) (lf 864770301345923088) (lf 1532059) (lf 1532059)) (node (lf 35738356244527) (lf 7822338323837052616762) (lf 35738356244527) (lf 35738356244527)) (node (lf 614427) (lf 15838576652) (lf 614427) (lf 614427)) (node (lf 3408159) (lf 8707664933691781955620) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 8707709972986590625834) (lf 2483200005)) (node (lf 128105521160329) (lf 819741997224280094) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503843527) (lf 140746615840776) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 127552879132686) (lf 15906676933) (lf 15906676933))) (node (node (lf 42332338626571) (lf 13087522846) (lf 1153025970157371442) (lf 42332338626571)) (node (lf 61026049777679) (lf 109962437656616) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 1062965522482430002) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 1153051256911921172) (lf 16040943823) (lf 16040943823))) (node (node (lf 5704458261) (lf 17046986878) (lf 1153055660864077932) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 1008922871206674478) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 6936777487219280986120) (lf 729159) (lf 729159)) (node (lf 14093884496544902529118) (lf 129754989428796) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10551960965571011592206) (lf 9664659472) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216672815) (lf 7600959383852160712768) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956932425629850) (lf 101166210138124) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162411) (lf 8560226089090658467876) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 1044932977064558640) (lf 11208302727)) (node (lf 8633913990596238000266) (lf 7379535385880762466334) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128106595147973) (lf 14966489108) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 140749837549582) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723237347941498886) (lf 13087637548) (lf 1044942878038360132) (lf 81605370723237347941498886)) (node (lf 102816619585683) (lf 1008900880973807660) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395977) (lf 140753462091886) (lf 53331750395977) (lf 53331750395977)) (node (lf 130857723298000) (lf 12349390886) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10268893319) (lf 86871082516496) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 7379562420672666271798) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023635) (lf 1153029265873731592) (lf 2023635) (lf 2023635)) (node (lf 17249067201) (lf 134154378182736) (lf 17249067201) (lf 17249067201))) (node (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 1144019871287689374) (lf 8265096213702441074752) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1827023) (lf 97859890708492) (lf 1827023) (lf 1827023)) (node (lf 3522871) (lf 1044926379994775590) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 1062952873400696880) (lf 79791760605869319544422404)) (node (lf 33538393350157) (lf 112160789856286) (lf 33538393350157) (lf 33538393350157)) (node (lf 7181295691) (lf 14966833214) (lf 7181295691) (lf 7181295691)) (node (lf 15638012073) (lf 134150351650836) (lf 15638012073) (lf 15638012073))) (node (node (lf 26939175854093) (lf 13087719478) (lf 140753461772398) (lf 26939175854093)) (node (lf 7852040213) (lf 864791188308672558) (lf 7852040213) (lf 7852040213)) (node (lf 123709085556937) (lf 90169080578056) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443654372) (lf 134151828045866) (lf 16443654372) (lf 16443654372))) (node (node (lf 101715094446217) (lf 9664053264) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150620029082) (lf 9371954895824997842998) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901705) (lf 81367081844748) (lf 8120901705) (lf 8120901705)) (node (lf 3293453) (lf 6936741473815424745508) (lf 3293453) (lf 3293453))) (node (node (lf 88858040197222780681601030) (lf 837753101628162072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441922748) (lf 927853681478058060) (lf 140750441922748) (lf 140750441922748)) (node (lf 876647) (lf 114361557975052) (lf 876647) (lf 876647)) (node (lf 3227975) (lf 1153025969352065062) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597579) (lf 3490133) (lf 140748897255466) (lf 1597579)) (node (lf 26940786647049) (lf 954846691940007960) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840311429) (lf 139652204838996) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 140753326931980) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399558) (lf 13087473688) (lf 855785096216035378) (lf 7379454317793767399558)) (node (lf 61026184060971) (lf 6863008542915004121128) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306155323589) (lf 140752454991910) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 6936777493816350752788) (lf 15906726093) (lf 15906726093))) (node (node (lf 1204243) (lf 116561319755860) (lf 1153055657777070142) (lf 1204243)) (node (lf 135802102669479) (lf 1008916274136809518) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 747672308155727880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466164312) (lf 12752191550) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627475) (lf 900799098364952592) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 927843785873408058) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 765702099425329164) (lf 1810643) (lf 1810643)) (node (lf 3522847) (lf 936849888569327652) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 8560172049193664806954) (lf 11074084997)) (node (lf 1044936279962468488) (lf 954849988058660894) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535120453701) (lf 116009482878988) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 17181032462) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017446539126980612) (lf 878301994170105896) (lf 1153049059901898802) (lf 81000834017446539126980612)) (node (lf 35737416622121) (lf 112161460944936) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297862) (lf 127558315606120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712696983758) (lf 97867541135396) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295408787) (lf 6715299469142098378768) (lf 14295408787) (lf 14295408787)) (node (lf 106115288604825) (lf 123153356161070) (lf 106115288604825) (lf 106115288604825)) (node (lf 679959) (lf 936849886690279432) (lf 679959) (lf 679959)) (node (lf 115457101795695841518534718) (lf 114361960628286) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 86441664369572064459407374) (lf 7084261376612771282968) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691405471) (lf 109964048269376) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241820749) (lf 1098969576328445964) (lf 6241820749) (lf 6241820749)) (node (lf 3326251) (lf 9003074047650059616292) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 140749434142768) (lf 13355835527)) (node (lf 33538393350187) (lf 8264979101420431556638) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035269) (lf 140752454844436) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1153035863346249742) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431687) (lf 112163272884270) (lf 1044949475108126800) (lf 113809185431687)) (node (lf 1089971177395601554) (lf 100067101294636) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12396576851988690042896) (lf 738665108095467528) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1990771) (lf 114360350015526) (lf 1990771) (lf 1990771))) (node (node (lf 10671546503) (lf 7527028265980833103888) (lf 10671546503) (lf 10671546503)) (node (lf 138001528627387) (lf 105565330604086) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023623) (lf 9003056017858387312648) (lf 2023623) (lf 2023623)) (node (lf 3162371) (lf 17181769832) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 927825091356901400) (lf 1351717) (lf 1351717)) (node (lf 35738356260913) (lf 1008911877701107776) (lf 35738356260913) (lf 35738356260913)) (node (lf 12986944728738600517712) (lf 114354578391052) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375425) (lf 6936777503711955402790) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001325703) (lf 3408255) (lf 1044942872669356080) (lf 92919001325703)) (node (lf 59927477723173) (lf 116558836432926) (lf 59927477723173) (lf 59927477723173)) (node (lf 13758980235) (lf 16376389748) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 828752501322055700) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398543) (lf 1008913531397734458) (lf 8560172059089269456956) (lf 44533509398543)) (node (lf 11363716799950563344404) (lf 12214255662) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 123709085556881) (lf 97865662087176) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443539668) (lf 12616958000) (lf 16443539668) (lf 16443539668))) (node (node (lf 828746454143238280) (lf 7822239221555506102288) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 7527136375461634375738) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1062930883167813644) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 1153014974101405732) (lf 3375377) (lf 3375377))) (node (node (lf 100616656707719) (lf 7600923333064909127704) (lf 100616656707719) (lf 100616656707719)) (node (lf 581699) (lf 123158993305676) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 134152767569932) (lf 1990885) (lf 1990885)) (node (lf 3457353) (lf 8781587019075087368230) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p34139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17aa961c79925830c2c3e9c86d0fa54afe0b592bd906e4aee436878ca5731714297524b87c61c9c0c787df10fa492a95bc13f0049490692081b8a56b1f7c3f3887d107a1e5441d81b90b22178a959c2e910fa1f3c18552678742499c939523da47a21ea958c6bd097d4abe2ec83c70e9a16d40e352ad829e0eac954528b8b9a063c2f0883310fa05341d7928aa55717641e39146a51b4a343ca52a98aea17340c7929503714a9e39587290c2949e628987290dd91e763ce927907c94a962ec872d079a1d4a297c50f0a5d14ae209852aa547172c27492a188f6128a94fcf0b1dd20abc76a529d8fce491c0dd529b8a1e14aa94cc83d10754a5e09482daa52b45ac0b540a1829a496204fc09f00120282949c72d07214a4629d85e2a51f1ad435c8614a50b1744942528d90fa20ca925c5d124954a2e3ca81b8a513176c1e1928782c2071a942c5e3106621f4925c79510f6492a8c5c15f23154a0e0cd80d903894a062e281aaa49f15bc286924e8faf1fac3eb527fa29249f61f1927b907649e641e87e6903714342b7814d026e05ac3c4878b10fa21e43ca881b0372164428f5277906649d643e887aa4e7174438483a10e7149c60a181aaa4df174438483b90e7149b61e4816122b549ae2ba85e2a4d31ce4933c87b10fa49963ef83e2a4c7050409d8024a4c305848a3525f8baa17142f6525d886211ba929c56f0a1a16ec929525b8cda147a92cc5d30732063c0dc5253826e494a92bc2d305f51fee43c87faa4ab14342b492538a3e49463369148a49f147c0b5924d903621e43c5524b8372151c39c524982aa060a923c83d0f39491638e9243907620f4438524187c648fe3ca923d90fa1f7a91dc1590e220cc28d2c5d52349078e01d81e2a47315fc2e4852ca46f171c209852ca46b15ec0b746598cb619642b252338e5a1c443a6520383b2196c901522183b20d0c18f85650cb64882918c60b0c1e04b4170522f90e21e4641e8790a40b18ec902522d85120e42900c651240148ae31a86a8a45302c42db52278d0e094a42dc1dd10b5489602d8564a44702a41568248a443018c105521f829248762e481aca43702b412a441187fa125420852198f6e1e8290bc1dd0dce0b7a90ac1dd0dd60b7a3f9c8310fe5484e07980baa4231eb43d0464f8c9e1852907c4350049483605380c2a417077400a82de8d2f19f434b40a5814a03dc05d52098c5e475a903c57f0ac9481629486fea407018c1065181808a4602426c8651099067e0d0819f0049480602e820ea3ff10f424491cc8ee721dc3b951fd90fa219a3ddc7bb0eca468a3afc75f000d1d863b08006a3f71a3c2db51f990ca215a313c3fd0c4e1464208513f83ae44fa3c9c16f0edb1db43c941ef83ae18cc0f751f78c7247d60eb81ee8853100421451f380c615928f4c67f03a6029c24a91e8a3e3017410551ef8ee621dc3e151ed840e0824009860504b147ae31e81eb83ae07aa8f4d1a90491479e01a80a7238712548e151a783ae469a42dc12923691da63b4885a8f5b21d43d647b183ae011c31f81ee8d37188424a869a8ecb1d943d848478bf21da442351e5834a16da8f1c2cb23c31eb443a87c0a3bf185401282050c2a009438991dd82c60cd28edc01b049a0b828ecc7c10599475e37386f6a3ab1ebc3dcc8770f71474e343825483e3075c00581f0a3a3075c0f851cf8f6e1dc28e6c401008e18fc21251cb8802011c31f8426a393075c31981ea8f6f21d43db44ab8aa60cd2252c4ab0b4212928e3c015086a05242c3846ea38b45f40d751c38d36470606191bf90b21dde4188776a37b15fc8ddc5c90a5d46e63ba91b790ca1fc28dac6e705c146ce053826f018507a60eb81e8a363075c023863f03d91e9643287a4a35f1a440598256a35b02b48d5c68d04a946a634c87b710ea214a8d3c2db05ba00342ff81f0a34b17042be85eaa347074c02782ad03f503be43e879481db03b400980eea34307740c9819705c1467e025864b03f546760ca919b816616da8ccc54d0a9602ac8cbc0af0b6d4656056868704b1464e382872123230f9c8c7c86b10da1f8a3ffc8630ffd46362ea85830a0a17aa8c5c0dd2309346610d82131a3146260a481a8a30f1754272847b098146160c881c4a2eb175c8ba51838e621cbc30a515fa2be0734238c19b004911ae238854f08d5460620085290c7610a28bfc1d70c7e07c2345c0c922fd1a2634586890b6d45fe4dd80cd138545f60c98195004945ee2c381868cdb20d4335c879103517ce33685f30cd545e60cd80b4902311d424c476b8ed620422a0c5470a821ce28bbc5d7086211ec27184c0a2eb10c4262517388f612828b8c72d0dd60b828b7c68d04b145b62e9857b029a06f40b7916b8f2a21f43c451698e220f5a8b3c73922cb1e7441e8884a2c7094412a81970d1e062634885b682ff06242a9817e902b0d9c058825686eb1fbc43b881486e70dd42da8372a2c319fc34b46b38c8a1a04359515f82b606640e6515d87020f8a8adc19d038d45661ca915785a60c2a8aac14f22a704dc0b65151812a11b28a7c2d307020bea8a6c57b0e39452e1cf91448b17050c0c08183011e0d0a29ac50d0a6a162c28f51498b9a15a42dd85e2a28f06440e3514582a206e28a1c5bd0b9a136c2efc5750bbd450630785fd227f010c0f8513d82520b7a89dc1cf03c5) (ReplayFast.packedGroup 6 0x12c228fc50d0a3d146e286851a8bcb17342f247398ba21ce20dfc5d3037d06de2e981b6837b174c0de473b8ba21cea39bc5d10e6d1cfe2e8873e896f173c25b44b58b9e12d2257c5cf095d12ce2e784b28f9b1fac3e64763907a1d8a217c865085d001e4328006904f21dc413476190ee1d823f7c8770fdd1e8e43b87a2906321dc42a480790c6201a3c0c8630f011e164368784905f21b4435482590f22092091c8790245201643c88048f9321e43e4459b90fa166a3ecc87d0fb11f763ee8860905b1f7442847f58fba1fd240bc831102d1dbe418876e8f0f217c3c345f990ea17e23afc8750ebd20ae43a885c8ef721d43bd45f9908217e2414c8450bf1209e42185f88b3720b42cd4825905e166a2a4c8270a911fde41585488f0b20942a4476390521522217c7f7085d048e3c28122800f1d8c00353918e0a4c7e393818f263d4e3e32581fd83a207f29c6c62f0ded4e2e0a881b98ba606e29c4c5750bc317342f0538780360b82295c57f0b8e14aa9c2c191270705540e3473d8ba21cf29c0c7072299452e2e9914aa58b1754962534b8b0e4d2a94bc1dd252d48e628792388c4f00e4313520183b2480290dc1db243547c60ec91f0a317176c8c551858bb646128cac1db232946d60ee91b4a2e307748b8516f83b645ba210c4010841109e20084268ddb144c376481583b62052097c515025d07b60eb81ec841b0764106420f83b2083a128c1db04a117be2ea85ee8bdb17542f645eb8baa17aa2f4c5d50bd1082e0ec820a84130764104420783b2081a299c50f0a6514b6287852c8a63143c2984487880a121a211c4010845109620084248983175c26045f18baa17c221dc403087509660ed825884a7076c129425783b6095a12ac1db04a9130e2eb84c2897f175c25f44c58bae1312263c5d7098d1d4e2ec87528e9717643a5474f8bb21d3a170c1dd05c10b8e0ee82e285bf077416f42db83ba0b6a16ec1dd05b944f60ee913c8397176c0e541c58bb607128adc5db22b5071e2ed81c68393176c0e4474d8bb21d323a8c5d90ea113de2c184f6839b0f240e652798e1649e28d7c1db235d4dfe012926326fb054c0c052db8b8a175496d537b8b8a17542c185030bd54de602084a2a6ef04c40d453758b76493a8a3c5db228d4dce0cb81aaa6e304dc0b5536f8b9606a29b6c1b70b2e12c29b5c03d013a4da600a81488bbf15d42e6816f257a177a9b3c47b094d4d963c9883ea55305349545363a5f61c72930c5d9079e49829b0c13726794d7e2e4814703514cee2eb84310ac94a0e17b8f9ca4d7176c94151f9880e11a241dc14f249d13de2ea85c309ee17aa3f8d1f90fe11fee216881108a21fec402478d8b9a49ac41d8837107a21b4438878d2675037606c80dd00494cee2bd80730cca4cea9aec15525b1178e2e685e2a6b7141c04881810ac211ba9acc57b00e619940b7922f0e414d5e2e184e509414d562e9814d03714ce62689338a6a7463c1f053518262059a9a7d23d07cd14be098852e8ffb21b43fe534da57a059a99dd33b02dd4d2e0aa809103014c462e8872726214d26390886710f721f42e8887b0e714d1e39385d1075a1c2439c5285a50a14ec29c9166a68b15cc39383b325094d0e3838720a68320243fc451d8a1a147299fd32f07d14cf6379924ea61f174c987533b8a8e1c8299cc42d08a51d9e00388310ecd4b1e2e992c6a357076c8d55337829a05aa99ac06d02dd45162e983b922894c4e2ec9312a66706040ac8342a56310c4958478f8ffe1e3a40fc83d103d474e08787838fd61e0a404c87d101105c60ed91d282cf05c429d8166a6631f3c3ef532f82d64cb695d87e28a57143c29552378a1e48da995c83f0fd20fa24b3c2c9057e259a8d6c711235a4a92994c3a507cd4c9e3ef83e6a64b1fa41f3532383ea0c328bac4ed22e949062e99240a6430e640a6923f87c648fc92c529d8ba60b0c064929d07c946b639683cb033a46b40e6531f8766459e2e89166a46715ec919531da60a1c72934c5d124d107362ed8161033a0732979d2f30e394b9e2b992e6a46705ac917871c865f0ef42ea875924650cb61968563065d4c6e0a6924ea5974b2c38c5167a2ce06e298cc143262f05642c08182a62b168c2d28376a4db176c9365313879648ca988c705073649a2987c1b9261b48fc1f352878b4a1674943530b812245ea984c5d50eb64b6a983d17d03514c163358868a607021403c8024a37b143c8de530186160d5c3e887db90f21f6a97fc50d0812146a8fed1fd06151f3e43e87cea13f0b4c84f52718b9249c292dc50d0b764524379925aa5fb1c748fed1fd0f9d4bee93a8866a5f310b4411c87d1046152297bc70b0e1e185297ac5d925560f1c2b1874ca5e70bd40b552f1a4f60f9a8ddc50f23754bbe2cc926ea5db175428185830bd14bae1728ec0a5d316ec37992548fd31fac3f452e7a29220ec41e887125cb1bcc38e52e385860f9a970c883101f218c40752df80de05ba96ec70722ad4b6e28485eea35b46b41bc52d98bb60f348ad52d7877a0e2c1f952d583224a22969c5130b6d4b4626e806f1a0d4b3e01e807922fa06b2966c06f19f94b2e2a18452a523176c94852c98ae213742f0455b8ab6158c948c3bf22b51e563ef87e710fa20f43ca883b252206e2963d26b029a20fc0dc879f8fd61e7a962c5c309fe)) (q (ReplayFast.packedGroup 6 0x44f437487570e9953a653f8a51284a2a0aa73c6e922795396373913c9077305c513883b16e9538e005825490771bcc41d54e180de343aa6fc2e51d9d536e1798ebe9e27536c78954dd89e217baa6dc2ed1d85536660d8b7914522a1c5a189b70ade053c94a9480a9af16442c79166a9ab172c0d654bfa97e28a2a33d49f16fa519c516549f8ada1c14a05871d0b7616fc433886910e249d433587910e72148493a85d10a1a5304a4f9347280e053ca64882308862e4aa4fc3930ba22d4c5ba8b67076613dc5288b63038e052ca4f816ca9a74aec0b554d1829e48caa67c81f0f9553362048f4ca99713f42f754c9975a13dc5cd54c78de62882a62c5ed07d6154c0e354c3889a3d3aa60c9ed145228b44fc93638e0e15b43799362a97f2de46138bb1297b4d1c1d692c1829e0b4c38492c0a97728845b78c1f18362e9c0a78707268e0eb416992c1a58222023dcc7b90f854d8e9b19346a97335a467881011c5552de21884ed08dd52d61cf8151296734641f154b1812a0cf40ac917aa8e7065ca395475a8ea178aa57c419028e48e2a56c7690d3152ae43d8832a953508425a54a78ca2083aa52c00b0131125e2b58496a94702b401254a18c8a17e2a4fc443104552761dd8adaa9371c9c1d88738a9334bbc419549786161f3c3c45495880a16daa49c33907e95246220871ea91f101c251548d877651faa45c5bb0bc1522635e84bea90f4a348a4548581920432a41c40921f952061da947f819206f2a3ec69101660952a3dc3af037551e63ea87d3248e45164409144a50b063c1d98727250951de382871ca8eb490c9c054738e5a0ddaa38d1b90819505e0659417096504260658108a8df032c0db546d8b9616daa35c3c5254e1d32a04c18f281151a610f906ea8cf1c1c0a793d88feb1fd43d554658c6e10920cdc19b01c60712a31c43b0ac94e5e0a89396a75b032c9dd48118b7e20449d6851aa8c3146c9828718a83b50740db545f8c0e1bdaa2ec47f0951516e3cf8872a8b34a642f154578dca1bdaa2ac82f0e39514e3968752a8a305640c3544f85e63b02a26c431097d512e0ab8180a89302440bf459b88ea166aa23c501094d51162a885630301510e2b18182a88316cc253543f8c76109aa1ec42d244d4ea62dd856909ae10249d4543b81be00929d7d3af0a3d50e62e592a308f650de2138637094d50d602e820ea86719949a153f1885a4fc28b9c4e722e54b2e0388665259550c694685e0a85f023c0bf542d82aa49ac8c59262a8570b6437654298cee141c2358241008a509e31f8428a84b1c1c973542382aa4612a10c80f1071507e0aa8186a83b1514258541b899a489aa0cc3ab031e4e2a9bfc15726fd505e2cb81b6a82b0e4c3a6541387564b72a08c56902624db2a07c057047550361e781c6a8174c7428f540987664d52a03c14f02d94f569ea8882a80b05340658169279b4aec9e6540381ca4612a00c5c503594ffe2b181c6a78313b49e053fd880e04c429653fb8af21bbc299840727934f2422853f984021c4c32e53f78e220f3c3a95397831e4e5a9fac05301314fce0a693f1819645529f7c3cd27db1cb43a653eb901e1e6a927c137249d4fa62ba813726d94f9e33586f30a354f960b593e38a8e1c729f0d24d02cd4f7e2ca8736a7bb166439c53db8f124bbe0779275228b4bbc8a253d98de604dc919515f8afa457a9ebc4810d6e12fa418c83110954f5640784b2a7a749bc97d9380a45f4ef49179342a7a300f404c53cf815a46aa9e6c799101a45529e5d3bd245e4e023afc75f0f4147e68fc851aa2a715bc8a953c98a8a05ba9e3d2f70e954f1639393c38e0a1ce2297c6ef0a5d12f634484bd090d4f0621884c0a77f11fc25153bd829e05ba9ddc42d0961209e333882710954ee60208422a31b17148c6415d82c605729dbc0ef1066178a95bc11d00f6021c95b466d8cda146a95bc47b0b964a8c8be84a7023206a435180db256e109a9dac5cb260d4ece93b85e2a76314749d7c66b106a178a24bc4090a3a125c9d6c80710394db62dd936ca75712d4970873aa753147433588350bc14e9e0c881a8a74b056c01253a3838a06741e953a18aea179a9cfc55323094e7631d8424a7374c1428d46ff88f612fa37cc6ff0bfe1be29ccc5c50bd54e5e39383ab22cd4e5623a84b0a727165c258536d8bc220d49adc66b24454d162f0866d0a3d04be0ad812ea5931d9c41452b5888e208a8eec1ff23b94ac60a69370a5174a2c0b7517f808e45fa945d2bb106e179a941c0ef24ab20cc2f3522788ea12ba911c6f30a3d47b60228424a3d3001c3ba51db8862119a8e3c03d008214b28cfc16322c701642b2515f8b8217a2298c0430a6105760ae80249007125c2578809100545562e7936c8b1716042c54d198b9a4ad23cac5cd0f29259e00491c690fb176c8af487983b6458a43bc58726b521d60c7934490db15d4945486b8b76495240dc5d31035219613791e890c715bc8aa486185ea4a0a42fc4ed256121762e692c890ab0b144b341e38c56078a428c1db23d91a5e30c8696908b076c913484383a2488a208c6230821210610c8d18907b00748ed47eb843a467a0ddc5d3037507de0e881f68bcf17342f341fb83a207ea0fcc1d103f109260e982488497074c125440d87fa1032207c3fd081d102e1fe840a8a43143429044b18b9e) (ReplayFast.packedGroup 6 0x4aba3b1c5a50b460f1c9ff83c70e991d7e2e194ca8a6b1ffc2a442fb89fe17ba091c5830a0617c2067c339067e0134091875f1076033c2b687070a6a171417e86f305a61d8c09b814f0df2317475082fb08860b6c3e381930f9e06ac96e83f107564bb453947638de6033c2b687070b8a0bf44f787630b7e292c5cec409150b4c7428d49f382a2504a3b1c5c50bde15b4286853513e61c1c4e58a150ba605441d584e525ba286c3ea842d0ec5292e2e282fd13de27ce9768a0a93df1d64a6040cf8b8a0bf437c86f3019e27e241dd3091075262e0c984870b6d20ee0268535107629fa493c19305b520ee02685c505fa0cfc19c883b0eb252ea41dc12302a21d7c383804d0b8a0bf4976892710762e32495d2470fa9249e2e285ed0ace17bc264812302a2013417e833f124e27cc4c5806f277a1e24077880927e253745ce4927824605443af870710770b4c0c783ab06161f54923938a8ebf306c19f804d024614d42e282fd145204dc2b78bb125ea2a1a17dcea105f60b6c1bf81930355048e19c8b790672048c5b745358b8a06440d583f129890bf60cb838b0355048e379804d067e0ce437c89ed019f04dc73b404d8a6a0ce419f8a4b009a2dbc38f813124b62dd2026c33f14961c7c542883b026227bc0268c17174e4ab4510404d867e084428681510ba61c1c69c8927144e24ac5d686f305a6063c1d592dd0fa21f543e4866b02461e4492387631682495c17e8521280e06fc06781e3005e01343af4d398b760544379851f10321f3c9ba941313f127be53f8a8329e6272a29ac5350eb20cfc2e285ed0ace4bb45428a4b0df24da419c883b252e04c498493d11a7250144fc89ed298e27baa02d40516de2d8c4c186f329c15016a028ba717de54444d854058e0e05342e986f3088627bc5c94d3994a2298c53989cb12ae29fc169806f0de634e2984c5c526114f4e0638112a67b30240698b3aa5eb063c1d5912d82a24a549c55013885a50125b8c72b0ea52a1619f883b0a6a0f1c0c881c92556056c0a4804316e2154c52586f916f60ce494b813120264bd42d1872b2a1a17b412b837f0e3e44b45428aed0b762bba896ca8515be2bb457082d30de642e628f94cf05f52a1654286f31c46426c1398fc6950b2e9c5b78b3b05a62a12811d12d21720bb47dd5013a556056c0a4804316f604c41f887592a1a1c7c2dc901304a23dca809cadf29fa2bb25bbc7a50ee92dc61c78a4f851a465414b4a4b8a6a1be419f833910764a5c0988bb116f228a41698a4b18424ab454392ab02b605240218a4e950b0ea41219022949f3c4c1f8838f20be37c47cd827315e1292e19f83390a6a04c42e287590bda15442a992af2612536229ac83b067e0ce429a94be943b19dc283846a93df0b4c78c45358a6a177419c883b067e04c4a5d856d13ea27bc5a98bb513f2053c37985d12816110c2df94c9172527be4f789f58e0e1c145be49efa9821bcc2b6940b0e3a163c43387cf24ea519c0c889ef16fa2a2c169814f07560c2a4f7c739268e0ecc5284535867220ec19f81310a6a1c7c9e987072976536c5d6453586720cfc098883b0a6a064438f94bb13de30943798727293d27be2dd94fd29ed14d629a951f297653a497389f516ea4e5c612453593de14d45278b728a6b14d41d683b914c127be525871f143a2dc44f78a5316ee16ec0a6933c94971c1c8098a4b25ce2a12525ca4b175d404e38383ad077227d49738a5c943b1c1450e93d29ee73dcca929523202609f46e1552584ba09cc1388dc8aa4709941338dda9ee7548c7c28da104d63dcaa91d5231b3e09dc7bb552384c2097c6d3536980124da2a90c0432a1f18f48e8550d832206b25bdc00b00360522527cb5116f6293c1d9950ca63716ec98d53d396aa1c14a904b6d87664aa2542cb7117522a049568a22949b1bcc5b64a4b87562a1250ec3b3149527d6a768a1d169e27d45d18a5f175e1bcca8793d28e3f15cc50e44438a1a110c40c88210cd6208c3b6886902da111c38f4a4b949a536c5255521969e536c5a6551f8e0e53bca76870516aa4aa45295519829a4a549aa5491808a10a229acc232a322eca221c50d0a6a1484221816d0f121db441188732921110e221844d1046219c38f540580de5012a8ec58f0bc5546e0a8814f1391546654492ad145528762b6857b1439545e2df851eaa2b16ec28f5257870a495aa89ca1f0aea3052a88c06f05a633faa87c58f281554365a88a4f255227aaa7fc2d31301537e0e9825d03c53c4e78994dea9e7053c3799374a9b71bcca7554aba9561782789cf1305d2536aa75c5bb2815534e0a792dc907753cca75833f0716065c0988339035a16e42e285cb29fe1c1441d857325ce178c5108b6f106e053ca6952bfa57e450aa84c14f02d5537e79c94df1e3153d60948148a9e70ce4a7594f3150e309ca848b78a9e70e2c0cb8131077e071c0a581ad0b7253cc60d856f29ea542e0b592bd0bc554261c5870902a20ee4a3c830b2a0a0ba4a8486f91e8954261f795078df23da2a82cf2f07de3ceaa81c56d2a031bcc2df940aa9ff307c6028b7d0ada16fca7ec6f30e0e502aa7dc4090a3953e6382870716e153de2b68b7d0de61c14a0554f58b8a3082a79c33f145153c638e9243a4861782a77c7050e0e27baa76c7050e0e2ddaa75c38b067251ce1e0872d28e6))) (q (q (ReplayFast.packedGroup 6 0x984ac24c358bb217543ae4c2d985a30d410f8c92985b08846164c2f991230bc1118ca8ab5b56b453855cd87662d22432c62310c9572e33f82489713176c65f8b8907760ec452a4b898bb2176c53883af171157262dd8874985b089461655c796322f9c3578bd2ab8b195c10455a780ba081a65fd5a7197d570e1dd8b88ab7b2c440658970ab6f19f434c4cbf8bb2176c65f8b0d074e28e265fc5d90bb60e641cd8a44993b1944adb4c31997e323465282110426087c64e95bd1861570602b820aab7f015c10355bd80ae56ee328820aa72f1c249cb55b9874e0e841cd8a46ab6b56d43d455b78416006430a55b58eee02eaad9c3b9075a2952ad8c5d90bb62c0451d83b3163556be0259596ab5b0eac5c455ab8bfa0962ad4c6570415569e2ec85db074a0e8c1cb8a64ab4b012c0fe55a381e603b2ad0c05301e1567e3408248ab3b1914334559b8a525242accc4cd2955565e32681faab2b192c0fd5593815a45baa45c56929155646334958f905a1ed2ac6c65723e132fe65f8ca504423232ac5c5850bd90c267d390eb044241b2183c3090a8e0c1aac4c221044634aa05ec035081a46e405e55878c720a1c35454bf8c8a52faac2c0a72af952fe30f94bf2b0700cc89d5581a39a10940208240aaff11848e6557d8d020a7c16687b9049147be027957c817f0b348f780beaafb192c15182cd23c207eaabdc0a705320922abcc58525894a0e06584d5250606ea39dc6af0e7555de21684d10961244e48a89130049428e7548f9f05d6428aabac05502e63ddaab9c6bb086e12faab8c5c708f6139c351841b0941038e071917888cb11943188041084d04262678108aadf15c426885e0824f049c0558024aadb15c42f3556b910622144079299095e14dc2f055598b0202140a28180aa4f050c83bc5c903513e166ed8f85050241da81bc29704a53eae020863108ca109268fc7052a4d34560a1852c9a273454110821b044a344a68acd150446085c68f4f7b9ef63eac83c4d15aab234527d5cf9104fa379a7bdcf7b1f6209cc7034f7b84e209dc6d84f77807a0272132c2651f56099c701426584d609946d54dd1a06a373413e8f789b9337447bb8dc904d2369a7bbc26f1eed37467028fad04ce40da6bdcd7b04d609f47bd4d7b9ba209946d64037806e00ec0198d7aa68b15a49a255698f0620faab3cfab1c0609cc8394f7785023ddaab2c04d068d3efe1308de88f9b20843e683009efb3df47df82631f1d36be6d78fbf04f63e3aab1c2ed1d7155867c88db104f63f02aafc34f1df1557681e907d04c23822aadc68d04a5556610e8f6a8fa3063c4f983ab0fa1555e31c913e9d3b42a474e82f71f25555631c81ea8fa31f443ed8352aaa717042be85ecaaa315cc2f1554f8b1a1782aa6c19126be462c06e83eb2439552e2de85e0aa9303940718024aa8f03ec71f55458aea137403785e7257a4ef2aa1c837228555060218532aa7f010c023852caa7b172494d54d782a21c1c2b983b929ae5266a4c85e2a9a313242f3452f905e4aec29752378afe14ac91b86ef02625342a9dc57f296d54e609895378b920bf2a9ac57b02d554ce0cb81ac8a5f15ec2979380aa63101c22a452f8a5e05aaa68c70729a154be373952d8c6a1bdaa95c2dd0dd61ba43a655298dee18ec29655278e3a4bec39b55258cb2083aa91c7d71025547e2418024aa2315fc91b46858d0a121aa85c445104553f667e844d1e0553e61518ee2a9ef1d5c1e383f6836317240a381b081bb4c7406e521da2fa487206ec0dd08e34c740e581c902be11c2a79d2f70ea153be2e493a6a9d306540c994db810e01ec01241a7834e16940d854d98756447aa65c4fb0239532627686bd0db553162ba85e2a98317fc16e54bf8cd2521e41687aaa80b172c0d552b3841e08f2797c727295527a60ce81c8819f521c9c5404da80a4acc19f80cf0e3e3cbc02686f30b7604dc28f866b10d220843b693e4809b3cbc19f8339009a27a43ab94c093d35014a5f8f2e927f1bcc7b4404d809a5314797833f280a4acc19c92e70e024fb4a77404da5663cbc2dd94050de60cfc067871f009a0ce417e85cb13d224fca64871d10d219ac28d8a15080e135c50e8a0aa9931d5ca7749e98bc220dc417871d0e0e27b249fd42513d2136c49f54c59e5e50141f794bf8de6541aa5dc60b0df528760498a1ca8cf1c14a754f2f867e033ca0292b3009a0ce4a338f2ea93f0b9c18554678e3e519c1e083c716de29fc4958ba6a8cf53e41f783eb14422dbca5d814f05fa16e4a038f3a9e5f0ce45b794051e5e0fc41c58ba712560b4c53f931d05b63c6a797c339009a2dbc37c8f2f28ce29fc1da8b3aa8cf06440d354138716065c0d354078bc620dc41792bb25e55016a028c1a9e5f39c479782f51e89501619f940514514ebe2dd93aea80b4acc2dd8569067204dc5bc814f2a154ace06792b318414ffe3fa840ca74b141c08e412f833204ba9bac3ab02a227cc0c787d5248e06fa959d2b3067e033c51352b3819e01349598c16a63b056c8a352b38de64aca97ac19103554ace09b86f91ced4abe13982811d2d496e4f682d313f1495e33480750ede213a2adc72d0ab61d3269cc4cd18bb11d42594a4b8dde48ca495c9f312565062504d2b30f1127be0af93a485f7170c17d483b8ada15dc50447638eb21d8c2f685510aa6) (ReplayFast.packedGroup 6 0xec4a5556a98d421852255c5510955503ea07809893cb0e4c4f28ca912f52ea638293c32cee1c9c4fc4b3d87664f12511ca23175221b459e549ba936290ab53d66913b15a964fc887514595a8e1dd8b0a8db319cc36c84810d5151fe1e093ec95eb2d4c528887516f927961c98ca9148e279457a814d28fd5a86393969f89b652aa9a5d42d26955a76382949aad371724a8656998de619b2b4bc0e123095a562b985e3106e20bc95d93e4ad2752c4999569189b63d5aa48c63729215a3e0a181a6ad1b1c1c38e568b881244828e9c83f09b6474a336c4d7081219b42f05689ac3645f2af3c4312676579c0ae56878c7a1bdab42c5d90e5a466c1bc568380ae083a22ac66508a95a06a2b86f705b20ddab3fd1cd0a6559f626d954aacf71604b0b567980fa11bab3bd2c70e7159d62de94c4ace70ce496b56718b7a4cdcb37d2bd298959b60ff823eacd716f443a566987760324a5596678b3206eab32c1432c6e598e8e38180acc3065cb2fc38d035959761c09310ac1b053498f4b55873e0e645aa55b9ab725834532565bac26151c9b056598012002c073525d8b0613ac92e530d81920e8c98681bca3270e9c43d853b2325595e23a80cb036e4fac258533187ce4cc4185565587024c82979c14d0e0a0e9c979964d81de49d4b265653870e0b1c1f45651874e49042cc9268a4df053c0b5912d0f12166493a926ea61f063c1cc930ea5e71f7c97983e2a6c316fc9b0564f827e051c01252f38af6219c3c492f290f71c141d383e7261e1f7c2cc887aac9b0e9cb25d3c30b324d529a7c39b269e1d3a8b5c399029a32a48b59234ac9303bc93a81bb0b324f0ab23c57b0e4159163388675254d590e5378bd313322d7c5c380cb26e959063798bdaac7f06540d6563d84ae17f48e8563b880614442b2537d8a1e2dea4c5c01b0a2a262a09ec581027a4df29cdc56d273558e6b1c90910d9e4252b1cc6d30da24232b1bcd150b024e74b0b537f8aa64dfa825ce2305da37c2820d0dd21e612547004f7d9efa410413a825d20954106849826920391f363e69516a02b405413d826120814056840826f202951262fe86050cf1510e2a89442a667161c0489333289158d62d185b503512b3e55a8acf2c671c1454256319afe35d413a8d76abff07740ec83329ba30244aff8dd0ac1b0e64b06562f88de11a43188428ac5b161c0c08183012a0d0ab15d62b240d4b962b692e4ac57161c68a814308b20602b14c87f0fb60d5ab13c5030bd5589628685bf104947e62b686f32a021c740988869030219ac2b091f88e371c6c29c8722ac471cf49708c5ca7374e6c39156218e0e4bf44f955599a2a585caac939cac3f056404788ad867a061a455c8ab115a0092b0ec8b5116e0092b0dc15701020602b0cc14303512a162bb85bf08121bcc5425617828646eaa5dc5fd29755856388870b05bd584e2bd81372a0158462a785eaac1f13cc2f5854f0aa613042d981c4a9f716fca7d560d872a0e6c5294c9d83b232728f7c21b23dd519e2b994668fa30b4c3e855b38af64cd29e5c57b279548be2bd922ea53b0e8c94e55b1874256ca5c4cb892b6155ee130957aa68b16ec9a255878d0e561a2adc3cd0ab5544e38f9512a9030544a4053438af64d0aa23c5cb288d10be2bd93bc87ff0ffc21740e38906038a41dc57b1075582e0568250a77f172c9df540d82c2503242fc5d910bd078e0e781e2882300d4208551f82aa4a421aac57d06a91d3e393839b2785131626284c30872547a1fac75707e91c3e387870b254e4a3c3a752078a1e481a257c4d1085a12bab04c50f0b9212f62db80af0979200e23a8802a6db100430886010b924db2b03c4752aed236e1cb839511b5581678f83df1df958061c78292921b58041c7890d034d580e369811cac035804486942eac03100468a95ff1266180430886fd2bca231c300801123a20c22affc6090c02344c33c55e58de6248a486c131080234544868922924b100420285cb0a02128a486c90d0b764c24496490d921a100449986f30a3e19ac41a9309125a579426495f5121e4ea4ab7891b25462472486c5690ada15ac492937b121934562e48d14a6af10042029356abfb15f42e0929aabf7100430886010b024db637b929a9f171ccc2db4f6f8ae64db2692c7051e5d344e28395f49083344c7c588411ede087c6924dd18802100c2c3846c84cb09946e855f9876657de39c85470371177e03685deabd7077c6e4827f1af50db61b685b6a2a340dc8178275202140de12e826920d10a3e81b828e9223161c20084030cee4542485c7112bd5242648484cd09ae242a484c91109a2242268ac5811a2957d620084030122161c23455f389ea57baa41c4cb290557c66ec8dfb04c6371aaf7c405080652227ebc507012d3e2e6898d311f1608547eb55ed8b9214b2af5c1590ac939ae73582ed1cc957a638292e6abcf036c24184c0abcb15a42f051db89da476a1aac5c10a590d4e1aa859906a5578e2e2958aabc315cc94152c78b1e16649634c2dab0a30b2aefc4d917755776004800b01e1576e47288e90c2957665f286af17a1574e12882530016574aaebc0cd14f5575634986148fd707443f54c2f80ae025a616cc2d185d48f61f3923d0e79574e2fe81eca6574cac8a455d1994a09ec66155cf862e0f62ac2c651041132a60c793549927)) (q (ReplayFast.packedGroup 6 0x122c382838b0ae64b5c19c9503175215cc2de889f113a274c5108147243a57a42f08837105e1c8432f86651416141c2bf84352cf157a626484d7099a59c2a1dc3bd07e52ea62f1883301de278c4a384db2cd1122e4f28a2c80fb4a5403e95e92d3101f6b4c943b0e0a15cc2de89f9113e22741d9872709162ea4a558147243a220426b84cd105e282c50d87210afe01f432f94b6ad3350eca098a2cace3282c50d80df00fa046aa1dc38f13f2275ca1d8757078a1c443a889e32ab65ac2a1dc5bd2d49036e06d943aacaf1d5c1fc52958ae604c4b3842b9944e0d6494a838b05723e1e3ab83c107ed0ae61ac9295184a2dd438283bd2ce62d0456696130776305c2e481472cc22bbc0f482b903c23e1a94ac131175a05342bd8b41075e4a52a94c63d23e94a5694a8ca88b9b1b4408c43598b9a2a0c1ac85cd2cae54a2b3fc5c9237a59fab40c6350de9595e51383032d021d5cb2b56818af605443838c25077249bca3c9145061620bc1779380acaf0e2ca9b956507f545163cc9144a78f1af49e356258f324aecad955e7a37a1094299552992562eb21acc5cd06b22a0aa64c5c90b6d0d662e6835916e9526e382960c86b351ac1ac83c50eae1c444f2875115de2eb4aad96b116810d66a3581a706fe0e2c5778c25175a1c9c0c783b3278621fc3ed835904862d02552cb8f0cca2a92a09c3c50eae0fda5a5c42d2cad2bd62e48a23aa5246ea43ac6650b7e10249cd46d983fe00922e6c8750b9a272c38385730b7a053c36c96132826288c2f088330f9e298c96e83a91485288e26b8a728db31c1c511946b2c26504c36c93810dde46f453f46d98a0e15cc244886710e249d494c954b099a1b645a54a238ae62bd48de86ef1445173643a85730b9a526ca64954b09ae282aa64c707106620dc3e7882f13e64b944fc95371441526e2b985bd29361bbc8de94c6a937178c41b882f28eb1c1c2b9871c8b9b054438383030ae616f42e69675293220cc41b80ef105e4aeca0c9343085e51d4a4d8447104631bc64083f1034d526e5fa87571e5a2e4ca9b9564a8eb59d441b882f27021bbc18191bd2aca15ccb3a883725764cdc4179381106603bca0c85bd293251d41c59680a8eb50543ab82f5219d4f1e42f94c90b62120433993c69697298c9a38a8a8db329ec3ab86bd10be1b64a644a238b7a51d24a0c5730b7a178c41980ef144650644a04a23a90250644ec4875944621d42b985bd14a229cc26b93f30bc220cc40492751696504ca49ca8b14c61c14a4d5413aa6e29fa5a5c3c50eae1c443a886ab0d7a50f453d4a2390ea15cc2de8a2313da504c2e482fd1416135c2f0883324ea27e4a498b4b1459524e4fc889f078a1d5caf383f70bfa0e3c4f182532d62275aa07d40f048151ae1c781a6a827282c51093f38ae616f4b4c4a2390ea59d441980ef24ea288ca09953727e651aca0496a3175151ae5da8ca9075e2d1aa09d6752cb620cc07785bd160a5a9cb398ac90f1a2fba582c3c50eae27947a38b05174d49161d78ca8944721d451185c905fa16f45b184d716a621b457f5243871e0a5a43ac875139621d452894130a1e52bc2bf91bd2472100420b946b248a141c37785730b7a1bdc54594930e0a29ec38e84cd24854916a0991bd2472100420b946b0dde15cc4ab8a8b22861c14922546ba8d61bdaa09d41314fe584c3828a8aa8270f143ab87110ea229fc35e93e9099a29ea57aca7f2d5a255a43ac8750a0e2bd4b5794130a1e52bc2bf91bd247254dc20084172bce15cc2de89f90dee28b41d9872729261c14a5584cd1435579e1e287570e221d44a35889d251d524e38686132bcd504ea099493145a122e38285730b7a17344fc8a21298e063c1d98727175252ac43f866b09165892a49c73529255ac61d7955cad5f141c2b9814d2cea20dc95d816f00ce0472b53d41528125a06b2d8ba6a82b596c60f53f3878a1d5c38896350e992bd651191bd247254dc20b8af513d92d2e1d98ba895eb16f4b3a883301de2d4c57a86f728ae32a43ab870b2829288e4f6965b16dd25ee09b86f32a2d21d62de897b144615fc8de92390802105c5a593f310e957a638285730b7a178c4a392851066136c07796a690eb27e437b887528d628b29f9c6ef0ae60534b3a8833106e03bc404882f257605bc38e871b00ce150c382865f296e1bdca3589b91826136c9f9546b8e1a184c303875728d52d2e1c58197077a5a02511c97b14462d2c4a385bd0ae6178c41980ef09b6524c38292852d4d524e51086f30df228b44fc83c50eae447c1d789e2969715cc2de89e5128e28b426d87050bc220cc077966913c5122e245851a94470534b3a883301de288c1c59361174e32a4582c3af1675288eb3a8837257620cc93a80ef12f62d2c5118705281259dc1dd95e91609288e0a68a2326c226c2511c14d0b7a136cad9936114460f143ab949315912d2e0a68b4b2cea20cc93a87052cee0eecaf48b3a969727949b08c1e93cb1d5c989497bad5e27b491c8417237a16f42b985e3106603bc4bd838b0dee515c57a86e30eae27943a6497b8afe46f437785bd0ae6178c41980ef169625ec65483af15fd2d2e2e4937292f705342de85730bc620dc95d882f10662024077897b09b605bc38e871b00ce150c32f94b727e62d2ab57c9ed13062dbcb56c4db27d10fd61e283f4ad57) (q (ReplayFast.packedGroup 6 0x65ca004b57a6f62d5a61dc6ef237a59025abcb4b2dd60e345719497133205342e98c3b2cb61c1c5ab93f117b52d5e5ab96f38eaa4c4ab75cb4b071a2b8cb75814d0ba626645f38705187702e42bd96f30dde2efcb20857d237604c40b591a518761e242788823085a2f4ab79c57b0e3a21c43c8816f00de2efab78c7052ca12d2e5a596f12caa5bcab7ac409174d5bce0a69497131e592c58556f1969659549798bb4addf592c5a356c58af61c141d396c4addb1d54a6e4b1b875e2c6a9f8c14d0af601bc26c816f0f1203bc404875527e2457c2788bd2969705342e28b87031e4e44b2d8be717b61d54a4b915f25da266426484f1177e2d2c5e956eb97ce5b6c38296e9ac262f6ab6dc5092349525e3aa92daa337466c43c523387325b6a8fecafd2c962602381c703259101960328024941328245134d6f873e1e2495d80ef0f9e1f8c0de830d05460f9a5c1c39f029a5b848fe83e2941335bc5048b82a3fb1c1c0a691fd05ea0ba4a4b9534a3fb1c1c0a6938123fa48ca504c1971cb2596c0a696e7182e2dd42e487072dc20f8c1bf81af02622824a9a56e787460e7c57e4d6f9ade289ab72c38707c15b8e1d3870510ce21cc07792750fd21cf49e183e70552599ab25c2c3261935be72c8b8325e6596c0cb92c3182e30945a085d907961c44989872d28a61b0c36586bd181a034c6b752c387462d0272ec0ef24ea592a72cc05117c135be24496091cba39642488d6e94132824919512d829a44b49c582e725855b86383857b0fbe1f8c3e7882f25760c2c9c082ef02d548e61bf83e281bf101c91c406582ba07fc03d80df08720192b6fd16f2d5e06542db56dd901e2072b6dc39f169d2e0e02896d2962b2c541d18399160d2c565c183af16295b662fe86a504b20a42b6bc01503fe058c8da8336a8bf17eca2f56d58afe48e48de841726da1bdc30986e3295e41dc0ca917d02ba5ab2b69ca27175a59545f056d1852217b6368811c80a3014487d85ecad9f182430887152c753e2e308860d080a3e2a900c23924020902983c6f31e5543ee3ad95e28bdb17b437c90fb260e014460b86f321f20cec5ba87072a065b3609881a6ad9715b4a055501898e1b2c260549f8b2a126287dc5ed182e1bcc37c85bf0ada4c1c0288757184a1c1487d949f0262502aa4fc7050bda1be460b930700a25b34b6550fb8e0a1bcc2b6833b07de4b94a808b7510ce05441dc87cf293e43eab66c5870e0a1bcc2b68183029605645ba92e52a0243341dc91fcad97305cb61ca8517e147f617391fca9b3014c07353078bda01441c586f9260e5b0c19d83eb182e2eb45ba86f329b15b0e98385ed0df2305cb5bc6f321f14e9619a832d0e1a0b82983c3ed07e217b437c838b182e2eb4983875718494c1e37983b321a146c604893a48bdb122402893070bda2b3468a85812c2e18ec0a1946b15de46c4b3481e10d525582a13cc9b18be0bac65e530782861604a1394af2c3634542c096170c76050c2e495fb0dee184c983542782863454b1b968f00820fc40bf45ed8286345419f817f012a0104b1b405180a217b4b6153e7808e509a98fc423008a069a3a8c423084247340208631048117b62f693090ea12c16362874a8ea3171451089470eb64deca6e856d0b7e17bc5058a1b0992102423a80cb085a12c49f3880a8bdb4c24b64804d0bda5b2c2e296b70e0a584c0a6931f174d19260378d108bdb4c24b6487590b8a17b42a8947f009a4bb42f784c929ba19243a894132ac91d46026809f0af60dfc1c783eb2aca1d443648b052d9a2b940f086f3026e1f32b66c66500e63582324c14d12c62aa455b864915895b2e4dc8ad50eb64dec036809f1a215b263ad8f2ca6931c1439383b326915b1e02191f4ad8b1c7443380ef24ea4f749aa56c3944e0144b60d65b182d5afe4fa931f2d7b24ac5be56bb8bfa17fc39956b982520b82702c2731c090146b598050ad6f0e2ca9956b5840e08240308658ad671d6caa956b188c2471c21256af81660962b56c435240d5a9e8d785b6ad4b1a1c12b56a383ae076c146569985ca3e9a16bc1dd05ae477aa2dd38128b65062028c3dd03660142af3c5510aa60cca3e8c7d12bcd59e625c85b6ace3010c0a455479a22551c78755ff8eb60fea36cc5530aa20cccaff86d8a467053491956698bfa182c37b55e9819612c2a39c6e50e6617f4a2b546f8e0e1c1455150b5a19a0bc47d34cb98c0e082a5f6c23b2d0609025d4c14d28dd0c9619283230ac9250638887508faf1b9cb4347d18c6a18dc2994649831e2d2a1acc56d0aee2fb203ec475099a1abcab5873c80a30d6403e8ba900a204c494a830328e60ffea6b8a2c80a30d6403e8ba900a204c494a8940859f1334aa5405180a2535caf44051860604c494a929701e61d5c3e883fb068e08444fc857302a21c1c2e989f326ea0b4c3ea87cf0fae42d465c905f2532219c3fb8385059e552c39080510f8a135c266864907fd1f46181837f071e27e492d89d71be21f44130905eabd304c494a8a2ca853024ca1453c78eae4f1a94ac1512cea4af4a9a4ba9944e0d6403e81310af64a54af48ba9184957a61819473871651ca94ac07d06b204c40a895350f1203bca0c8baca4df18e48e84ba9877249ba15cc75707f501f61ac82b9252a01f44f6448b87163e1a03ec35905724a5403e81310b7a) (ReplayFast.packedGroup 6 0x16142e285eb0a0613c45e08bd508122d5cb6e91fc890f1bcc3a88689100e15b443787050e3a21a433591fd0812121c5b1486f890e2df2403c1850b8a28242c296268ea328240c285850b8a17ac2848689141206142c285c50bd6140c3a889b92c6626823a8c6f30a2e28240c286f90b0a17142f585030d123cac786833d059215b456a8ab7074e201a391c47525011a260c28a09082f1d54af1418594125cbc20b92331cb228240c28707073e0544b2584870d121c8c2bb871d10ce21cc57e80ef0fd24e2c1f1818b06fe49c2391d713171d1a260cb8689071a49c459b4689832e2fc42bb91910e3a0b1c4398aeb0fd248e49384487873e29320c2c1852466121c72c41858ea2282420b92331cb2122439181850ea2105c9198e5900a21a241619713160d1a263448b8f081247f458a932510411c8e20b92331cb2282410882c90d122e3c55284d90aee21d4038872310de2e8a3a8cacf0796282438884171cb248cc244940b0ea206160c282c32e55061656b818506b24c3459b4ad7956a2a5c2bb930c8ea32b3c38883cb2816514c98984171cb248cc24485172d86527c16182c72c922a5c58f8ad71662445c3a8838d0d960f7ca4156c38a2e2b3c3888a090796502c989833d2e61527e28b9732a8172b3ca2992331cb24b0cb9a51fd8ada16fc28d4afdae262e8a526c1510e0e15b42df940b2d861c7220bc417246639645048afd0dde59ec52681512c961bcc59b4a4d94121bbcb3d8a4c95fb105c9198e59090e0544b258b40890f03cc24396e715fa47f41619724890f151c38391fc882f105c72c92331412121c377967b0de62e8c0c78b3707024a72344c6890a764c3a243c417090e3962986c3a32e4e4c32344c3992e51121eb898bac882f2b3c3888a0902b2161c2ec8489032e1cb41e59453293e143c68a85c9028646f499d85b70d12105c24380b30dee1b9c1be549fae322b3c1e5871128a6282472c9233293e5cdca588ac6ae6f5cd41d18b36ae6b5cdc29d85372e695cde16491910a8e150cb9ad64b2e0e2cc2a4fcacf07962824989871124663964a4f973529625cc2b9ac2c92e671be48365685ad0a16daa4fc5bf0ada2b3c1e5871128a61aac50493132466396419e97310592527c203851b1032208433580ef10121fa443483e725ca0e8c2a39649282e2cc2b98cacf28a63964919973107462a5ab98d731222f1b2c37c9116ae63133c35e8ac2a93f3964961949eac93133c598c6bd1661527e9198e59059215b450483e723221f8c2a38543105e5c1c38d865f0d96161c23384311819201e26c87050b7e102428d8819103a201c07792752c921ffc07a873908a216642a281b8900f206440e9275100e527c39c572f8dde5cb6b3d9718ae572b340c28b36ae534c3cb93c54723215c9629d9190ae475c245a05707819611d4b83553185860b2454b486f90de34543ff9530ae431d7436597178e220f2ca2941858b9216040a19637238e0612b61c86710e61f3c3f4830b2c5f0b9c1f15233a46626d20c2c159067a0612a66c587028652bcb0d8d1508025c5a9cdc3d10e9948ce72c8a092362122450492330282050c21186f92e32305ca668bf0a4672824028887700a2282424492332e32305cb178b752e422fc42df840927362b32b17c7072d8548ce68a85c90b02585caac96372a4e4734377945f029605640ab91c70316065c0bf92330686044c06381bf0f3220bc38d865f256513be21884ef2c5d51561d387052ca20f8c29d94550fc521de999867710ed5c8619e942eae2f45f4a934acf80a21d745048acf17e25a2437c97191ed15a2668a85c90b02050cb0b95fb0c761bdc30994af2d12549a567c0510eba282472c9717159e53b45428c17175a5c7e0cb9526959f10f40ac971f0df25c6487c833d182e10f42df8409159e4e6e332939aae3f1224b8dc5c90b025992b8bca092e2e5c6ab8ed0b71d660bac7d9571bae265c663798c16ae2f1604b0b86ef2e25277e06489deae2b20bc97249df8196277ab89c18f07320e04a30853b24815c4623a80cb250151861cc818f0702457492093ad0fc52e762b69460941301445ce8a08ae1f1d943ba570d87ae3cf2b85c7052a055c162c184eb0bd1395e8b293c2973b2d2c4be8b9d128e1714b8289f92e16251c0d996ed0eaa286c98980ed0196395ab85c97d16962e744a38a2d13c65c261d382c301920f9cb2487deae0f06f49f59280ae0b063c1c0929d13c52e765ce897d2db6531a5cec97d231a282c2bb9497145a5b6c3828a210b7e2e728c8d1910e395a16396968506f25c0e3488486ae03460c2db56ff858605449864e57868a395a9d6c82f27c54a0626784b096af136423a93ac969725f45024afb871a06aa4bed28116ae2d2c4be96f3068a17140a6964b01e606cc3aa96ed01da395c0658b8315f55bf617a8f2aadf71714b3056ef862615924becb4b25022d5c0cb85c52dde25f40d656f98df23caa4bec37f12fa525c5c1896c92fb05341d183e30fbe03bc0de80d312f95bde2be92b892fb1714b769497170625f2b77d2812de62d2a907c403241d50561d182bb07cd4a065a58b572dee0534a0a8197250204c4a9a87892c9a0534b775415adf24bcca0a56f9adb64bcc4dc56f796ae0dfcb7b814d2de25bbab7bc14d16ae0dfcb7894152db626e2b75c77f02192d5e5a58b5727e3))))) (q (q (q (ReplayFast.packedGroup 6 0x1be430c82bb05860afc34e851710ae216442691b7102e19a420584e10c8e192c79e85730e3a3b6c9028873062239c43f4962f1e29239698983dd0796514c36386c30d7a445c2ec8b2316822cb459a88e507ba1be47958f5709aa25dca65809101260d22472c8e911ca143c2e39511082615fc250846b08fe467cb275281872249c635384a6a473056438894530d721af421e85d90a1e16042b2843b233e050c0c052338a56104c37b862f08cd47f62b994f0a22f5c849894e599362263c379971297ab2e4cb2a8a0a966f2cdc0848e5917aa2e6cb8987550de6554c5fd4e59966e04244038c7f9736595450a4bc187460e7c57f4b3782122cdc2c28bc117ab170c3aa958a97835bcc22d8b2d16ce5bfc4d54b378212201c50a96f317062d9a403c7550ebd11ce29d93e2821311cc0848489100e15cc2de85e3106620dc41f80ef25761fa44bf85c9166e062c58f9355037227e40a585812d12599259bc5c92a4e27e49bb933696630e6458fc3a31615293629d93ac88e711cc40385bd0ae6178c41f87e90212065c2e48a4d07c62bf61d38aa587462d1a526c37f035911ce39685d9100e16f42b985e310661f3c41b882f149a20fc3f492bb1012042428781970b92121c55285b707c611cc1c983a315fe2bae388945316461aac35e84af166929362b98a4c954b042440385bd0ae6178c41f87e9106e4aec2438ad707c60e8c57f85d92daa04c40a1933713c5121e2e4819706fe0e1c0d5927102624cdcb3089d6830b0e8c9714109821206145d3818f073201442de879514110426403856d030a1bcca3093f302122e4a0c2c185100e16f42b985e3106e20bc41987cf090e2bf4552810917dd2a962de85730bc620dc41785dd07ba135c552875d183e3cb4382833d0e4219945644aa587ba4c4c1e597211e7e0e8c59d4185900e1be437992e727e61c1c0c2810916c5116e28487550be1042602885bd0ae6178c41f87e90212116c50480510212116c2b986f32cb651844fc445b88b6121e37c85bd0ae6178c41f87e9106e4aec41788330f9e288457e814d2a6a2cec0c283a305ea0f8a22dc6f907ba116c1a2930688b71bcc0c2c3dd0bba3da43ae97210e220f2c7ab8f4528a613341d186bd166904260c286f900a216f42b985e3106e20bc41987cf08b62bf402885bd0ae6178c41f8783106e20bc41a866b0de647f428f8f69090e04c426484ed0a0e1b4408484951ec1121e02885bd0ae6178c41a866b07ba147c243813110ed116e0c286f900a216f42b985e3107e1fa422d8a09974e25fe1cc915c88b701442de897f0de615cc2f188350cd6147c63f8c7d0262116a4bfc0510b7a15cc2f188350cd60f7450486f3090d215616483e6890f15ccb489461131d061602885bd0ae6178c41b882f10661f3c0c2859d0b3e121c283885512fe2bf402885bd0ae6178c41a866b2d9a488a084c3dd2c5a15842c38aa50212025433b846d080e1bcc8fe410987ba0d0c0bf80670212043c1648ac490ab141c2de85730bc620fc3f483dd0bba52c4b90931310aa26c45648c1f05920e9c1f348558992504422dc1590b0e060422d85650e024b9a243c6f900a216f42b985e3106e20bc41987cf090e2bf402885bd0ae6178c41a866b07ba488c098887715d5121e028848710aa024408e448782b206142cf85870df201442de85730bc620d433583dd090e28265049692962b13349ca4add8d86514a243c5bd0ae6178c41b882f0de64b94b488f570e02133499d89ae830b065c02885bd0ae6178c41b882f106a19ac41987cf090e141c0c2897f162a06aa4bfc0510b7a15cc2f1883f0fd20dfc1c68ad712fe16f42b985e3107e1fa441b882f154a594c56f4185890e141c26480510b7a15cc2f1883f0fd206140988add032e26c4b29965f15d92b767b78050830b52c42438507032e01442de85730bc620fc3f48184890f01442de85730bc620dc41788350cd620cc3e7848715ba2c56098922315fb15cc5b78a4d8e0e0e7c0a8830b149a2b5a56ec487032e1be402885bd0ae6178c41f87e907ba06ac43b837f071a2b5c575897f95ba594c4bf4aeb8b7a15cc2f18837105e2a94379969095af15cca5a4aa5930613be38392e4890f161c028848929622a94243814110aa0244277966103d22b246048aed099a07847634855a9622152567c6bd2e2d21564d8885515912a9602885bd0ae6178c41a866b090e2826098922290ab136c1648f04890f52c40cb80510b7a15cc2f1883f0fd20f74999818583560dfc1c683e907c60e8c42a8a9a80a328240c28585090e050c2448d150b8a17ac95c863b2d6206040ac880700a258640cb81b30a1213c4b21448780a2201c2438bda949b0ba438e4875873e2d4a437cd152c6e050c020817e900f21bc4038a09030a16142e285eb09e2140c2848487091221d40a196650296069c1bf96f090eb0e9c5f789b116de30240a8842d2e0d21be4038a09030a578c2c285c50bd6140c3aa84870912307c0a196192cca062c0cb814b034e2d541bf9240900f28240c295e30b0a17142f585030a121d54243848902b2599460f875193625c2459d468987725732243c6890e0a282424381850b0a17142f580510ada145c28196410e3a21a433591fd08122efa344c4870d1228240c285850b8a17ac02887510a12266a3a8c6f30d1201442438a09030a) (ReplayFast.packedGroup 6 0x489690d8118a36f1c141dd9676a2db4a9c2db4f15832e3c528a5c3c52cad43d6047811c903f4a6440f85e10a361324a474f438d0e205279fc70723f93c561c594d49db7172c2d9937922f939662d994469adf16cc0d64c7f80a6046263cc6952be209bc13d901089c314042e584e097ab017c9124bc18aee50ca5c1c50102392cde0a6815113d92cc65c996f517352c7e4d889a1081226aa575d51d27852a96a1b84a2949b0aec1638976941313fc8d2497f966a032c4bb493f8576278a472c6010049215e2808118902f170c40b4751858e0f92381d32d07d11066049811c809310648e3953f0091157eb7686bd09e216842d184bf0abe1d2a378c4cb2879106e2b983a70e0a0534b2692c7021320cc6b7916681a321644728705127e0344973875081a3042442c88e501a20f74378875d10ae1c0c0a18d152cf639e420d86ef0dee515437382e71e35215e42b89aa927f1bc447288592e4626d2472c70301a20f74378875d0212301447285c7028659ec3779713176a239e0cb81a890b303441ee86f10eba3cb4381810910b20e9cb2e8f4711ce1be47b486f32e322e9c5fd94d716de0cf418785cb2cc2065c78d936f05da05040f48ed091cf1bc442c965d0e06042447385c72bf6050c32381a9032e2402473c58117fe535c5b381592d12556242cc0d107ba1bc43ae87030212301442c88e58df224fc60f4859927224dc323484d8cca1c6a38bc4131a291c0e06883dd0de21d7438186f91ed21bcca6392f3183d1c0e06881090e064bccb2a8c05176a065c2e3814d2cc24dbc57981312a6a4aec3f19415168d1c0e1ee80d10de21d747968345021228b450a8a270e0a0e9cb2e85c70ae63d1c4fc830f032e278c78d96e32e121c8438e89470cbe0bb4280966126de3b44aab86dc8de321642e1884d01a2216438b86f909ee1bc438192f3183e2fd44dc86f3026e01bc73b8d0f11c74da49e848598de2034408489ab180a215eb848b2c909b161440bc4fd0bd51c5e27e91a48de35b6c378957901a21c0c9798c1f0de62a9440d470381a204245168a21298e1c14a2a965d25ca0dfc4fc96e311c91bc606896db02122fec60286f32d8a2854331c5850b8a14242f5466187022eb2323d5270b02050c68a8195032610740129303289513962aa85b689c34dbc0d385b32501121e3a390f488ef4d4c38d440b8b861394b0886fe836b0b0ca4241358b8e5862068cb3701a204d40da84770816042437786f3090e10f42b984e11242248c50487e30fce346441792990a8e55b439084c909a213743328c091cb24adc56444e18ae61bbc2e3967b09c225fc1f189f906fe0bd4a8c818b0359138621e85730fc61f9c68c882f2532151c0a6956d0e42227c44e84c909a213743328a1b128e4adc4e9448797f659ec63f440b966e034409a81b508ee1bcc37785d90212102c388848712fe28245cd852b1725121e2b986f30dde1f7c3f38d1901de4a640a5814d0bc616440dd80c7090e13845f7917726791386295967b17a9121e5f48bfb2c56285223bc6ef07ba5cb4b6941b581a22cc209ac0d1166e0424b898bad173615cc23b813506fe172c0d381ad0262062ca8c89f9028606d223bc0d12e262c7a0dad3af174d034659b810901a21bbc37981b5081615dc23b8bc1090e0dfc17484e108f31c1c0a88478890f2b5c1f18b6f1a3259ec0a689ec88ef1bbc5ba9719170659ec513440b8de61bbc205857308ee1c1c1cf815115ae0ba423cc30b0faa4a6492391b688ef2d9c5b7852b16c506d637886f30dde0f741e587112626445ca2986ab0d7a1ae436186c708ee11e40da8f3f1e02134459a8bf918120aec2e3966115d106d62bb85d307462cd421684d118f255b47a888330e2e202441181b5096911e698983dd0e220f2ca2986c70d7a445c5a08c0d0746034c78f8f3f1e023d0415f844f159a45b419e8a2688ef06cc23b83a31e3e3cfc7808f431e820aec16182bf0d3a215c42c884d102e19a426f80d30c9638cc76d80ed23e208b408e447796462cb42958b3a88171bbc5ff8bf10a565c62068cb370212102c2bb80d108ee0dfc78a92b909c111de2bb847716ea2f0409a4477873e5a348c783e281a3102c59b810907ba0f2c388911728a61af4068837f1e2a23941d18f3f09a2191c5fc40d187ba2cdc88b840b0aee121c06883a3026b0f8c3f18a4d1a31034698987110796514c36386bd0d5615dc21e88e711c62cd421684d11eae55b47a886f9106620dc33186612472202441792bb13c62bac25a871d266e04cc09a847708f2034438144878e220f2ca2986bd168230341d180d307c61f7c3f180ef105e11cc0de440b966e042420587010e22121c1bf8f150ae61c74433887101de4a642f18591229613863238b66890f102c38587110e02157c2a88b370212121c5f88b75073e2e0c1f18a270fc65a2441792e5182d121e2b98ad725ce1c745b38b6316de21c4919929929a1102e59b8109081613841bf88e51e2a191c24352b9ad1a219c43880ef253246de8a58d6f8b22178a243c57316ce1c1c0a892e71ade121c5fd4f158c8e2ffa472cb2d0c8f065ca6a44e197820f8c3ef87e301de20bc23981bd018e138406986470ae63462323cbff17e245dc60644e196822b5c57f440b966e04241ee83cb2626445ca2986c30d8e23941d18f451e7e3d0478f8f011e86)) (q (ReplayFast.packedGroup 6 0x4b8439f4e8b8e5a1d2a3d9c62f28be19e23d7c2f105e60b947458fdb29ca3f4205bc3172d6101d61fe87af0f661fbc3b0876f081a02dc03a56cd801a002c1b0828504ae182c17056c5832e487ab61c28724dd5ac61138206ad5f0b6c16e80150c0e083a752cea51d5a0bcc73f56918d0e486ab26c14f2dc20f8aa42c399031e15cc8b59355290a03bc0839254ac37063c1cc81baab730e9c93a80ef2c9950560de81bb0a765052584c3a3161114de26a9393106614daab2d56506891c6e38d95b8aa2b15a4a8a451b8ad2146aa15c70d28550d662b98358a9f715aca7d4cbf8b0e586a5c4ccbf17115a2634896aea80f15d4a0344438af2110a965c57725954f962bd93e4a43b06c490e54eb8ada53aa3fdc4cb0ff5599e36d849f0da9590e23e8692ac3f1b9c37e53eb87764faaafcc18f24ea03bc39395f89667032c0648b32a7d703bcb33961e8a6f032c26a96430bce16442c6853703764facaf456678192599aa0bc0cb09aa590c2f2839310661d4c07788090d56505ab3bc42d2835597e35384a8acaf13549c9564d837606f42cc8540ac931374ab6564389aa17949c98832ac671b4c36684a4ac5f1a9c27c84a6a68b04dc9a2562b8c7a1bf2b13c3a70fbe1f9c68c9275253254742a05621852647dc146561fa4ea03bc1dd85412919369e13d8da6ac33008c0088148ac2f04a4b3855fb8c6644faae6d2bd02d10b5e16c82d6ab17309c9638b78aaf3145428982dea77f4efcb2755738aea52d2a78c789257603bc41b94f0aae31e240b7554f8b76306aa85d299248e53c6a62859126a94b1e2ba814d07721c24a4c92c70b22459a9c9c80901de032c0de81bb0a8a4e4a37fc14d037913962eb847b09ce139437f549f826246f2911c573244549ee93d85e695d715cc5754e5d906e4aeca684109a58e05342b987051cba0422339c673293d53462b99336a9970bbc1854b49875e2d229dbc5bd276e502aa5bc6ef2cf65902a4fc66f0c2952562809280a8f70e0ca3d548f8a225252a44d40b15b552160a6930ea9071344574547b85760f92a30c6f3174d51668be85b6976f13545db4b058da22c12a2ac385170d476e30086110df545568ed8bd3019613548aa544d8de65a32911c5bb24452bee0cb8afaa8970534a9a543d8de62dba28dc5bb0a3521d61cc88748ea30e0c3a84e598d4e3962a1cc4f90dad50de2bf8466a2e719dc233452d8a1e175c23d84e72ae645ca20ec41d0a59433e86790f304da40ca945c0d3135d292e26e806f251514aea88852b0262292aa19d481168d50766548bb4a82f507426a9416a83b151425a540b831e502a271c47b09c65132a0dc79b01de203c419954f09614b4e2eb957325a54f5e0638393037945ceab89700882b139c23d95730bae10c49eb92d30d4610548b952d38c2a460c96954158b221782a08c47501965072a05c0c928f54f8e23d885ea75f13d4a44531b826e4c6a9d6d3f317e94e562d981a8a6f345940df407d8b7a01f299ec14302fd4cce93c928ea28b14bc8a2470f8e1e1d32996c5bb026e1bccb4a53238c6e10a2986d18d09fe53542d98aa4a60f0a0478452c58fce4a64ab64aeb90ce2bac43852b98c7e109a95bd519266e1644b3752958fba1ed291cc42d2ada20cc404941aa467014455e51f98f620a5a8b6d4590fcd3cfe02181e889d313a4a1c4b9d9a223b4410a8ee6969715cc5a54b5582a20e7c0de40498b0e05140244b4b8fbe1f9c575d27525322baa4b3c113023a031c26484b090ef15b43799620903f0afc1f3471b874e2d522e9c3451e5911e610c95ae88b715cc1cf94b525720ba423c443f83ba076c1b94433808654a208dc0d1023628142198f3f17c110ce068843316be1c1c0a88b4b17b615b428685d30b76116c5df96412d1a10fc8fe950b10cd116e068843316be1c1c5a58bdb0ada046c502964110ee04c4a75443381a22d2c08d8a0508661614b0f8ab317b655e45e485bf0a12116c5f387050e362efc20486652c822e7238dc5bf012247e2219c11b01a228145a58be117b616ec2b68433177e59049f98bc90a02172c87a8ab3109a21c494c881f2ade11ec5e9443397b616ec0ac856d120a241c04885870a0e0604b208131028204ec28f8f6f28ce19ac5f388690bb21c6c32f846f08d652dc4b385550866483c5e9917d099a04545e480af0b9610548b64b4b823603445028b4b0bba3cfeabc8c3b80a22f225a5c11b01a228145f08581120a241c2e486472c2e5334b328bc90dde2efc0ac85bd09ae3cfc5af4719826205fa21fc56d0a1a1c645ce886710e2208c94c843f0bc113863538296888f10b4265845085f705441da9322836f18dc31a929a82d71d74796411b81a2046c5f0816b05f61d540688be70e0a034408d8be102d64b142be8bdb029a4f620b5c0d102362f840b28b4b1791046e08d857b029a1404223819726de04c40b58789257603bc41b85e30b2206dc0638118888f046c068857b029a2e1c9198799257605ac09884e0823703445e49675106e4aec41788330af605340b285d302362d7c9c09343252a10bc3838131068a31bc411844718762efa08dc0d1179248e45c39675106e4aec41992750bba053408d931317ce46dc58c411b832e2f242bd97210eba176439683cb0e221d4cb2d816f17b6019cb04811aa47359d441980ef01a248ce65483af1631) (q (ReplayFast.packedGroup 6 0x58dc13d826f1dd158de77982611e11459e6c48d9704c6361a3cbc14f2dc114be0a7852e8a7f58dc211453d8a7e14f48b3454190fe1e5c393854124b11fd6315840f0fea078abd2c53902dd4f469e881a8aa83011caa057a3a81a16d49fb576593de15929dac079010a172c28093b52eca2a924b3c42d08ea259abd0c08f02254eae35793aa896f165425b579f85860f92abbc57309a25e7cabb8809101e20cc44185e10b1e4f0abcfc5730e0a16542c694aaaf3b0dfc1c9927eaf3706449b751ab8b92050c2c091aaaf330b0c5a583e6a58b4b141f353dfa30a006400f80eaa61b11d498644afaade1abc419880924ea4f7c2575797859204329fdc4d327754d469a893faaf2b03241dd81baaf2700fc0bf579182161792bc7c3a500f9546609b951890f7053443d556b8b7a1334ab5578d8b965b729bfd37f030d5e2e2e58191285a06a2bc4c647299a58da39fc3b10d5e1c9c39f57878b965982bc2c5cb1ade12a222ec56508ba061abc1c1dd03b20cb2bc0c19d0e5a0f341bc57458c9a1a041579744ae0f0e9c0a69706aeff1c1439e577d8e0a5ddabbdc6eb0b6d5de604a917aa807055ca01547b872e51ea9a6d34d0bc55dde37996caaeeb46bc343922904ad5dce1c08bb0aee30e04531576f8cfe029c06191cf04914c3e0a8930eaedb144c170576ba2b2065c531576997c65d9e5e4805114dd5d9623f9262aec705540e2576197c6046c53748cf81a22532453c8cf01a2229abafd6350ea55d76af28932aeb72a1c51bc6f314fd03d66c480f519f921d643a975b148e0e5c51b575b872a0e7451c51b9a372030a05ec44d0179242e2ec890aaeb3055c8b157578156064407457559d7a3ba41338d88aea726dc37989b0aea359045f1574f8de62cea57bcb0114760eac57b574d82b205541e856798e0a4b928b5c1c12cf142d6037916a9d4b4c4cb76955b0e952186752886121695d2e1798f92ae930ba4866509d9f3a0bb484e5747825244f41de82e0adfb0f14388923b22e21d32908c02d2b4a484489d56b5832e0da48cd4e879d0e5ad29eac6250502560a39bc6af019a4f5439b562987760422b13c75b024558163ad875eabbf1c9c1d682d32c524d1a831cf0f07e20fb4831556b8d5e11d4ab5873aabab45b41f244b78a8612daa7cc063041548fe1c0923ea7c316149cc53dd896620ca9d9c57327661d3a9d1c7df2c4e1e5493a853927b94e2e1e49384a4f70f4c9c2522182c2451a040c157010245ea901c57524f60f8a8eecb7b26d203aa859c79d27151a8e35186149f5f04dc9f0459b899a552c2cd88329f3310fc396871106f247740cf4843ac0a3c723ddc7bb10853e5614c829f053a3b5c794958d1c5d3ac628885130b5616b4aea4ea19e3a5bf473646318c62109a2f8c5850be108362a9831d04193a7e17582ef1d9d3a1e18e92209d03029c33f824a9c531a9c252420da40608340308564856f4e8c1ec42a985523c2ca7c8e3a855338a415482b71da938a671582a51c5139f6aef899497772eec2698bce9b9339f46e48e9f05e60b947504e7d9cfa3a047d782ef1f293a0617382f51f3139f673e8e8105d23a1a74fcdc91d3e0bb47584dc985ee0bc417590b281f303e46c44d9f9e1e38fc07b8d9c9af737246bd828304da367a3dac7b50f7e5d160fd800504915d0e069815103795d062c185e8a5bf15e496f573f8b0e483c012808108d15b761c7950ca9bb1d6ca6e530da9f65b7425844ff89fe4c34a6a81a70b660114251530d94124c32b96c66b2e595cf60cc81c4ac1f39b494b8f10a7c34f84a7d44f389e6583aaacc581299a191caac5327874e4fac1619326ae77050ca9b555f9e8e557c78d573987d60d12b9bc30f05b55cd673c82eb1e3553fea7f898cae67353c2269102aad3075c0ec833f047130b661696b4821755a40855701ae023b02b98c01f003a004c90e5663a3ee0a4c0f4434f9e3e3bb41a78f1091cb075c47291f4a23741f47fb821b0432084c88d8d551b523eca0a2c581028a598ab97c6e705b95cb69bb94faae57063c0a883ab037d5ca62e5847b09ce49c28bccf150b92143c2ed8191231654349b7964f071e036423f91792dda16dab93ca4f008647dc8fa82930bfa369e05682589b43369c6d056858e5a1764b4244538a761514229569980e2136468350cda1525a64866545982fe061c0a085590aba055ca2c57258bb60644a475579aaf232eab91c141034d5c86b8492770e9d5c262b985e68967202493a84b2ac7b1d64aa952f586764c628d5d38525ea0fac9244fad897e130c21c80e69f1b46ac009820a9d070a141b096cd05c2006cb1e4da9807e07ba6bac2212b050a8e02782a303f500e602b8229013900de01b8e831aea00e46d44e83806200d47414f859f063e8410d8f6c9cff39fc1778fa69c0b06440e44da79b4e3e141388e049f0b369c6f1827d1f09369e13f828104ea376a6d0cf8d1b4e36841418f849b4f09e46d34f8d9f1a36b413b8facae033bf41108f24adff1964a3156f587e20d22186c70906195bb63478252adcf16f426d85e48b37173c2de859aadc7143c28986fca863136ca189480adab1c1c17d44b58e221d4a259c4b50966150c9ef56d3a6261c4412c868f0e95583e070960f0b421694260856103895ac619d930aa47b1abc1d282c324794b860de81bb0a8a151c2cb8599096e) (ReplayFast.packedGroup 6 0x13a45749657019611d4af4842b2e762b8c5aa83a715be242c57944e98efa2bbc06b896b100a28d443b8ae72dce20cc57684e915ca160428788d515e64bbc56f815926761c342c0814315e9235606b896b100a28d43be8aef10ee2b9cb73883301de2bb42c084e915ca10c4287890b061923463be8aef01ae25ac4028a3510ee2b9cb738833101203bc26d85bd15da13a457285810a1e063c942941928222bcc56f8ae90862242a43bcaed09d21c5c572486f81de5222402c45515d913a606b896b0efa2bbcb24967b0dde20dc3fe882f0efa2bbc2b884e915e259ec37781432d1a4c5c56f44e995e2035c4b5877d15de13742b892cb2d1a2a3419e8ade88ab0644a9341b9873a2b6a06bc1b915c6035c56f845525ea2bb222ac1b915c6035c56f833b0efa2bbc4688ae50ae213a457384d708124ea4a45813115e220dc0bf942f0ffa019c22a8a8c89d3145c0dc8ae301ae2b7c19d88d115ca1df45778af1100a05fc09881411ede13a4a4148058a2e234446b88d32769035e578830311a22b944028a3503722b8c3be8aef11ae234c06b8aed2e765e24b3d864715c25c8cb97886f07560b4c1f883eb216d035e9f9887701ae2b9a468c8d1026206e457185870122235456f877d15de234ca668aed15e232a6379870729d5235619d945091a302444028a3503722b8c469817f06762bc456f94cd034e2bb41c5887715c120160aa81b915c620149558af2900b06e4571951f15c2055456d83b10efa2bbc46b88d3230a4d2cb4b80c715ca2ba4abb8af083731df457788d711a606e44688af3100a28d40aa978b27165a5c56d8ae715be2ba4384978e900b0f7440248d183720f749ae8a35100b046c578477d8ec22b9c57885850bba105c2e2937b00a22bccb838a350e0a2a140aa966515d91d8627e93e08b2f2bbc2cb8af30e0a5cec9738aec8b2f5cecbe941bd946a2bbc0de859715e6122c08d459793ae527408441bd837a275a24cc14d22890c36be88ade80d301a44eb830d15de06f699681bd15d90c36571875928fe154492f406993ae01a451a41bd946a275c0de8ae300d30534034896a837b25ac51a96b315de06f426484db09ba13545738ae515d2171c20992a0837b5acc0de8aee85fb1e2496f41bd93ae15ec2f3883725764fa4a68953915d906e61ee866315de0e4446988d7037228d4a1681a683732b8446b88d3073206e456f81592ab20e0493f8aec83732b840c7839907ba235c46980cf15da5e241c881b0831b0544a3c830c826749b457040df95e64fac56d4007800e2b8c9798af080d3592c56d4007800e2bc40288ae700d2035e78a8ae080d3001c5778af10af605340c793912a322bccb1e8aec800f0534a85857529e21f5495b816f15e204c409b813302122bb457980d715c601a45468073000e037c57240d78aea4adc09b8aed0b9204c40a68d192caa0f8c570837f26e501a6a9b8ae125ba2b7c19c83c51e3d001e2e48575029a53c40b792b7005604c468c88d511a201b4039806915ca544457385bd2cea20cc41a80ef100a06e40de8ca90b2e06345708761000e0bf43be877515c602ec1f38499057e133406b51ad8fd22b8c16191ad146a0e8c1f351ad95c6234c8d6837f07d15f4e5768af10df21bcc3ab8f68afa3520456d5707a6f62b924b3c44700ce259a9e6c42d2e0d40ee1e789409cb7032c269842d029a4f3496f4e459c8a0a74153903a9c8b396c14d8e44aa7f54fca874e539fd6394c156902cadff47ccb7f418983120df2be7c0af29b15f362d18692af971f3c8ac52eb9e224bac78e57c98c0e1c4c1708330a86316f4a1857c78e160b72be2c6b50d255f0e7f582211fa55d0e1da97428ff710243fd57c1807a0522bdfc04508455ef60a792dea25b0ee4384814f0e4e0b4c89657bb829e4cd2296c5c70a595ee60bd81750ac94936303867882db49340b64faf80de3eba896c18f22594c0657983cf146944b68969300af6f554c02657b586b60b72055c1c101563eb407657b389821afa8d1c64b2345563e322866910921eb415787eaa34719a4ac791a2af63160494d5591843a192c22686232b221faabd7c25b03d15eb612d917e83fb012c325821d03f955062e39540af571a548b357a984b6519601f81e89b0f345437c46b38d66363c6c3826d1b2d3bc60bb83489b235ae48d081a899f70104a3248e7891e040c4ce482b8b92239a359c6b31de609ac79b46b3850609bc777462784b6459c31397570c7220ac89f8047007e1acc1308e671de233ec0808d911dee1464b3f89b09b2318e46b946b38c4e5d5c8b3863904b61acc6cd8d73acd21aa2359c6272eae20ac01f8cdd008e364412d91670c7244fc6b985192f5226c408386b31b255ea637797a78c7244fcb3f5757aeae361c12e8d82aeaf09cc1308eba972f097c6c3482b84b649bc8b346b38da23672313d16704b63ba46c482671d7a189c359804724dd1ace12d82671d7a18e489f8e690d5259a47868f030a3217244d880b917f51a0e30586a88c4f36241338ebd04b618e489f81a90d52182c3418f0b0dee36241338ebd04b649bc7868d8904ce3af412d8639227e59fc0cb8e690012011c01f8f0319fa14644d880b901ea040c3138b971c563c143f682432eae1b3c41584ad0d663c1ab70c43d013158de76386d11da1459eb1b916686cb0d9437582e0ac6f)))) (q (q (ReplayFast.packedGroup 6 0x100468a80110046007c00c88f1117e22342dd84d50592179441f87e90abe21541cc88aa9113100400884030032160c4b385031469157e9c28393264914f6028891687070554b674099920e24742af890f0a7a0e0c4eb80110032105c04c84011126248c46b88071a0a102448d4383870624cc2e286110696183439997250bba0044011801f0032246c028961c87071714308834b0c1a1cccb9284fd12d64f8445383831136034444b438387064c8445b453da92e14242ea834b0b9e144444484750b8a3e2c8d28541031606444658935123e14f445948898696175428885c5124a3e2c48c811b032222ba3a8c9251131157e487892d0ea2247444489330ae20b3c41988092c0e031c41b92bb105e173c46591852846154c0b0936d0ae2227c47b855f0a1a248a465c11b116d22264968751123a15c416788331012234cb03482382c2072a3a8c91b125a2b6c48e84d10ae2241c4b588890bce20fc3f4947b11c2222cb90875111d60e6441188a891132474268888911960e5c16192c495c309846ce4adfa07241e4131910c95b7249448d4a8d8a0238a251ac09708d10d561aa95212bf9275e2be936c92d7172c20084052cbd259e20084030b06140c8b948db8ad219b246bc89f00de243a46ac18f17511fe63fc8e9d05da39fa469c893019a23a2468c101192523360aa93de91074334ba5909c904b068c8f2453d8b7e14f22a0c727127114f61cd85410a7a209243bd4c31ebd21be1cb88a88943100420285cb0941208e93088da900b176c0ce948e8ff33a7475682eb1f4d1fde11a8da88efb57ac6bd4759899257d448445c18b5a169c2b245978ae24ce2085c10b0bc1164e35296a88aef08c4a94455b8cfe55ea2a4c1312a1105b62b5816d29f514d607b8cdc882b17142f7413382661d6caf1841489d337646d2825d1b8d138e1c795fe896310b42048475088e4d042584499885a14d42234133877e04cc58543c3829e54d495e9550826704cc5a091ab07860f1c1c98b432e9e12649e28b46893315cc440882f2d1a2bfa220c727278649dcaa84133878e278c5a383c3072604cc57f442f885a143420488230a921fe44078966882b278c1e38b47077e10541c98133161510561e18afe86ef07443268846865f4ae4b6c8426861b53048fa430b8472529c12041bdaade10b4a5441b9876e01f2099d2c1268d037e441880f0de1035e0a6964a819f014446640698812420a003c0d713ae033c5798af10e0a001c570960d146a037c571806925aa2b7a003c0cf15e601a456f926d146a527406b89d700d22b7c9368a35019e001c57940df95e2033c57980d713ae037c9798a3481bf01a456f813315e20c2c067cadb0e6a033c577806915be06e406f8ae3078a0cbc3ac8ae1075e3d1a0dcc06915be28d4980922081bf2bc406b89d707ba0534b2580de819f177406b8af1019e28d40de81b915c1033e0348adf0266033c5718af100d22b7c930830bacba2bca0dcc0cf15c6035c4eb948501bf046c4b540cf8bba01a456f80d725aa033c57081bd15e1033e0348adf019e2bcc96a8a3501be0ebc56d40df80d22b7c1e28414819f01a456f92d5146a035c4eb814d27222bc2034caf101ae275c0348aef0aea037c51a81bd15c2063ca0c83ab28b64ab43cc80ef29e2033c3778131105e20cc2178aed237a4d0c2f3844f15c901a606f8a3501ae275c0a780692e0e2bc408d870726b22a340dc804d2d9106e657880df146a01a408d80d713ae15f42e0963d037101a6578870701be28d406b89d7029e24ac9ec8ae115da01a42be85c10373126457940df81ae037c577830303720d1457189d715e215ec383814f2e0e11046398c6f0aee13cc43392f915d106e606b89d701be2bbc0a78af10e0e4f64b598aec81bf037c0dc8af3076e2b6a0dcc1b915c6037c1c98e0506061d5c2ad952b15c2582caaf40df8b26035c4eb814f03722b8c0c8857509c62bcc06f85e710661f3c93a830d06161ce457082d10e4a0efc1c5837689c70f1c20ac7571e8d037e06b89d7029e06e457181910aea235c46980df12d6292c26d84d515ca2b9c57485cb09c610543558ae109d21cf20dcc1b907ba035c2ee83030eba174a0dcc0d713ae06442ed859303722bc497387972c9a2bb48ae837f0a1e172457097810e5a466a2c9c70715e1157e0a7870726864ad421744458eaa157a220c0d713ae2bc42bd870712d6053cb8392df00de1e243b6922f24ea165c22287f7085a2ba42788440888b164c64092730889165e2e88c83088b1d545794441a34a10f421584450882341c7a493b900824fd48c3457795e215dca2696db15d9037e56d80d713ae1c241db80df15c24d1c274c8810fa60c360a7915681bf2b6c78a83bf13d22b9c070807d15d1035e06b8adf0efa2bbc2748569229220dc417944d15e1035e3be8aef061a2b8c06f8a3515e2035c2cb83c926025c8457040d789d21df457780d712d64524419927509b6137426a8ae715ca2ba427193e315b61aac57983a52efd165e06f938514690c3606f92d51469037e274877d15de035c4b59149106603bc186877d100a2b8406f859715e1037e274877d15de035c4b59149107e20cc06f91ad15b52016274877d15de035c4b5914910de20ca274c0d712d61df45778aed0a1e16044028a3510ee2b9c26d96e7106603bc40488d115c2) (ReplayFast.packedGroup 6 0x26241cc2c3057a2b8a402d1f10c0a486a3f8d78323bd1e1634696de8eff15d495f47598aea4ada24bc5bf092d1d462ba9336826b16cc09a4689874e1a22397c77f0f0203bc41c94148d3b1cbca1544298b96172421444118c3a125420887f10d391c9631593ff03c51c860948523008a0522054c29d0152572a096c363025a46d238ac27504f6360a336c2eb05de3f1a20ec5c7083918267d1827b1b49157e2af8d211fa608947f5455f8abe086410d8d408abf34ac10e90668a7b157c29e8f848abf5f0c7b6453d8426085c833450daac63a22217c1db0016007c0568470811b161c046818086b30bac788435182c24e92165c2cb23c207e20ddc2852a4106760ce8ee3053e3b4a0cec2a505323bd2067d2d90ac64a92050c0d3074606ea04cc0cf0cda3c54050866d013224cc0ce83512a6e4db4098857f1212246c44f85bd1cba4e221a8c933033a028448e95e51246246c44f84cd268906760ce80990a7a24ca050c19d125a19b4b9d8933033a10bc486804d1ba20d64af2833b06a21d640508837105e1c743838705091623e2217c66d013206cc499891d003e006407488930c221804b9d86f52bca157a1a8cf150cd90676336838b27e105f62699012819f241c04c80d11265026604c8903019e24b445b926d116e05f41a88553033a004401185c526da46221a8c8b725b224cc45b85db2d9e15f42c1856702fa24748ad83930b9e227c49188f711d227d448789390a1a053c357842d0f0a2204bbf417d916e176c0aa817d06a210bc2c2926d2d9d10be067892c86a322dc9ae817d916e033c04c88ff082e171430481550bb61614b1d86110e2a17ac0c881550bb61614b1d801f0032071c0e2831b01d60444a0f40cf916e176c04c842f06a2547c0be88fb0b0e0644067417d81320d44a8f843d02aa176c499891d08021c840c892d51a2a4aac48680cf11fa16ec0be4721919a0d4604c8903077e49b400886110046180439091db05be5594b0c83f307120d42390d2910aa64db2336c099120510be04c88b7120619b42ee842f0eba100468a926d0ba519b621789330ae6177448e860d0c221824300866d100a1c943908705120e248c2dd95db074a52ac43784d5124a224a390c42f127119b6217893912662474382866d120e5e3c474466d8b96246a2f8c6af074a1cf2217c42f123a1004201891b099a4b642a9856327de4a9435586cb0d8e48e4233890e8b375eac7844541899a16f429c85430bc25084913451185860e741f3442f8e5a17642028511032e51b21e3c75b0a1217c21e2c06d2f2d026604c893287071c142b987272d5505f600c8609041e0044300833f02fa19e48fa88411186232445d946f095d0d3619d914a819f033c171c3c72705033e9448382813302641a58541085e0b8c1a689d72c0a004401180cf0292069a067c6110c021bd4008860d003e0e3c12b86a92eba47447be80ce86a347443fc434d925a0b8e2a08573085e0f14336834b0046184417180990c1a007c3ab8f1b06a20e4c1a6955f1e760e3c12b435199020d2c011861105c63c6c0c781b3123a183400f860900324a0c12c80f1041e3be471f8ee706a20ab42cd888b124a237a1e2c541085e0264390834b0c1a1844011801f0cda0f1412c82e12abd1c863ab866d913e24e41d981088abf032c71e442f8a82026448e80230abe1c84217833b121a22543ab888c885f1d442008d152eba224c2b984011a2a2494689842f11e223bc47685bb0cd910be2e7870702a2246c491842f121d223619d96fc8e4300642a081b3003e03cc074891d0196100468a91db2eba38f22afc09921f6100468a8541031e24741d987210abe57843a8d0fb12591c8604c90fb080234542a089251a2624341ac833b0e4224ac47947218eb22cf493b80a08abf2244ae489b08a8322dc04c891d0abe1d4496a81910bb60d2c2888541111a3e2c2e495650e41223696a92ab078e1d5c2a983f926da55922a0d4f725aa06442ed834b0a223e2c2a085b90b92172c38f89390e0a23dc496891b075a5662444d06b05323fb2437c92d123655ac49c481f84665b1a3a8c0990322176c1a585110b8a1d8c7c547218c22180437a834b00460b8c008838f23a258643fc455f8696008c308809925aa0b8c2ed84010022180468a938502aa23341e3890d2d9e01341f5817b23ea1bec6e440a1aa96522c48a4099923a241c04c89330abe1c8405087511126247448389330abe1c8426a972124c224e23a8c9071266034445b40a1880224946898a1d2cba1d44930811b112e22bc2b982cf10de20fc3f4883301de02841f388a5057e22a23a8c9250ae61d4460288c9059e20cc41f80ef0fd2028445c8161228e0e4c40f88ea8ea31d4445184cd2e411c8604c87210abe24cc04c89070a22100c2c3937b1222344c48588c5112224bc164934e8abf0264483855f0e424dec4888d1311e6231444882c9119a4c3c4584721925a4634444455f92660264483891d0abe23dc390888d09aa224a446c3950e0e15cc2f38833106e1f3c41792bb2d1a227c0a794cb2a1121562bf953c8e431c1c2b984010022008c201801f0032249428388550fc61f9c41792990e424524167865f286e244a42ac39522b9157e4998099120e24742008d151222344c2af88550fce4a648a4970909aa26c242ac39507ce224c16488c68abf)) (q (ReplayFast.packedGroup 6 0xe9435785f1096e1cea185c087061540de52b840914b12b662b2865929f11f1e3e787d90f8d25d635e917492d325a416182c715b125a64ba82bb12d1404e76a8f07043a33f2714d16f2b2638a20a9c01502a6518a073c40501cd1f1e183829906a514ee169914f21721f1c29d85392f953fde1cf90b29fdb066c07280249f974beca3b4b49858615ec1ce814f0e0e0f9c5a491910fc64aec17795089f4713f493848018f5a1faa3c9c79310011a4e2de85732d411206240869282af055c0c34f978f02043a387c03f051906e638481b8898f131c3874f93872e5e7a7c5c1011df91a8e3938c1e88830ec4220469f8d3e1a8a045c08b0471138654687b109c10cae1d0857507c6499c2c7916c86530ca419596fe86a349b41a84f85863e0c74b7f4f7d816616da7b6c05115153d2e2c28c329d2b14f42af803f23ed394e26b956c8efb1df400348c78922231a156ce53053a390c7e591ef20210a7614e8e47055a3f4a720ce9520da0bbc829429d85320a747204f438aea4d3277ac0e109ea0462779d09b1f8e087c6b34eaf9d5e42aa771c2f720b9368e6d18f8104f63e5a769c5ff24993b2e19f942e9cf33da417b8e789d5f3ea417690f89d5b569cadf81129d4b012c325925699d310146744ea18b42169405a4e9d9d3a3fdc14d8fce9d3b0a64150903c9a8b51a46a24e978806101425f80989d1f12fc675d3cf28fa1302469c5bf11a533a62018ceb01312bae575947699c3338410d821919d1338667082251b7539fe6718db3043a3782675c4f5098132966528cea9cbb414c7c98275214d33ae6758f82866b4e9419a812928851c5672e87151d9609cc6cb4e5d9d7a4c1c6c44e29816207126fbc2611d2937d6747903105de40826bfcd7f04c209bc74b4d7f9aee098c6bf41f184a609442fe81f09a4349bc47048e79a425b348e848e191ce23826e8d53f2535330e12e82731ba9099e1338f90994b45447ba82631f452426053890927a93106ae88c41194a09d46614dc99f063a54175905284cf407c1338de69b5342541408de69af736c47c882611efd328e13d8ca28c1318247c14d7584f63e8a695d0f91d5e0bdc7d44d218bfa17fc9c382569a3741bc81982611c0133ae81b901099bf33ac13a827b19bd33ae68d827319d5347eab0827504e6387a68ccf5b1e9611247a943c187823c7c1e08f8707e23d1a689c7290dc61d4a678c6592b812aae1738aab19e23a84006921695570b9cba394e50bfe5b1c5514a9daaa6578c0a442e985ce0ba4551885b15550ba654e82e79e3a3c4497582e705d239b42198f2a99e33a84a948aaa86e70dcc90a837895573c7476082f11cd92a8e78e944f1e552a7e98a9532953b2a4475091b5001a54a2548c0432d7217fc8fa4351a63a05840e583512f9247c2547ca9f151e2a441d68a9c953f2a7c1d883a915452a7e54f83b715553256042817e9923419c10f8fa0990703349d545c78d4e2a3428084e10526472cb4485c69903037463cc19126bd31ce09b8ca898df163c68f4c3382aa0602617c8332dcd2ea6099938296930b0c1ce933095ef583c76082ed1e552bce12a947d04a606842db48a7902a5a9a290c6f325ca4c14290487590ea229c57983a9076a2952579cb4914912bc68368f8305da414a3cac18f07321e541f147038dce225a0b7c70302dd2bbe2bc87fd25764f22576c0fd1a0e38d407d8f0481fb03f407f810719e103f667e80fd1c552ba67828d070202364a111c61f044644ea124c681055e09221b7c0a7042a099c1b74ae7af56365c77982671d952b9631c828b227d1ee613180fb053a02a43dc82cc8e3f544c38f85690ade2892263c7290e564a3ca7940e78806026444580e70d7a131a56dcb6b09aa260a525c5730ad2306a51ac00d013528760ac96b092ff4c0c0c049678b02288a49ac05d2a4924be02181ee923f0b2454d491d873a2c2a48cc5152ed9245e144884492070a94481491588c24ee2418c8310ccd244e4898221043e30ca489cc2b044a3242151c21b05452446142835d2ab5242690c95ca8bef17dcabd49038c9a07e23eec68111fe19143df87dd0d6123fe14f959e91fb144c287962a91f716bc2cf81ac91f308cc0f748f3845a30ba151c64b054523c630f82170c9619a2477c43d013d11e6152847891db143c28a88eb82ee5f0237dc5130a1e18bc37d44df8b5e167c0d74375881a0dd426f45c78b8e129a473cc792be2098481748e198f241a246fc27304f6325246dc6352dc5235e28794c881cf006400f80e691a715ac97f48cd8b962a92465c44b11cd12ee2eb8555097616da464c0ad01cd231e6fb88c71bf5220e441909d2199231e2468df491075d24441470da2d20f421b7c681055e56bc8ea824886db0dbc1b6464f8e1a193a462c3212d5d230e7828f031e0e3af46c4848f089200ea274c4e911863e0c1308f74918709cc1339010917f5d5cbaa48bb92fe032494548b985864fac06496ea916704cc9c248b1818e072a457c44d081d22ae30c86450d2e20c433448a9874e4e8a106c5630419229e43a8af68e4b15e4525403b80761c920bec57902f9229639597c48feb00ec3fa48a38e223a9244dc2731ae922662de88da8153098c0544897861e5ed201cc03f00712256371938c8aef00fc2bb489185123d0a059c0b32e052236af78098911757cc04c486fa6ae) (q (ReplayFast.packedGroup 6 0x1c140c8937b0b8a0dfc8d2939f27d20e4c9f8838d065e50449889461231d50465058a21150a2852197c38d25021a9c05784a50352011419753f1a34a0e44003926d068a50528c9c2c725993db63aa85dd23264fc49f084fd1eda3012456c15911594fc68c987550eb62a2c08d93f11371464e9bd85dd06fe464c9f084c909fa142496fc4f10e0a4b7c5398a772cba2a14531971f14fd4b7e02883a7135627ec5fc51938eaa4f8c1bf919325be001a9f1c5090239464e9bd85dd06fe464ca0882c71e0e33f4a0c84fd27be4f8c4e55419a34a1be47868f05146e113c43d8a0aa82350444a354158df23bf479582c72ea54b7e1c69215a37a485454593211769485698892f314c5464e1bf865f2326504416383e90fc620bc95d96470a8e1c1496f95b3242a2fd28c9c947145a272c1639192a823255c4dc814d2de14ffe1c897510df249b41a28bbf00de350a9fdca7100a22f2a975d2eb137d4fc65a38a8b27df035c51653e98b8a451c2a985eaa73f17149cf85eaa7c701bc539416f8af605340b753d5829a0e9c1f287e325764f529efc051132628529ead7a52ca1265e4cb8bbd09b22f1a9a9d7ab1a154c36aec8b16a20b29a453886af1475352e4ea8ab89a93352c6a44bcf8bf62f3a18ec31d26192f3e30286a8915f00bc4574471899e136c5e742b783b611c415b935307a543f609582da9a9344146a4844d21f94f2601f91f4a777098470153b582b65cf29d5c01329494ce600682da9bb74ce46968ddb020641ca896c5752259025e01e8096a7470a047034f8d8cae3e3212ac25b04a900ee225803aa723192c00281faa3831eb49c7405580aa458a0f5c03f2a5107a60f581e90bfa538a87fc5a5288124268e089089a97352c87f844f1a8d352e224844b1a954e1e18783d2a707192c30f8667290e560a9afc8bb14854d666018bf3183612c460751b9892a46e29abc013001602729a9c24d13dd4ce698b9338a69b096c129534586da1e129a1c5db2ec91ac64f791848d1b564c34696892f65193646b86f8818b057419940c18c9a1ac2001c0c1000603122abc5570b5a1d2a04bd369012d4d0606584b0a673339c99bc1051a0d4cc60c98148a65f578c091809ea64b1d949605317820e3cca8f1c7b72e8911e623c82a523c54b061529596884b10f4212520da41a2ddcac151e5889e4792906c033241917d62fa957a8187029c96080c2a3df03dc8f747b58cfe0a64a5687b4a62b089cac64223853207ea016c02d2b6a088a987c2210532187c32588f11092212c3d687a303f6000489d530d863e1592246c7ab105a567201dc48d00754c1e14c864b0cd220b43da5305806a04142479471018946e601a91b908194c0612d926ea5ff16846b752f982ee069a05ec619092a02f2958c43d0a1508563258214a4cb15bc95851d98f5a4762919c5fd2d8d442eb99910aa06f1a3c6d349fba72649924c9c14d00a25bc46024071928627ec03889d092a32544ade80c901a6264a4a8c95114d2033451d4acba4662b2a4d3c051134d297681b8a5ca5d727f40288a02a4531a1cb44922904b14b9691885b6a30f461c51652bfa57e3012965c9a90812267a8fdd68923f54b068e788fe942328444e3805114494afe5cd83b314ed4af6531934714a11cce3478732a5733bdc78682611b354ade9388bd29ceb5eac73a52b5951a13dc3538fa310ae472c148847d1b4d4aae1398ec29aeb09cc6ba52a1a8ca07a4021817e8a6347ac29881e8986330c456c46838bfe1a0a94ac1e106014a462c0917f2a7e5ec26d6cdad05da37b2947d5051e394a2e1c4943aa5134a244ae807313214a26037806d15590c2e00481e506154a0e3ad92eca4fb0efc1f9527787621cea938c6af099e0334b1152698de6309a830c4c90dad3e76066915a87bf41841398f9c821b0f7c086525781320384674524d8d4e50e2157c6810096193415786b183f64a54358523984c2363a552c00b154916562ca93faa45f1f1c433497383ea0c1a4b0d53112e60b0c15f8960a44f4d4cb464aa588fe2a9290bc2c31485485633b8ad4a4230b0c5a345f18142034c2f8879aa31f0f8c8c7914c93ab01bc03889d4831b0ee40c64215842a4842262ce970989242630c95b684d309a448448af8c3a22ba106c5590419088e0168222816f017405b489b8c3e226a8fbc6b90d6a1af404c861480eb00a403a445d8b0e11727ccc3cb1f31479610e958ea3c30e94bcc51df871a5ad28b5c5d722d5446e108911a92fb05944be4a1d943a5a4a208c27b082135ce31a8d72815716cc0554535826e5dda07ad4b901ea03ec29a51db87ba0d1478e51bd945a4c444fc45f1901e456a1aad17f06a9043e03784d3021d037e35780df0be146b65439655145146463ae8f46a31304bc4bf44818d6e093c240515b88ea456a4bfc15524d625fa04dc4590135461eb2a8bb4a2eb058c0ff8332a2e73bec78682ed1d7945b61ad9296a2d31404938515d829a49028adc4cb2775247e161891ea2af2024391515185862cea69cd27d2dcd15ae266856b1a71452e93483e30a8e14e4997473b8d5e037c39d51458d5e1504bc7456ba8421792298d17f0a6112c62b584cb09610dde1bb87aa9f47170c7d150cd87460aecaea50b9874a0e6c51c50b3a7d62bfa855c35d06c20cc284ec2bb0b35417621684cb261940e69d48bf4896f) (ReplayFast.packedGroup 6 0x1d6c1c884f30cc6281206fc4430d46110c9f0881707221d6c06f85dd26f613c4bb480672846031c5ed8bbf17a612c45e44443902e13cc1c8875b01be177422192ea902f13cc1c8875b09fa4f8450244f382ca0e443ad80df0bba1d545f18be70e0a13ccbb38bc908865b6cb7444f38eb60e443aa8be717c6205c504976117b613cc5e98b190d5e31ba40bc4fd0eb60e443aa8be717c61c140b280df088629bc0a691a527b22f6a39dc1910e7646122e7c605131516669b78a850b6600244664595901628a2290c38d000d0e4629080df0eaa0e442c293e126f61a8c40b8915180a1be45fa8c1f081249a47a644438b8a42221c8c7550a421d6c06f806706fe28b42218bb526422a2c85484f326f65b6c2848c1317ea0e4460f939f256a031c2588c0488871d542908a2d184e1d6c06f806706fe0e3400384431516046c4dc82c702dd110e2908755184e28b485484f326f65b6c9368c1317ea307c5be89f50b9e04dc934814f0885148643185950a421cd428493e10b312a169b785b31db6003c46648638b2a037c43193e10222508a431c0df0b2a13cc8c6852100ce218c1c685092db64e7c95a80c726b1218e2ca80df1efa06442e2875b072249b41ae83451a411656431859527c2148406f806726f613f427886a311c72a1c4db8bf31806303c9a08c1a90c716542909423018e4f8406f806726f613f427886a326b1165685485950a4246b45d84595a1520e3429080df00ce0dfc00389b714522a1c16393d48a4314849f085090b291a8e9f085850b8a037cb3d8d15238e118427e939c8b2b14849f084c90b0a16542ee837f26f6205c96f469f92ae29fc5398a7714f615b405c87fa8a4316543ad86a30a42046c2849399234a159cbad947710ce49d43a78a628a431d6c351811b0b2a037c033837f071a14248d2975b2732159ca3b88710f2221a43e486f90a9e1c1400388b5116e272c53f8863026e584c6378a51252a148453b86ab0d3a28cc20384a52c664fe434f46a38d46165439a837f242920e61d390b88d4717142ea8197071a1a8c287857d234a0d5440b84f10da230ec3b5cae7000d1a8e9bd80df032e171447181a88b2b037c0c8905d0d464f849c294230726031c08893e10b0a1c149bd881709e2549c542859510ce59e45d38bef18122fec8ad876b110a1d3a2cac80924ea1d3c9e18b930b2a2e8239dc1a902b65f02351c0df21523df41c984f3231a41740c885c50eb65b6c1c892b5035204c43828735107250448a58ba70d46302459d873b17f5452e382914b2c2631bc3578bf8a297584c59650a98b8a037c844d37b1f1541760c885c501be0e3482e93e1270a1b441ae81a9000e05dc470505d8eb64dec936838d0322171406f83451f163df41ae8d21835200f400384e99a4213a27c5c1911f1600649e84f8b83224f449d58009002e014c3584c6f8af61c1429a86f318dd3df6702811127d13db601e94f49e972e9c510949b14fd3c660288c049e0727340288a169ab7384c6ad810121113afe39392768a730534b06806d2bf214e4ab84e9f93de451a74bd3fb17c920c65338831178d2d8674f8f1905ee3afa524cd011f163632344c6892b5a2d821d8c3b307611a263448a489a5f5d44b7c4cdfa79e27a2524d5b1149130ee1b48f7c95c705841e949fb84b60e42078cb7b01e125ee2bd897a90732fa4a818bee9017285402889ca8ec35d6c53f813727c91ab637c94c724b642a2197c6c31d2d037e06f875b17c6037c3aa875b17ce037c3ad8705065e4f8427e880b03223d2ca9381311792540c5ed432fa7c6037c3ad86ad065e28143b0838d0e0a26645e48b872c2652f45ed8b5f234a48842788b1907264ada3b0c75b01be1ab41978a050af64dec06f875b15c626645df8bc900de136405c876109e21b445e987fb17b60d5466f8ce28ff716fc3fd47619a5e20e458c432f83224dec2e284fd273e46945028999065e13f48d2937b27fd1ab606f875b0bba1d841c686ad25d629bc418c70500a258345bf46ad8ec213f4b9480df0eb64dec356480b901629ba1d8c3b11475202e2ee8c3a8ec3037c3ad937b140a26645df8b1910724b32356ca0513322efc5e9806f0d591cde06386fe8d5b134c683458d99fa3c0c2268f0681bf171406f875506fe309c35693e126f6132427e850909e22fcc60189b7181e163454381912846549c0638c1b22b65cb440546ad81be1d54613875b14524dec5f987370ec2142427886cb0da21b4c4db8c0f232601bc67e8d0d1a16342416486ad0d2e1864418476183224dec2e291a5273e1d8408e89b68ec32fcc8c9806f000e341c26c832f18051cde9bd8bf31452309c543859909fa14242788c03136e4f34607459994522a1c613837f234a306c1d3813722ba16648a5458d874e27ea06fc75526f63db40c8918f27c2508c3b08f4b2a4e132428484f10262031c06f8bf5180a307c82e8c1281bf1c1454280df17f22fecbbe8b2d0b1e163439b40df8e0a540c5f78c0901be2cea542c9a113622a144d552119eae3c340838d0ea31f1d548c7937b17ea48449f189b8a42328b4037921119f9463e7b693e30e0a4dec3ad837f231e13f427886d127e20e34a0c9311174248f45855419934226ac4d780df12ed5056382941126222e9cb2d8b9aa7e317142ea8391000e49b41a294150a1e0d548ef8ca4a31f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51acb3081310b72288eb3787508d4715d451b92c70b7a30120c6c18d02ca122e5118346831b06344f6973b16f22dbca1e82fb16fa519c098946a85f70e247c3418d89160634a3596610262172417d8a8b14fe5d6ca338a8685f759842e4946b0262288c17d8ad119522b2217dca23068e59842e48a4b0b72167c2ce83892d4651ac5119723236205d40bb817b2c42047408996cf049a132493185e100be20cc41b85650f9e20bc38082fb0d462d0a0c6c48b031a255c4e58a8b2e761c24543978714fe5d6c53b85bb150b136c8fe418d94465e1c0c68ad129ae2b521ffc3ff145106361a3973b14962a145469431031a3012546c9b72ea627d497e96d4950b2d0ca128b3a92db4fac61745df89b6177a4a6c96d077625320c6c18d29ae07d45a14a3dab7e30b251bc97d137252644c14a35ab1628a21e0cb7916860ed41e04a23809a1724b304a098aea05349b294c4940715d40a695cd2989265e4958b669327260c9db8afe93234fac585498b84f641ca4bfc015146925f62f1883301de25f4a4c943292fb42cc5be487da816278a240c593090221f20a9c15312fd23960ce929e833300fc472415382aa176c0cc812f038a0b7407086070dd2054a4b4d72702252456b4485b691c7218c4dc48a99a223c3c0808d9c8e1715443858a2290fb079c30a4373849a0dca125c67f2352092a2e3ca8d0826171a431c977136e5a744c7428f8d4a0a3a085c4db021520ee0678cdf2f011cc610b938288f3086423c44cb84ba4c3a061c261018511d6265847489031cc4240420d8aba0832418c0df034d14ee1c0853a82a714540a94823843a3a920c4c731031115ae2de856a9043338473f481d84223a523eec29f0fb9114e32f8452902f158cba6874c8f3b0e9c3ce481189ae26423c9c3a70f2513962e584e4900713545e147ff89b60e0a3fdc25b117e5a9438a47e584b6099c42287cd9a3e36a4ab0426784ce330c6bd43b187360ec23cec3e50f271f7c45480ef24ea16442c795f68f0346145718e048edb076ca51887c8ec70f3c9c2408d82aa04bc0468fec8ec301bc9a8471b872a0f8a351ca9b17822c8a324cb6316d6456c5b345d3a53a1644aea410b8b7a02e4085444384b625a20e3c3cf104505b6377949e821f098482640df8ba60e3c00385d301be043c2229497082a1324b1e81232bc6110c1bf81c72ea605b44db41c78d46043c22294970ba61d8c06f963d0246578c2218649021e174cb1e85dd00a2071a351c443021e174c3b19497088a58f407686a30886043c2e98763292e1114b1e8bfb01da1be40e388bb0de638f2351c6f92eb629d451e82bd019a392a344c345194917c60288a188ba7037c35192db0b8a037caf1810f08861114976876d0d121db406f95e30ba60d1437c80df0bba1d8406f84432d6e2fea2e9c76d01be043c22286f908864c4c07685d32ea21c6a2e9c4450b8a4bb4af185d30f02282c4fc89cb143617c44f147818f0205349b089b11812396c5f7478194e629fc7d789568ba7174c53b476d821e11142e280df2bc6497c2a9918523ba4e9a3b0c6f900a25d6c87c469f8f3a520224bcde7092e4252344cbf3136e238c0378a288c93272c4ab8a73150e01bc34f4475881216fc23a45f1831e17c22e9c9ab17d2300c5e48b9b216a2852223c5790f26111a2b7cd5719de12546b14497892a420a23ac42d100505b64d8883b1356251c58f89a102da26ba087c0df2aa6043c96d84518df25d4c7b4416d88ea204409b849705021f32087c0df2aa605b408781c781be578c2218c0301be28a460d85c502460e3c2b785ef17e6001c03780b90ff613c4607416d82da037caf1416d88a2307c22881c701be28b40919613026e2fd42a3806f02d9114608785d301be497c2a9838f0716001c2288f4a8ba7071c2ee8051038e1c1408780df24be0e3c2a9800708a2584c4e54451a28e0e4c09982bd20c5071e2218c05038e110c087838b142a526c5cd41c7821e1be406f81c7146e3da20e3c0df24be154c1c7838b01e6110c8c2960b0c4e001a087c0df2bc6037caa985d3021e280c06f8123177a01bc0798443132e2f1c5ec856f081204dca7d881d10421ffc3b684510a8a454a087c5d3140a037caa9810f0ba6071c4be80df0c921a245f346498b8a03cc535925f0b063e2c3248bb88d131c1408785d32c26071e22180df0bba30145bf87051062497c0c885530afa071c5fd8393278a5c5444045d38ba628a42e9810f01be048c34485c501e63e2c688806f17e5174e08785d306fe46f22e9c10f0886037c1bf95530bba264c3b081230ba51d8609194148ba717140798a8b17ea3e2c3244391abfa5bdc20381310722111a087c10f17c6043c06f95532c82541a087c5d3071a1714087844301be28a46018c0f000e5c14b2982c701722fcc3f2806f09b23e5a2e9c37f0bba110c9ef810f01be174c60984f10829043e1c6844301be0dfc3b085c5000e28a460182c701724bb41f48bf30fca1e040874761871a171422180df0bba0dfc00382c707d21f943c093df0ba6301451680b925da043c5fa45d38b8a110c06f87050ba64bb492f857d2821174e1bf838d000e0b1c1f487e3257620bc06f85d301be49b4aa987608f1f255cb2a898e8e37254473146a381be554a344ca872caa2ec2279c71b0d11110e06f875e87231e3c0b340df81be) (ReplayFast.packedGroup 6 0x22cc0aa81f52ef21e642208c1f275a30123cccba717364fcc5c9478d8ae61e344958a8b2eb63f2c95e478d94c6535c5da47398ae65d4c4dc898310c64becb464693871e5a3a324c0db071e0ae22efc0db071e0bec1744539ae32308217dc0db2f0e5ceca8f83b905f628dc0fa85df149625f45288a87151629dcbad85388bbf26c44db8983135632a49f98131134202540bf45398e122a121dcc0db071e2aac1f943b5a3f609620abc883252e218203fc07f02ad0c36186894b076e25321a3c98512b20ed44bc41eb8abe07ac29e430d87722532171c9c91382273449d870509b60b062de91fc83eb16f42dd8bfa837f04dc7a1418d9366269c4aa4123871e5c8a06dc38f01b64b5409181bf24ae5a8caa6956482470e3c06d81232d3601320b6c947145a28a44fc8a27142a1c143494123871e036cbc692d5031a0d1c0c892d5270a46ac87d88b328460b8c1c983ef0df2569c0b681f502462b344da8b752e320b0458f41f596f22b444db82d303ea0b0418690788247292c0b689f50246258c56a8abf0e4e1ce2091c6f90a72048c4c1453985a607d44b987d311024f144718c1f05822dfa0b6c6f91762263c55481238582330a06dc123037e51ac098838f2d464c240c680db02da013419c9731027e12643d78339093214e4610892d185a2dd229cc339093214e45bc8b7d293627b229ccc3b255a30ba24cc80b14c505b606d8123037e51ac098930902da06344e98aa914662b345b68ad4837f0cfc24c40db824651ac098838f2d464c240c6888b0eae504c1fb83930bbe013419f85390b9206c4b98813f035a536c0c58113023a031c06d84c90a0e1e340df8a871396294453b8a7b14e6053c96e952322b506fe59b81bf0f321e6c3e9880f0c9227cc61d478d9762298c4fc8bad17422e4c2b9967726a9177e1c79413068e1266a35838f0931048e0b6818d0f1a048c19c833f10a2177c53187af9396338452845df8f5e202c2ef8c2090a31d6cbdb47af8bba202c3d78a29184e44b45bc47af966e5afa091cad112c62aa45198ad507661ebc56685c529ba43ec3ad812315891ebea6b810915420cec4e9478d831a1d5c3c68339067e5edc3d78957150e298c4e58a8314a215cc0a78a4307524b743ea8539253259f453b47af8eae5edc19c818d0f5e30842ef8bac8f5f1ebc19f83390a72214451489b716f2300c5a18575286121462b9892b1326265a3d7c339031a2ec44c78b530ae614e4585943117351e360b6838f031a2aa45198ad11256504c550428f8bfa079c14745398eae0e3c1fb85d9009a172428794d50d4e16cc2da82972f0a0a4c9a282332ccd05b61c7821102da51ac098878d28261ebc2708539150e2a2c5658a7e8a7305b4984946b0262084429c878d071e504c3d784e1110a0634428894f146d25ee2838118929f1d44954878b07664afc3358c2712f6307a442ca29142a2884b858a2c90a32ec465289f890172ed44fc8bad258e2d4a3d7c38f11f651ac0c68c6e8f1b05b410883470a730e3ca358211093306343d7416d831a21440b68c27150e2ec44db84990a7228a224cc33b272e2de20b6c85109322a2c382895704220e3c40589cb1a4229dcb098a7f02da5acc541416d92ae01b42de84db0f1a3d0c8fe816d14e5202e382818d14c61c9c1c7833b148e3484528857314ee0eb439cc5bd2d3d177e4958b7489331ce44288211071e1264442833b1a42202c4a78bb9029a177c602494f945a59ac50a488590a21ce424c8211110a0d1a405c05110162ee46024885871e291c69096bd2cd6265a24cc211071e063424c833b1a4227e45cd814d0bbe014224cc18d176a08445a994d7175a0144523849913e11ce642889b90e0a06344c783b30e4e063c39c8885248e4e5c4c1833b26aa251a428c38f0eae504c108818d1312253c4db8b7910a22d0a4c4c21112ae290c4288a50929f06341c794130eae253c4c68988948f0e3c87d8d21197d263678782c112562bfa4c4cbbd13061f543e7924710ce5cac5e080c7117625d44d0494f84222d4c4c78b0b10a307d442845d1828652bc5ec4499842215ec4c4894f14be291c532806d0b8a5374b13875b2c0a554c997814f0e0e174461b8a5b14ae296452e8498931315ec028898d0b8a5374b1396051716262472d8b94931b26345a78baf27b65eea4f8d60513e1348635391f92f093386a5e8a8a99bf2d9c5cd94bd1809330e84d8fdd03ea50f265fca8300a22ffa652cba714c62eb4379931a98df17240d89731035a58842d485b518de0ce4ad596c698df48a49214c3b94522a1c9568c20985f27e444f8c2da6ea536c9e94bd9997e45f23d7c17712d10c363d78fd126720c325dec97713065b544db4bb9a8120534b124b7f8de63f6a428c2c11fba2144ae295a7203e42641598e4c963f07d47ed4ac5956e274c72d8ac495975c2c53b470f9e0628aa0c6c18d0b8a0e24a99449fa0fa35540808e0886e7127c14b41a18342006c1b9448b8e1e58820c6c48b03191ebe3d78f6a951b08241038607241506360c69787146f2a0c5ff8051184127965658a2e831b0634245d2d52a3e122a0c6c1970712063451b8a8713ca2a2c38294d528d6598453b81310b92540c53f4a37946e2a32571c9b92c5225da546c18d067628a4bc38a1513ca28b4382946b2cc204c42e495031441177e2de85de946f)) (q (ReplayFast.packedGroup 6 0xe9c58045998b320e8cae1459994ca0e9452a455f85a60e0437984ef245e489a29ac57306af0e5438d82d30fbe1f9c3ec929906ae178a0d8c1b12f1114be41b92bb029e4dc2295c793074e0f8a27fd7351da1138e2b98d2489c315a42dd85e3106e4aec93244d58b9614045c18aa500f2498c2cc44b38e4e0e0493344a78f361e7c4078887096d0d5e2c8858f06ad122e35e875c88c74594970444189aa15d4259925487ff52bc907920687eb462c90e43db879a20ea1e0c5c501be13fa1dfcadf04be09e482643b988b2118c2b2431d80c60c721dbd26d05c10eae5708ef8871f0bb47604335a8ca55548e4833487130a0c84a43358d66044c4029013104209dc13d8f36861b55548b342fb9b12363c1388d8281b709bc80f4089a2fe3742040cd4b12c901f60988a0280cb0bec04080db00ca0e3c1fd946b0eae5a8c03e8ef525aa462c1868099243a50b4351407d81020e3c03e806505f628da03ece5929a90196040946b02620e3cb5180db07f61d5c19a80890712019477a92d52f1a462c04c9297243a50a41db807d19be0eac5d894bd16f10eae38287992a0652f45b7407d8d5a28a2032c38f0102036c1f9839328d604c497f96a307f61d5c1dc83bf075622dc5318a87297a1c1452892e714fe171c52181b12e6204fc53b807d00ca29ea1d5c3ab021216e42de916918050efe54592a917690ee6040946b02620e3cb5180db07f61d5c514889f145a272c4fc8573167a4d2443f88810cbe19ac3e9922313e628844f69731027e4874a6d966c87130e3c04080db07e60e4ca35813107f61d5c19a80891e2a59ccb30830d0bbe16e42e489f5110a0eac29a8a7e866b022404080db1d96023cab4838f07f6243487a97a10da61b4411f960100ba02b4931408985f6022215cc159066a0cb2044c2b9071e02246908a36861b0e241e042b98102036c15c838f28d60ee4945972712f60c32044c081071e5a8c06d83f328d60efc92b808886673fbc83682130432086c7d38d430fee43aa15cc38f0102036c15c83f3066651ac48681432d4650b41ed83f507fd0cce04080db07e60e4c1fd82b909c246c41de8159088251ac48681432d465c9c098896902324b3c0bc84c909ea1b442ce859f0652490c54883330e020edc60d81f50ae63cbc3cc444182b2020406d83f3077a0e4c1fd82b909c246c428b85690b7651ac48696a3026225a4b9392cf02f204642ce859f09921b44678948b248620d4548866b0666147438084411e5e2cc2220c517076d0ffe04080db07f651acb91890d02765a8c7569621049a4c0c08e86d30abe2b221fac08101b60fcc15c83db07f651acb91890d02765a8c756962102620934981811d09921b4ca45855f106a19aca8a86f315a10f0606d927c876f301481c8c1e811350b48c5921d16f625a47bb972701121ac2186c30d12d10eae2ba94f1298a05340b4883300ce03bc39b8112868f0034011812901890c369ab848b04b21a1c2fe93c9052d0bf631191b882670c341a3408181b6138c04041239e32309a040c12302664b540408a8682db2e645c788d31745048e09180811841048e04089b7024605b45d89285076616f429b8c032e52303a0b6d787180625b45a141238102309c099838f01b60fd2040c13325aa0e3c06d8081197e15cca0983f325ae0e4c09192f505fa07d40b683ab14ee2a2c52187ff14c50eae2f1883307564a144c843ab980a2d1c9db8bb482db25dc4d589b913420eac4c74123824605b41db88332dce30140848a76876f03bc93a94930212507217ec38f01b604cc96b82fc8757135c1c142fda9620ba2040c133071e036c96a85cb2f0e5354b1f81a70b5e16a42d982fd0102504c353972912d60fcc1fd96a3052e5e1425382930d960e4c02191cb0a46132412c83292462031438083ab15062eb4513960d18490eae07685730246179c154883314864e4c59a412392ae2b8c4a34081871e04cc06d812325ea020217ed4d50b66172cb1742fb81b6138a099c0db09c604ca171c3b724e101fe03f82e882670e3c09985c92a1a0b8c61082fd05f60b8c2ef42fd85c6308417d82e305fa24c449989b716f22a1c5148bb12a360eac392853717e64f1c60742fd87822a1a171c13305c61724b6e42e385c62dd41718a8307fe053c32482e329da04cc4da8cbf184a14ac97782fd17e10ffe17182fb144d0b8e1718a5105c60ffc324838f08820e4c0848b7c8883036c1f942e382661724171844112ae5514539857f246e14bcaa18a768883053c383838f01b60fcc1c9950b0eb221c43ea94cb27010b8e32482fb05c50ffe17d89ec85c70ffc4e541338c920bec1c780db07e60e4c34982e3077e04cc22086a38f5e308c5b98bab297a2892220c78d03ea27d40b68535183e11045d342e3871e0bec32480db05c60fca349d4d50d4e25ac0d396a32f0a4da4022917c85c71c7c1ed9787146e0b8c2efca35150d0b8e0fa85df12fa5d6c1718a5118e629fa2efc94713061a8c4ab42b981b60ae217dc2fb0bbe1a4c324873918421ebe5ba8c17175a4d8c612473981b60e3c091869301020fcc1c987390f1b07d45258c27136e2ec45bc8c030e125a82040d4d50d4e25acb51917d2f0a0a5c04091ca8e7315cc34980db071e0fcc1c989f50e721e345be8b5316de1c9c2dd94ab2d422b6cb948b668f1b036c349878d2f1a) (q (ReplayFast.packedGroup 6 0x135600892d287f7004429643f7802253a216bc01105ad0fce008964487db0044b27415d80220572093c011024d067e008819e878f004490e40dd802203721dec01128590d3600892628677004497b433580224a9a197c01123890c36008917c857300448c1425380221852012c0110049008e008801d0df214a49df401f80460cfc00f40238046007400886470675008e1e3802304a646c45668abf156e2b249f98ad084a700442c08065000e007429881b12cf6549c6b99669102a2b9a00fc33502820c34129807900260cd41978065000e044c128805d003e3cfc15c8ae684a70cbc12982b980ca0e540038845117d094e0088335003a498c0a0832f00ca001c12997a1015a2b9c15c913e84a70cd40a1813b065e01940038f3f15ce094c2fe860b05c21bf4286433ba362135219ac011192a0074bc480651d964a8437c87fe865f01941c5973b065e3b2c95086f910c10cbe1c59723061b0fcc1fd806507da49bc8a092a10c260a4a15cc0110bfe17ec047942f02765ae415c834d28a21b64b5d97a1052606948cc42b9a85e023c032801f286a5e82042d74f1685008e108806500460cec95083bd07f20ae4369808485030a046d742b980ca008c19d821125425c02042c0230676084403292a1077a4b5c15c8007023a0464042880509d1008e011830d066a0cba186c335042201941868006866b0844032800700460cd4011862d00ca001c33c880f07ed1daea1e8b788cf30fbc0328f7b000d18b61088065254218b2011c38b00ca001c011867907e21f940328211000e574c18646798422019433c95d3013119e603280070cf221147b9467980ca3684003462d87f60fb41f9402380460844756402380ca0844950853d2362019410892a1003a5124129876b0c5a19e4a2f967b00451dae032876a877b0fb40328007077a1f921f6c3ed00ca001c7b9880f9b421a1c36892248ab300442ae855900b6067c8cb802490170ec458d8a708fff39b43f8cf2b05ee3b021acce6d06b23b023eac10519251df66458cc505da32b21c6d2b91bea0e343be47d381be14e23d7c38b122d1e6e6ff82ed1bd11e6664d8c5304e632aa1d5c3ab1e1d1e360088e9e871b0bbc1c6477d9bee35e23b0c91925c91d6681882ed20411cde03288bf000d09fe13f8fb11b620a0c7e0427f84fe4e8c886427f84fe1cda39cc0b129a91cde13e8e1e8e370bbc79546f580ca07c2351ceab214e0bbc878466da0b237b413090268c27486cbd046119afe3a42307d2af2c61151eae88c488503151c140909304e6151a306c59d0b5206a2301cc8711be30fa300c2730502424c17690588bbf151c6d682ed04ea375a2a3ce1d04ea3792286caf11cba35d46ff82ed1b490e56572979324dd0e367df905283bb5eac7a941d98022462c935964e803b007448282e303b224041c6800703b6075c45f41d985c60dfc0ee8395113a15d4b2a8357116a23d40ec850d126d0e560b28601116a0e542a386130bbd180630983990a8e177e2ef85c912cd177e171837f03ba49fc490454783ba04c40a1892125d224c21cdc573074e2baa1cac393072a0e5c1cd8547270a22822a3c1d911b11436b2e893089433b4478d82ed1ed110160aa8143026a58b4b8d41dd880a24a20ecc71103b207741e78161066d101606f82e28807037ca9944018cda1432171c1db03ae5a8c171401d803a1d5c202401d8022183c0108401080a0fc4007801d0c06184c1f687f103ae07640ee838b08061b3411d881d11822a3c84f88bc880b019400381db03ae099a201c065000e076c0eb8ae68803076c0eb832f80ca0b8e7b9800681cf1c2417140e18022076ca514099aaaa0a4a034c01101be1a4c0d3814122f9008e008806509aa2f3a00fc23f2bf608e200cd34710fe1f6c1d68065000e0e14169801906a6062c1218ba880330e14aef4011926601a4200871b0022246c4498d1526da17244eb889f0afe24b42ef9143121e1c9441b8547105e1ff495d87612299004600880e112650046008806913ae24b2008c06926da15fc48780111ca6246c49296491125004603484011a2a227c0088023003e0064419809911ee4b54b0e832f01ce24e2197d275126646dc474409980d24db42bf890f0802345444f85530132004420280230806007c00c954511265a5c9d7961d258e24e2034c09900d213c420a806901321284278832e894301a443780690bba0044011801f003224cc48d80510e025872034c60d120e23a4250860d0132100420284031266248c48d80e111260b0c3009501278201a448746018c1a24b4491893301c2224c8a488350cd6128448d84db0586184406397912eba24b4300851b092a1a8a070cce901320044011801f0032038408d961c894323a4306809908024a8cb94800709420af415d888e8943026427384a12eba1802308c5bb1245180630686110c021bd484d875d0da22232351c6110c021bd4849460d925a248c499806501321834300871b0d52246c35184ed27e6243a351c065013210142018e8f0d451c6e04c8401080a139c2e584a28e03064434946b380ca1c5400346ad8892354a351c065000e004430091d115cd1a4e06f940085271acc1498006877f3e047c782ef1cf509b61df8adf203e09b484a464983ea17922efc92d09b6246a2e3ceef24723bfa14ac2950ef916662cc8a39161a) (ReplayFast.packedGroup 6 0x5342ba81b301be0dfc163965302de4cfc3f3806702624a64385970927da514c07e848b01d9110e1f2815107462d0a1f2c3e5145a1764287811513da5c5c98985210b92278c8ef86c321390f961bf83a70f260f9449f8520873f037c5d680d113ee2c240a8c37f0aea0534a59411586fe110c290865315ae19b408a957313ed0456336837f0ca62b5c221852102a20e7ca5a927f24820f8c2b8818b0b221f7c3f380ef25322d542f280c7099204545d2839f02a249042c883e30fce4a642f28b93131e1c5c26d8b9a822b549c08a8b8c8cdb05441cf923e8ca705441cf923f088614842e9c0df175916c68068f7105da3f9208ac0910229110e2d884430ba60dfc56b8151073e48fc2958bb28ba7110c1bf85b115ae0e7c0cb95730a5649fc51595271839110e0a8839f06fe49042c8837f0b620e7c1f187e7253217942d8839f06fe0f8c3ef80ef16aa031ca5a857108862b5c2e9865310ae2fdcba18b2a8ca7133460745d392ea2fca221c37f0b622b5c1cf84432dca3fdc3ef87e70b2203bc94c8b550ca6174c34f885d018e2ccc4ba8b208ba7174c2d8844306fe3fdc0c5839f24fe549c4d846538b62110c1cf96e50f2626e42d8839f08865b943ef80ef16aa031c3f3929906fe3fdc2c88793060606cc34f965710ba304c1ee8b2509da45dc1ec8b2f09b641ea2e9c5b108860dfc56b85d30d3e2d0a2e9c5b106fe2b5cab9894488870dfc2d88ad7088516c606f8b4105760dfc34f89b507ba037c49d45298732492a20cc507083112a6bd684a8890b051c28783ed0d62017c402447d8e76044a15bc2c30ba50ab6377967b2eb509be0ac923b066e0cf4496421d879a1d0c48a41d98c32192c10e86688313062448741b7a01e19b41378dd681ab18cc36b40a58ea61b0c263404f8c3a113441140399be236041778e22802303647504007803a00440c895270b9211948c58ef50bb606cc0d481d907da154c2b18161038614a4003847d003a00442e48191035207640e1918b07da06cc77a846518f2549c2a9856302c214a400380b50bb6235c2838065056e0a2408987430e923ddc1f986d4800f141c00e83ed0146172407985b10166121432981b700ca044c7bb82110d12001c148957f046a00e415680a5009e40446ec906910ca4192027c2cd0f821f0c3bd8773009d02967288e551ada2194721404f81aa000402780a51b6d1a260328b0507a506de04481b715cd194e2e4838b0a4206dc04486888a53007400885c9032206a40ec81c3023106de0db86a888fb235c05a835f11a511960c8918b003a176c28085cb26de119429483ed01b211fc05a88d706d24a02232c19126de007433c85011dea176c5bd811d007a03740a486730a2a2534252944708ca11f436b86dd0e8e1afc2fd86530772109a4a6c19126de007433c8501023a00f45bd86a7260205c445f493b82363082400d2510a35096e0c894d4800f2004003409984b60262473c25b11cd0f6e12d83da8d07096c341439584b60e52185c30b000d022612d8088927358bc003428f851e001a49bca4f000d1206240800686e70dcc00341a18342001a032c065000d24ce12d8bce925b096c7c641e984b607a215bc2b7000d24a612d9290924b4934003417184b605c2491cfa3000d248612d8cea9237096c747491784b657ea0f8c25b03e1243e12d8af2914f096c453490d84b65dd2483c25b2d49164e2c98006920b096c79f490184b6472247bc25b2d2123d612d97a691d3096c6b948e384b648aa46fc25b23d5228e12d88a291b3096c94948d384b65bb2460d729000d22f6b938006916f096ca3e48b584b6543a459cafb000d2286b6c8006913f5bec003489dada2001a449c25b2335223e12d9556908b096c422488dacc2001a445c25b279d221e12d9554910b096cb05488384b65482440c25b227d20f641e800690f3096c8d7487184b64502145c28b000d07960f2800690df096c8e842898512001a143c287000d0a161428006849f093c00341ed84b607b2128c25b04a11a8635080068d4f1a9c00346a984b61aa212bc25b04ad0a5e14b800685230a4400341e783ce001a352c6a5000d0a36146800690c7096c43c424d849a001a430ce572f2920061a0811304620a4234fc39d0d3d12662b6855e87df00741a6438581be5a3a19fc4cf24e2150c6414305846608c41138211009a0ce419f830486ab0a84ac8430584b645fc8d3851710c20fbc1aa8f35251e145c681838520e23f54457804b060a47043f643858a2e3cc445787ed0f5a3b6415087ea86ab415485690af1a6e3f7c85888af054220043f6433f867e013419c886104b60d541c285c92a1a1d5c24c4861834e096caab81f104d921464f28a3103ea2b4c9428aa69077362413c8d96904345b4b9787fe903b1ffc8da83588eb31d647ba46018f5a478a04cc1e90131177e30085de8a5300742944011802232020d8c01103610fd600883f48ba300442e844818022120240ac0112311203e008954882a700440a9476d80221db2046c01101190ade00882b6818b0044062480580224d0a358c0110d611f960089332898f0044263464f8022193a2c9c0110b251bf600894da8db300449bf467980225e2a339c01113dd191e00897888c5b00447cc461580224d2a309c01128b114c6008973e8a5b00443394529802245e2274c0112ab1)))) (q (q (ReplayFast.packedGroup 6 0x1a9c8c082890d2a181c1048317022e1b1436896392266386c82495471925045e3538289022e083472280f50651083623590851bc241fc4658d3080930a2c3668651009232ac837892d045e08343d988950df25ab41054049803a19442c986cd0d9e02ac35286a70d42019402482110412570410591f10c9e0024009801500c6058c09e91811a8a00743d98531069104f693c869d0dda17048c283d7027a0cc2024c01d0ca2164c28986cd01560a2c03280491d5e1f4411785279d0e04f60bd83488093019432886cd0d9e02ac353801d230214ac11786f90f660d24ae0820b0a4e012409e80130a6114ae4a490e6842702ac35382890516249c29586c10d9a17d410987a523021a7c4a4d0dd0f26380234fc6cd0d820a2449482370d3d24a637c80650d1202aa3d2ceaf0b620dbc4948237054a2a6a109c5f50d9a02ac1458065042608445ce8ef11fe117d636680ab051601942fa821120de3bc45ce45f58d9a1b0405586a705120a2c80f8fdd213224b430091810f42078c841452b924e02ac35382890a56415c6f0901905da423c833918120fe18ac247920d0516084442081772dea4242295c92701561a9c14580650a563f846dd82ed200a3fac8c08ff90f26084477888408a57249c05586a50d4e0a241098949020a1e4c2958299059a1f143e087a50f6e17d2295d02505da14aa3c9c105091e1e4c0f14949842602ac35382891bd6373c1768e192302382ca6f87a10c02385c3618e1a924f249c36786cd2116400c36686c10d9e02ac35382890516084c811912b208a460430091210f42537a493cf5f0da23d42333cec50892249a2f9c61f22761eac41686670be6192c2248db8924f1874982481792c22ac22e8cbfb1362136c2678c0687ff040405d40ab81562554a7786f881572554352828b00ca02aca9694570dc62c144b143f7866e14841eb40ab80ca0a2c0558962858b249c4a440ab92aa1be435294572a5a019429086a7003a41dc05585d12e365d3440b86c31a2502ae145835900ca0d141a4828b09fe084403289550df241dc0ca81930b6654b4371828b12ca1a94a2b86a70512007436686c3096a0c6418b83ff047a33ec1fb88c301563eb40ce935f0589259606f85d90eba509a162c2c51c4d258e06f875d09fd257606f875d07f52556145893a929f166440583b1072e028452243bf877e253c74982ed1d31253e1758ee2929b2e246664945ab6a44ea1dbc897263a0edc16f493f851611ea49dcb611cd639da468c8d12af124b67c8909b05da417a1b7c929125a0bb48148df11a760dbc7f2492da0a2388c806836f1acd24a686182ed2271249e050895c8beb17d4ac148d3923232ec468cc9905da3362124cef91b3a3c3c7738f67014e240c8ea824890bb2e241eb8ccc90b308ec29e85d290af24643be438f9e560e3c788481b82820d34bac86d890231b8ca9648058dd25ae2297c52f27111f4665e8c9b05da336a3ced12905ee3ad23c9cb7700051dee851972f0e750d8e1b189268ee70bdc739473b9f3e3aa417b90e48e631a948eb47178b920b6c94b800d0fa11bfe01e8fd71eed1b7615c837c8d3f34447b38ef911a23672344c143069119b60bb889c8ca736ac7bc8f891f6e3ee431dc0a70fb917962dd8a228ba728cc0508ab2872b0e540fa8a330142288c4e8452ba07e566c82344018e220cda1fdc4011f360fec86244e1a23e3ecc17690b6844b089464844b1a23e3ecc17b8eb288f739e4768444388860bdc7468d7d0e623ad2221ce1322521cc4800441d9d8e3c5c1768f5687f70bdc75140f79e0a364c07b8e3487cb2af455a8ac709622b0a1cfc9a509a226721ccce7d09b620421cac0df145e02845584329823a256a162ce2505d638b215dcc6118aa0bac63542b781be2554050899482df18648d1411598c6315c1758c6c81fb40a41769050814305bc07e839906fe49fc07e816f031e0e641bf879524820f8c2de814b0fbe1f9c077929901422cec94e89b110b2553a050c3dd01fa0d2c4fd816f2c36595408a82b7031e00741bf82bb253a02841628a151182286a162c50f0bb213a4b3d81431a2a160448588bb1356107431d847b086e10e419a830d11ad0aee4f18b2d09d21c5c4bb964916450ade15d80fd0696461c15b8c26857705bc1bf852a856f03f40b7839906fe5c4cb2e927f0dde59ec60f426f98c631a41398c3c83c30ca424188248367037c4da418b81be2d0207ec0fd02df037c0688c2082a31bbcb3d87d281fb04540a880fd0a4205bc15d82c503160cf40688a98831703f40a8811503161c4406f83dd02d5062e2908159215622fc1ca916682df0544290811501fa0f7406f816f0eba0f2cb8b87110d86166c1b0826e82df03f40a8811506fe1e7429083dd01be4c4c613857307d205ac3f3833d25322b548a485e303c2307c2dc89291da1045608a80d116f105462e9837f02a22ec44c7857316160e8c15b415187ba046c5d840fd873e03f40b781b302a20e8c0c580d1167106ce0c580d1143d062e0b7852106fe15a42dd90cd09c2278a0b7c7d301a2037c5128b3f182a0e8c40d40fd873e037c07e92c3073e03f40b780df01fa289a0b7c37f07c61f7c07786ff22ba062c0d9801d01be28dc1fd8c0d01a62d0207ec3e502a20e8c1bf852b08862d1c1ee811b02a20e8c4bb85c90a420f7408d81510726) (ReplayFast.packedGroup 6 0x164a10bc0650685080e016828b003a037c03282170406084a10bc1cf022e0cf4055817b02ea00b414580df00ca085c3ae87d111a2549210bc5d92a4a31ac1768c7c839f045c016828b003a037c03281cf068a0804109c59324f207e63ae84a0839f045c032834881fb03c408b80ab007a05dc4798117015605dc01e80f100920a240e7822103f20bb407e82130c96085c6f78dc50d02132c3dd843d27ea35aa10bc64b0442187c032889b23de1e843d587ad105a0d143348303087a240c9fa8e4e84273f8c7e482171b6903f63618fe5005a1b0c0e780fd209507e602481cf022e02ac0bb80f1005a1a94353828904261b0c1118e2301fb01243258221022e00b4144806511361e843d68345060603f414c81f8844700b414585b08427084c7e68dbf2016085e05383771135084e1108177007a187c032821303c6560c7068dd323da10f426542138c961e843d587ad105a0a8c334843d068a4fd418189031cc1073e01680490c3e0a240e7821705da40746f2909704263f6a10bc61f1fa2416c6eb900f0427085c30087a12b05083e0bb811c84130a2414580650cda0d220e7c02d05161b0c49640f181e200b4145917281e3073c016904b01be0194078875c83c308b474340f1851602ac144889d0da20464029811702ee1b0c01680490cbe1a94353801d00ca49e42c98349068a4fe420c92610a9e10dc8f6953d01e1073e024822101e600b430f82890066560c3d487770176029c77582ed1ded045e01680490c3e0a241458af10f361d6411080332b06029c3d4877724260a2c016801d01be019408b86430b2649e40b9c75d1d5d045e055828b0092197c08b8241007a08ec0168af10f36187c11095830f5620b4334843d281e05cc0bc8f2d05161df400e80df00ca30d43ae865924f2164a08bc28b009200b4578879b05121d64053861f0442560c3d087b711fe1eac41686a7003a037c03288171d5e1b44361875d24f2164c321866921c6041426b895e805b00b43618223022e204405586a72302236c024865f0d4a0a2c06f806528be54b4a2b86f90eba145c29285d91a2608240528241039e10f43fa8f20814b176437c852528be236c0529739041e05d48f941cf8bb2007402b968303c20fb2016c11701561a9c8c080490c3e073c144802d04261e84a9686df063a407c84190990d020ff4a50431d8d4e460437c85170d8a0c743fa9082863b420c224908a805b517c1948223022e02ac353918111b6012430f865f0d420a2414585d7063a082489286c50a56410c7079121045a029c082802d1aad175e8218e0f014e560c1bbd21911fd0ca611181170092187c0e7828907fa078c3d5882d06521914ace844d28be54b436f88470d0234a4ae0822d20650ca608b81e30f521fcc11180ab0d4e460446d80490cbe1a84145945f0df20c7428b82090fea22bc19484490d8a14ac1168d5c8653359411690f6863b17642eb86bf19ad082610582090a620c7419442498da21b0c7ff8dbd0f263fea111c0df00ca088c3ae85d90491088ea9686df0092088c08b80ab0d4e460430f828920de14ac3628ff121ba40cc87b83fd03c61a041bb42498df202ac0a186c30da202ac37c85250a2e0a2c024865f044608ec14486a72302045c10f881111b609242aec21f0c3e0fdc478855d21aa436469e91e52055157622684491a7d0fde7f48fd31fce1e4c6db4249849210f447887f51fcd09267bb957522c5088e144804901561a9c8c08117043e204446d865f0d4a0a2c00e80df00ca14c4494823d02ee517ca9694570df20d1428b8223233e0924361875d1a260c642b2882507da120c1fb843a84932044055828b0092197c494823d02ee1a94a2b82230df2517c29881170d4e460446d806502ee0d148cf85170512087c00e882507da02bc2418249160a04649d583f7887a23c43fa8edc849301941a283030d420a2435f8248844701941a285db0aba17641fb421f8c3e212442587ad0f46078cac1913b042636e46e580010c96088a109c1e32b063772106c6890df1045e05588db0092197c144828b0422088410b81170a7a21040bb96f51fb9045e110821100ca045c2988e87147a169c2d4831706fa2e24653411784220c24ac4404981560a2414580650426012408b8211043e236c106830919223502184d45f2b81083610685311d0d087e108821f05da429465a8cb30a4d087e1088cd1211e0c24669821f1d0e357c0bc8348822f084c02481170bea0bb431491290da244d2314c2130092045c2fa82ed1c32423c1449047020a324c89886c3226917d608b821300920a2485e8deb20ae40943148033014e44ec3d087b711fe42ec36190be822f084c02480ab0d4e0a248c081170aa3419c86b8df9205a078c05387930f42437c3db86c511fe43a2194c01d00c2015c12085310cb22b643718592822f236c109804901560a2400e8065022e0834194806300c2080c2c986e30aca14c629286f88653019414482130092083446d83290aa2158c18f95248653084c35283290bea029600e831728ae0292194c2130a620ca418b85f5a8be083a298c6a528ad0ca603282890426012410688db0156007419491471c0a20940b080af041e0fb430396808653019410980491e8214844a7420d8bb617642d385a92b9e0df45c48cca822f045ca2f820a822f1a9437b805700ba)) (q (ReplayFast.packedGroup 6 0x74263809d01be018c07e8311069204f4030967b270a214483e911f1d3a5d3a04ed297068634aa01bc02d00ca02741878343005a0274187828b0d4e0d6cb9b800d112e1b9c38b93230156007435286a106761bac58280490422230c1458289009200b41ad80ab0e6a231404e88970dce0c3c8b686a70e2e5cdc08f801d0d4a1a8419d86eb160a0034991803704220294361973902ca03c409c810503f206746cd8d952e9e17ca09cc28b05120124016835b118a027444b86e7061e1a9c38b9737001a4c8c10880a52e7208f4047975312ee1b0c0b98139053e3f0a0b9cfcd054a413a09cc29f05320922078c6530f3a110c30f913b0f4e1e1c07886f31ead03c609c8e72814b00b404e830f112e1b9c8b6893e813b00b41ad88c500920a2c11d802d00920a2c052853d013a3cb2052c3211519027603280490516216406f828b0512012405580a5005a0d6c032809d2e9a03c43a186c30da21a9c9fb8191284645b43bd80c70352060c0bf962d0b42153c03393b9097e15441fb83e5043e23c426884d71575027607880ab0e861b0c368802d2a5e0d6c02486a705120a2c06f8065014a05cc9fb82db002a0034991855107ee087c2ae88f1087a02720b9c7f1072903c6368802d2a5e0d6c353801d2cf6172438b832102e615fc0788cfb26ae027c2998c7f07d903c62bf967b05120a2c44e86c30da20124016828905161ffc0788721033a230a0b9c0ab005a1a9c1ad80650e2e0f3c191801d0d4a1a8419d85d912320c948dd953d23da116408e933b040502ae03280df0eba02aa078c0df12b62a5c4e792d1152902ae024828b005a01941ad83d3061e0c8411d83d70322176c19189190d4e1cc40318d2b0dd6069441281c5015e12f4342916b0db501260168065009203c4055835b270d02ae078801d0156164c02486cd0d821b3c016828900ca05cc0e78175068a0a2436086cd00ca00b4024801d0156164c07886cf02e6073c290806082eb0c4c16c8174839f41f488c911d1c121f5481e4173842205cc1a0831306220b6488d8175a28e253a0b9c211068604f618882d900c2446a07ec351129e434a078c6cd1e5902ae02486cd005a1a9414580650c0e19c437b852100c75ae416e8d2b06920c3c2588061a70a253a024c6cd0d8200b435286a10516007419d84c701fa1d2ca9786eb2d72225c695402d8d4a1a8400e804900c20cec01686c10d9a194419a874a805b018439a828b051200b40e7806303f102960788fa080c70184145802d039e02ac35286a7003a1b143f291811b063b1c3338ec880c3012403081750cae1b04361828b005a073c36286a10d7e12b405586a7014a3abc8c08fbd1b623eec7da8105089200d430e81e080c3019406f828b005a01240e780a501561a94350821100c2089468b830902e50186108801d0ca23274add958523e2144c03180610c9e04f42988c3082eb037c032875d05160a240ba802d1efd05d6145802d02ea02947d24175805a0a2c06f806502ea1d746d84175839e00b414587d52c6d0296024802d05120a2c0328175014a176c2ec85a70b52573c1be8b89191d05d60e78049005a02ac144828b003a144c63288ed185630fc2c981010cae194464b89131925029602480ab003a037c03280a50a4e08143ae92790b2605d41008344840b012403280ab0a4e08b4108828b0d421a9c352802d039e029410482890409082600e86c10d861b1432b87e50d7e36c48118fc71f7a041430d8209045a5702104c4ad1f7a3474014844f03c23ed4a48953b23d907862478374814b012401680ab0d4e0a2c03291810a620784743822f014a1b0c362846b1b623ef468e8fb51f76113c2478be8814b0844352952d1022073c024802d01560a2414580df00ca08143ae80a51a2508167bf8db11a3a3f1405381012af907e675d8ec91b0618ec76641cf805a0a2c06f80651f221d740e7828b015600b47c18c89190e012400e806524f2164c0ba834504020d220bac17502f619620e7c28b015600b47c886c31f06012435280df00ca20443ae9457014a1d4a024c0490d9a0812024c28b005a012476440fd86763a2a024c0490cbe00b405586a50d420a2c00e80df00ca03f40e7817502ee0cf44208ed10da21b0c104875d06761004bd1820d0e86080c93c81a3034a04ec0a084c5097619742c941cf8a420194024802d0516037c0e792610eba3b420e7c06503f203f4145865f06920844024802d0512073c1eb8735040a1b4436186531d76360c76687d51d79081e41281a50346007406f809300f6046405783ed2b42162425d8564840b0a2c0168ed0839f037c20081ce83f30a2c32f806501fa012401686a5003a037c2b0856302c20c642908117039f1d744a78fb2822f131c361865d066a1d4a07ec02d05120a2c06f80f08093197c01680ab05120a2c06f8065009203c60328f751f523e0c6d286c30eba029c7d287350fb901261a1834502ee08f2016c28b00ca012432f811701fa073c11e8343051600b400e80df00ca084c14580490cbe03f40e7823d01be019442080f1005a0a2438981f90caa10dc1b7875d24c2080e16280ed01e907e632e86c30941073e08b802d01560a2c06f8065039e05d40bd8203040a081cad4820b063e0c5c32d85c1096a07e2102c203022e02ac0e7817b02ea00b400e8063042e0c7c10285c10dda) (q (ReplayFast.packedGroup 6 0x9f47c443959b36360c1768d8a872340d49dd9072871313d4aee4327864e171a1bbd4730c990dd645b8171095109462e594d52a66065412843718086069a1b7d7ab1eb50d9e0d394d506af00f418643558c72010c0f64351861a06b21a3c687068318e435443398b6a3dcc4868da08653223c0d34327864e09dc5cb43279dd209ac6c4417182e2002cb614325a0f20e246f3431f8d9e089218ec6af08810c661dd93eb106655442c8858f10c10c4e1d083e70fbe1f9c93a92992a3a49ca00fc01f0b150c2628b8538860b006c1a342fbacc60a2a027c02f009d0b56182806484131bac10442c591ce0a12151cae705210a5e471802c85173dcc1464289862a539a0a9c615077a49240aa9147102a0c3c0d3835b02a5098e2bc8390848b098c3da421b84364c1a0bac6bb02e9073e11195e3048a1c044e582890b8a4bb4539820b14ee073c7d78a7e839f091411187012bc62a1c144915f09e2073a122c2890446171497692db0e02578c10585dd0b2a09145f98c0300de136445c8b42848b01441224289844609a696d82498e02082c2ee89ab12ae01444db424781be3c4a112cda1052d088e06f85c52a661c0441c82490446089412385dd0446014428491a5231a1d3c43f866b14e629fca7d813110610896543820b049214248d280df231a4c7c11282230e6a177414483dd174a2e44204970c8493088c1248bb104d2082c11285dd051359542ca426984462a1c124c5dd00a2091c9a7921712ad091e2ee805114c50896111873507ba17749f0937b0da613c41c28701044a091c27983d50df23d14bad8051176212cc3b5424787ba037c19e83d71085089606f83850e6a0f7411283d50686210a112c5850bba0894bad805117625dcc29442258df2037c2ea85dd1e563ce47868c7d1eba5dc47c280511dca0e0410d8aa68447082c112822327c2198c278870127c213245fd8a771356300c5fc83a72cf24e4c433424594ee26ac9938b2c84471c041058222844b082c3808385044729dc60185dd25e61652110c01d03225d8c5bd86b084170884105960507822662105c3c1044226dc11282230442082c3808957149a21ea112c807044226e2111c4fd27c20f044a382218e0208843af84fd0b864d9c361840a8443088410b80f301da170c27e822504462c6459a875b2506397c2698b22844b201c2e184fd17ce304c3ad92831cbe134c5fa42238442085cb028a6f17c62f4c38283bb0d5e118c39e422189fa201c110821727c2073c5148a871686303c0a684a72919073e1118225039e278a112c7052479088e59a8a7b01ae286a10bc0f3042e4d7a110cb4715164f849f7421f8526223c7b942179176575a109c68b13be26ea106c6a70949082e06f92ff124501c6944807084130dc439942079b3608167ab81051e1903e602980e081ef03dc07c8d69020a38aa07cc0ff01f1072e06f85c51ade072a0f0c1e11689072e27881cb0407080c25f41cb8baa13c40e580ad0b8a081444f9592840b22dc43185551235072e0e584f10407153c9cc41f983ca0a5a0f0cf191489073e9798a42839713c426085a108065a220e2caad09b22aba0dbc1b705f609dc95541b785f63bfc13e8ebc82eb10dc09ec67127f104ce79e8e710a323d1208fc907050d043e70882791bbd0356437930101a902260cf837a80eb22d4005966904aa0624b4386e70dca27ec0ba81330112037c03a837d068a0f2c3ae40fdab22370206dc27b1896310c6268355189d01d608f810f01fa06dc06d811f2f5a03f480a83fd03aa237c0ba8233044e084445a803f004e220c308901b1a663f648468121014e1134025864b0c3a04f43b3807505aa1fac1238828821f067413d810e833b37541318e1e831305d41f8811f030736747b1827b1e1d05d645a800b023e2384b3482548273311c6518cc082675eb46c3411f823e172c474411f8112220c0d44089916a00fc00580092f5a237c2d285b30b6a047c44896870dc61a0c2518b050da21404273813902ea0fe419c804d011203ac2a980f5039604ccaae417587d6346a08fc8b50016047c8b3413d91be084445a803f2f5a03f469990811fb24234025938f0c3a113403a4139832e27ea08fc36704a103f645a803f19c6220c6bb80270016237cbd68ddd07fa378c31196870c161b7c3738dd703aa04846ec8233044e37846d980fd0096192c12a8dc30cfe0914964411784625ea207ec5772f5a338cac88ddc81e30e041ab40ab834605840e29689206e2092052c3670311018666382ed191901264fd8369104900de1558268805b00b4a978037005a1a94350828b003a019403080a50a42012407896b9252e1bac19e80ab098e1b0c25a40ab81be05aa024c521014a018401b8049005a1a9435386a105120a2c00e8065015603f4b5c86eb252e06944028919042208ec1208327007a3db408b88552536503c2a680f3040e1b143688b05129e41f481e911d1926382207ed297100a24641898311047a3db407e953d022f47b41dc8b8918ed03f600e80df0a9e045c4a7919081e30074055c0ab098e1b0c19d975e8157037c4a7875d0961029601b802d0a420292030c52100c1018e19d8add098d018601b802d0d4a1a8400e80610d86018c19d87530b461bac6c840a5a28e02760b090fc80c7018406f80650eb90186032828b05121a9c01680370d4a) (ReplayFast.packedGroup 6 0x1ba422e8ed282ff24642ec82dd05c21c4422e897e82e745ec0bf8ed32d71022e904806b2cf61b4c87a975307f200741f9806b0d8e1484045819127ee5d8c16e81730c16369a045c0df0d8e14841fc801d07e609cc03588c50cee0834904967b0da60adc117829f058a1164b44873b01162334261818d073d08be363852107f200741f98273118a08340168173045e0b1411c429fa41201acb3d89b1005a0b44a1182b705fe04c414f81df05450bfe035820d24120a9c3ff418d831a0e62153c7f702fd05ce363852107f200741f98273118a4824035967b136219dc106802d05a2197c0b982b7045e08e40ef8719053f0dfc17f94cf2a2908be3fb83b129b105ce13988c52cf626c41c993f7252e0b6c4cc979b001a14fc86d817325950836904806b2cf6037c36386d30a420fe400e865f091e0d0c1b182dd05b619dc11b822f07e6182c006863104e608341c982a72ec604746d3849313325d4c4d88173133e26a444c89b282e70dfc4bb847702e60a7c14c900a80773d347b08f571a1e00ec767449386fe4844ba887d31a7249fc5fd42a78a420a9a247c6c70a420fe418782730e525ae4b1a4441855a0284ba8406b8d8e14841fc801d00d60d241a2830f07e609ca207ca492ea63caa035d20907f2148401686d30d8e1104035811d0fee1ffa035c02d0a421ffc3fb82c51e46292477e8d011e523c9c7768d8d08d2251c035840e88835ae422c85ff054611043fb881f042211a65248efd1e523bb46498d8c88c7280405089c688b324642ec8129034606948b889148887044c07a82a9129602844b842a787a209ca095c12b21fa0a9c8b884b488832a44151440f8922030a206c2f70c1d0ffe00d825887f3037c3ae43bb851251121d9d23104b10d0616383ba8647096414842efa33a0a42153c32321f909ce3a984b52f8d076601a86232385075686d8ea705de42820cec02907fd045e351807704f6390207ec2731b9101de1fc8d7880c30184657402f8c32192c025802f089a0764424884b109e1eb43f7876f2b4a10342078077029e124c92740399a3e0d040ce8e1f03aa09e47108e071116244403a8d711c125eb42208039054e383c43786331c36380408b822701fa33ba1a0c27b04ee0984886904d00ea44dc1a080432d9a0eca1a0c27b2f5a448c43797af0c6644bc8798117044e358c1a0900883ab347c0ce8e1f0cfa09e470380752f5a388c707862107fa1104108803910de17fc3198e831c3637c432281d50dc2380441385f904621bcc3f688af19dd00e6021803888835ebc4828039ad9a00e221bc5c90f0909d62dd85690a5e2812139c60904e609d46fd440b93f60d8457344039b460bbcb18827b1d090fe66ff82ef1bd10fde2ec889287d708cc48043b1815a0a8a1d6c109056d006600c80a1075902961ae836101490e1606f832b034d0b8e2e280df0baa22340d685af0b6a07841b880df0b8a06b4171830d0a1231fc08e4295872612d443a41e1851a48a4112407f8b32202c1cb83b103c101a6af193e10b0a171406f86d1052a0e14a99807f00d10a560eb81db05290e161c286f907d60fdc418813b11d6343a1fbc20b01be4dec1c2931f27c2578c36986f907d60fe41fb8f4c87f34dec20b8bbf039e2fd21fbc44d1eb90fae10583850e02105c2ee97512eb6073c602926900a23072104c2090b6d0e861d08dde87cb0f9409292d887cb1cb41e692d90ab2381212bc0df17c102062e2937280e717f412b407180e2073c0408073134601b4506407381022754039894687bf2b0426c8ab8831b0f7c266818c87bf26b4068895287bb0e1ca2a43c18b425f320dfc5bb037d0eee5dd84dd176d0ee63b088a6876743041778eb6803300644cd43ad803225621afc5ff15e90cae54e81930d25090e5df83811725063e1c089f8821321ac4d8408d8b5e0154186401980320234936810912ad023600c838b130626640d9808d06fe0cac4a3408d803206cc00e837f032e1484084818f12ae4e2c0aa93852846260c1c9835b06be031c3848a4d12ee0f843ef87e7101249d494c84b70e7a26bc355940303360d3404689a11ca613944d5418f80320e2c4cc410980320e2c050899880330dfc084898f0032063caef8982803304244c18957131e0b4c1d6837f268e21fc3ed83530766090ca5e8109127a1cd400c927a8767042439a806524f601944c794bd0966250a084c98f021226dcb2e8998821306cc96a898f12ae0ecc4db95c9021226c497a8946871b063c39f80d326f106be28785152ce104e609c850f27ce5eb42d5859f127104e60d7803f071a4c0408b8138871b0e3421e85130a2a167c1ee88fd005a0a1463288b305c20ee41e082fd07750f761c684de835f152c2aa846d035e19dc48043c1987231441778c448777316c66a82ef196d0ee66678c5905de32c20d7c1d70a96155423684690c66167c2d7838d035e00b414286c90cde3ac21c6c1d70b5a16ac28785150aaa167c2a5804302920e3423688f90c250e3628a850f008605240bb8c7085fb029c17e43418202013a0e9c38d00ca074c1c5884483a701940db838d0d0e0d0403241d183a2074c0ea8fc8871b01941c6821f034e0e36032838b0d061cdc31c8ae500ea221c43788f5001a0134170838c874f326464d85b684fb0e9c1ef827d04ee3e0a1d3cdd91be609c46d243a1a0e6))))) (q (q (q (ReplayFast.packedGroup 6 0x14540978565034a173c21d4077850a03cc016830b1d5a1ec40218df51c821a8c05d807681fb06442ed889d0ff2215c0d2821c813b0364930918b13f600742b1815b03860274339830b028a047436580fd0ea505160cc803d0ff100468c2811308fa02740d287f9050a00fc8c2801d0ce6088400893a68257037c1bf8999128e480ca7f8f1081fb1cb446c90372c6a00b4021829081ab10e40cf401f8256003406f837f0eba176400f938502aa1d8c96c87430e8e27ec06a802d01fa05140a8853516de5e749c24151a70a0e4c0a8927f169905465d387070de616ec83091fc828b4e141c9837f028a49fc5d24145805a0dfc0a2954f270a0e4c52595d4828b4e141c9837f0dae132460d8b4316f2522c16987c7106503f69c28393003a037c0a880fd03160b0c6108b75270a0e4c4da870702a619e430a85670e3a21a4335816d0abe305a07ec0df1842037c1bf83e10fbe1f8c3e7882f08e62dd406f870709de45645d1401f81be04ac0508a83003e04aa04dc6cb2b26046200fc0fd01422a1c0a28a7f01362944383947510ce21cc3e787e902fe007ca93814b2ed505fe050837f12ae14d4b29852114c5026e06f875d0142051404d8a7e828b0284543837f284a29440a28957229220fc3f4921707d1051654380fd028a04c47b79223099219ac87a8869146621348d88a72828b2a1c50e814514e64fcc53b417393f600b20a2c5cb26de16cc0cb94948137007404d412b81be1d742ec812b028617244b38729028a1d8c06a414582862f8c00e8a6f01362d7c495882b170d04ae5f194b701be2f843ae800d02561d8c537811b13322f6c8a488350cd6146c2038837105e20cc40480ef0df23d745f1847325ce34bc2a1833d156619945df858722a904ae06f8be117b62f8ca128b5e81fb1bbcb3d84408137056428781430b92345498c858109d2242c0a2833d0302016404d40d58322101446b40c39e221c6c736408b86c20b12035c4a5097a1b5a01dc36110f20ee2006c00d01161484016803b01fa1b4c08e81190fee0a4403587f92cd2369a035c08b005a00ec03580df0da604743fb81190762014c3ae80fd01860354006801d07da1be408b866f0ce23dda08bd27900c21fe400e83350256094a05dc67f014e075401a80bb0ee21de43db87690ab61a6c7f740fd818600ec0358349046e580a061c08b007600b429086d3236243d40bf403b80d6037c045803b0eba176437c85c92cd20354a2b86fb005a148408b808b01fa1b1c369802d0fee0a147938efd1b1a34047918f291dda124401480c2826b203c35840fd8076022c06f806b0eba176437c85c92cd20354a2b86fb005a148407e96f50466045e177832281fb00ec04586f90b0234540a180df00d61d749c686c71a261b4c29080fd1f565d340c040fd8b9204d4940403b80d60dfc07e803b022e59ec0b981b3136206344cc41178076003403580fd022e0d220b9c00d00d61b4c0b98441072a1fdc6ad8ced020e37920b9c06b01be1d7400692610686045e1198394807701ac06f80fd0da61d74006803b02e607bc08b8205088224ec93082330685045e01d800d00d6045c07e41ef82e601ac1bf81b32ea626c49298999128e0636050927f07264e144ab41738076003403580fd2cf6045e1a48233127500ee03580d501fa022c06f875d001a49e40d1802d103e0a4408b86d322e600ec082841c807703f406a881f034604c403580df01161b4c3ae802d00760424a0682b6822f176400e967b069219c41f982530d22235a084d753021100ee1a18345042208dc33b967b028218c4ba9803a81fb0354006801d01fa49e40b9811704a619c4497838e822f022c08b86c70da6176439a80d5005a003433d872b289204ac108822b0fee0a14524964323da06346db8ce51bfa0abc6e3418d83de063483490e121de1f5481741efa0ca435481587d521b1063631184950d3246fc0014173801a03f493c80d5003a06340b98252831b003404587f900ee0a146fa8e41005a1a8c36386510ce207bc3d8802703aa125443280c3111105ce045800d0ff20a14363802d01fa22941e09394822f003493c85d9011600b400e843d0a5a19dc39581730ff21a8c14287b1022d05ce045800d125e04ae016877d05221a4441241179bea01dc17e81d481fb01ac1fc40d58c5e18cc006838f01aa068c098862f00d6037c3ae86d30cea0d0c1a4940d2cf6083c2208207075903563178633001a24ea045c00d01160fac03a891700ee390413d86cd0d45022e366806b001a0a8c04580d50c5e1beca2b86f92cd225942e4890e81ab0a8c045800d0bbe0a0420183be8117003404585df0c0606940d1806b01be27ec3ae872d07ed022e0d281a300d61bec3179457186a224a035c00d00ca0fc41c586cd00d60a8c2868c4101fa21e431786fb28ae2092035c6cd07e201940068075122e045a006d209001a01941f8838b0d9a01ac162887912320a0404596b90dd6151c412408b881a1822035c00d0d9a459c032400d87f201ac045836106b61b4c36386cd28a6585400680d50545022e4fd806b87f24824290806b2cf608340458441270a0f3c94b82a71041022e04586d32412081a045c20d00d60fe429086c702561b4c016808b02e64c2c0bfc119023a51243fb8da7052105ce045820d00d60fe429086c7025624642ec817302fe) (ReplayFast.packedGroup 6 0x3c9c463839e80ab007c04d8049025206bc1b280df00c2010c572808b22ce148494b875d0bb22094108801d00aa08a40ff8025015e036a02ac04901362b940459167003e04a4290885b008653d4a9e81af06ca037c0068061100a1d742ec882503ce084400e823f00aa0094057847f2b023c9c21e8ed71e4a3bb40b78e2e8093037c3ae80fd034a068c04d8049110614842ec80cf037618f4377801f035e2b9409881df001a0dfca2b9205022a01ac08c894706021f2c3e4879110d24f944db40fd8136012431e945701362b9400f81af009218f444180cf0bb203f429080f30376001c41297cf01ee04562648007003e1b2c4728295022903f60d281a301e6001c00680f501da515c9028825097201aa067c04901be1d74067809b01fa344cb4340fd80c2026c114822703762b9410880070d961af408e80ed01b73c9c6808eed1dfa1ee471740cf80c2026c1148227110606ec10880070a42045a062c19f0db9012604d801f035e2b940308049044e3bf479380c501b60a12062c06101360124114822715ca0844003916703ce031407e8201019e045e1eb874708d1033e00380fd003a3c7c4a79279066a47dc25a40c581362b9406740498136007c0d78ae500c200340628231022e0124067d1670a4101265728285116e0d74bd6804918d2033c63d4117803e037c1a2875d013627ec142806103ce001c00f801d001a1f9436b84c911ca04541c9829508020cd42b0813c822b054c06f837f137629049018a3a818b026c021801f035e2b940308007003a003477e823f1e4e036c1fc85d90a4203f4388832d2bce0c1406287470e86052441286d72a7a11fcabf40fd90ea0f4478f40db93f6459c13d81a506d230f405240cf81b630a204dc09b0262033c030800d01fa045408b852115ed045ea2f8bec822b026c006806101fa090401e823b00ae037c3ae85d9019e00b400f801d040205442909689034604540a4802511ae028c3a09171071e48147928ec11b1a3c9c7948f21006612544844115803604fc09488a10df2045a07ec0cf0a42007c1a280df0eba176404d80cf005a0184006829101fa0c5c3a19689047a23b441240fd819e00b404d82910346037c3ae801f068a1c442ec813100c2001c00681152d1203f446b80ad0e821b5c264815b045a044c07a82b7128e15d42f38837257604be3a88956822b1c445bd80fd84b245bc5b8409b819e001c00f80df0a42045448c816d025e1834b1a875d068a0c3c25a8785086e026cac986cb0916172c37c80fd01ee1744ba982b724a6251a0b6c0cf02a300b41484115819e1484016893b022a0aec37c96690b920544148415b8552290c0a9c0a1163104be09787ff103a52ec1ff4151805a58d4177825882570474ad08118819f007c06f89fb032e05440a980cf18c631840ad812b1275056e4fd8361117d033e0a889fb032e007c06f80cf1276045415d812b8eba0d1437c88d907961724449837c819f056c12e815113f60d6c1b0840b019e04aa0adc15113f63af473482eb05ee3bec786835b0816033e36180ce82a3037c3ae89fb117e0da438a8687034a065c00f85d911264df412a412f86b21ffc096c12d20ed027648c820880c3001c2e98061013a00340f58061013a0034b8080bbaa525a1c0048cb880c3018404e8007003e02ec290815b0ba60544097415b8b92143c01682912d121ffc0d1838f18ea5dec6c840bb805a0a1405d415182a2028415f8a4282a329bc0a28151140902ee3d88efd1e4e36347768f211f2a2192030c09d13f6056c03081e9110e2382030c8bf06c2018405d415b813a27ec03a815b06c222dc38a835918ea236c024415b80ea22fa0a9c7ff06b254bc205412f86fe054c097815b014228120adca6f265627120a9c0df06fe05140a88a6f26562a0a0a8c1370142179412b414594fe02845ed412f81be118a095cef705ee399a07ecf570ee63b1a067c0df0eba1be4a2985c90e1502ee1b48361116e1fe43be8824813b007c1a44007803e001c1a280df24c21d72003c00707f101de2388bc48023033418e40078022176c00f801d001a037c0c885c9000e4984a778131028e0f944fd9297005a01dc8a381c90f1a052c051842f015e235c3a08f271e4a3c7c7948eed069e186415889d9049625bc3bf8b0680ef1d1c1c9801d002253bc2e4814707ca27ec0169261252e001c00f800d0dae132403b89251f16292409540778e8e003400e801129de17240a383e513f600b436b850f0bb6064410e8393027e498400380df013a142c4078076813b0044a77801d0b92051c1f289fb005a143c2ed8191043a1d1c00686d70e86235c3a2839324c2001c2bf8485015e01de00f80df099201dc04e8a0517c20dfc2ba85e710661f3c3ec8b1901762d745c282d3060e0d4c0f9829c81772e1ca698b5e813b0dfc1f187e7253202740c592032e12278204ec2c3202241ac1598e4680ef037c1bf89471332480c1f189810f2e26ca008c011079a27a406786c30a42222c47040118df2007c0c8801100ce503479580df0e3e5d443e9876b01e227e40df8ba68023004437c840e802327ec01686f90bb6007c00680df1dea462c930801101b202748a387450e8e1b5c28381110b1201dc48c82dd0aca181c21d4077801a00b48a387470dae141c3a2874324c2462c2328ef50bb6007407e8077004a)) (q (ReplayFast.packedGroup 6 0x379c84a907d014e0aacae540ab809607dc0fe8299212100de00c802d0dde02c403a8033000e11ec7688ef909423d8c94b8d9d06220c3c7738b9d006e3d1a00cc0b113f5000e00c8489060602ac00140b18a4200cc00383aa81575c3c0fe40a3a842394a026c1d32a82013203ac075000e367204ec033000e099c0a84075806601d40a8800700ea00cc1334075813a001c01f809b005a01d43d891f50c2e3d8c7a7867f23cd027601980071df1026e98080de80eb08c4019800720de40cc130802d052243cc01f87f721da01d48fa87b10bf6437443282992b823fc203ad0f30c3219fc10882291fe2192c10d8245087a12248e6904080d708c49e4403380ea148403a8285005a019400e800700d6143c2e4808b013a176404d82ef00661d2436a83f306920294b3d4033813a01ac045809b016202b4051801d000e131c30b8075050a0194003907702860d2410880ab1b3a3b4401989448157001c6cf409d811601ac2e4850f00ea019400380cf015603b404e81930346036a04ec00700ea0a14055806500d6143c2e4808b019e03b44a78fb32d12235c04e9473216e0bb488f40ed83224e141da83450026002c00d81610ed902ae003807500ca033c045806b0a1e5a2414283d307ae0c3c0c880ab11ae51cc4ae409b8bb25a2403a802d00ca001c8b782590daa5b4c2ab868f06860d14412874b046e5112035c6f900ea0a14003806b013606940768d2a813703f40038075050a234c04d8cc9013903f605883b281db001c2d181a501da182c374825900360b6cb9b874d250e036a076c075050a019400382dd112e0edc18a874d01d9026e0038075050a234cb44806501fa02742d3809a813b5a2404e83b50b6e1ca441e40fd800e4a5cb5c830f0dd603f2035c00700ea0a1437c88d300ca0fec75787d1034606941da800b003602b45bd822111d611040358ef3067a174a07ec94d0b6d03b64a784b081b701d41428065000e0f5c4a784b1236a5c72052c6f9112a0d243d983431a2a056422b92068137001c66d83a705ee317a03ac0db01da03f403a8687245a0a5c46d83690b96029203ac0db00ea026a07ec00701b601d43cc40db81da036c4fd40ed8f5e0e2c0f8871481b7036c14280ed0b960dd2076c0db050a0d1c06fc0070305036e00383610941006629085c900ca001c00c834502861604619967b0e160d7ca2b939a80331484032801d000e0d140a185811866191c27983d5093e0062067c5db10b9031602188f8801b003403440c3834e4cc40d6400d81be23ec2e2800d00ca17540d381ad2a66220419c400d8056003441880430655003606280c303a617fc2e180df001903160618635048d030e01580c32aa6171406f85ef0df20c7c32040c3aaa6171497680df263e107c1c2403980720c92057c9330d520cd435a874a8143001c7b1409b800e1f32045c0071e5901ae00383d110ea1382030cb8114d227fc4368b10809301246839111089a4452024c0491aa2113c889404988961ab201dd01704d6377a015c065000e0c9c0038065004606dc0e985cb035a54cc0ca811e8047008c79b8f0904ee365a011c023050620ea011ceff04f6363a00fd3e709ee472a006d1a10359001e003838b001a001c1f88065003e2b94438934d11c1007e00f800d0346001c1f880650e6e21e401586b30ff60e3c3688013004500ae00383f100ca074c3ab850d18820dda00fc00d034a001c03296b912321bac39b826f0075003600383f100ca0034361801f00ea221c98080c3042200fc0458468803f1ffca978358801b001c1f880650e2a01d4061808b11c1001e04d8049003e001c4fd8075032e030c0459167005600fc9804007803e026c0308211001a00b4142806b000e3bf47958f251e4e3c7c30d8d8d1dda0a6c33f80a710ca572c79087bf0f6e1da43e08699059a12242488a492afe3c8a003c049003e01ac061809b050a003477e8d8d1e4a3bb405380070e6a1d1c3ee8f28800f0d6c00383d680d7148404d828500c2079c00f8049000e015477e806b1dda3c7c1a7829b14720284580406b8092018404d81e700aa079400f8007003a1c341e89175061a41dc37c4055825a587a015c02b22cd007e04d80610462012400f802d02e227ec0cb802b8352172c2f68626803f026c0308231044e001c015801f22ce1b2c22180ad04aa17f443783892cb1007e04d8285005601841138049003e037c1fc8345222e58d408a402b803e0d1404d80610462089c0248007003e007400680df0eba1b5c2ec87110e8e1ae43a086bd00aa02bc34e91f70c2e079c31f8197005622dc44588d7023a03d4035402b88d639d4bd581dd0b360dbc9a98ee11a320d040158822815f007403a863d0fae0794142833702c6031202ac231003a27ec0f2811d01da03d4035907700aa5b5c186406b928e0adc08481370289015683b90ff2cfd012604d81df00c2001c00f80df06fe04c4572804905a204a4045836522ce148494b875d00aa089c118830f05f2045413987cb023a1af43c880ed01ea0adc097894680ab012404d8ae50116459c0948521252e0d9406f800d0eba015403584ab022a1d1c36b406b803e012402a87210136010ca7a857f025206bc1b280df00c22b9404591670a424a5c3ae85d9104a0694003801d045207fc190802504e6120c8cc945d0d9603d408c8f23056e) (q (ReplayFast.packedGroup 6 0xac58b411b82362e4c59181ff04ce0974130838114162fcc1cb964d24c22d8a130c26114e5099e1308a7302362e4c9c2839304ba1d8c22a81ff082e2fc45258bf317de2c8c2af8b6284c309840ff411b82362fd40ff826717e5099697893a084bb2fd408dc1ff039e046c5f941ff80562efa08dc26502362fc400e826d04de59740ff83a5160507fe0ff8987169609741f3426facba2e32136c70525ce2fc2135c3a522920b0c978411b97e2099c08d89a117ea4784591426784ca498401583cd270a0d140d5426581a229ca130c0d117e5046e0158bf304c23bd408d426197e22fcc5f5826117ea00c49368be90ae645141678af911ba20dc0ff882f09de2c72130c02b0237046c539425d85862c0a12dc1910bb64fdcb0481c681db1b3436780ec831b062c24a8144807f00fc04e416f84b605ba076c18d01be112c076425b85e60bc475c416f9f8e05bc17a8e888487090c3304077805601dc26d880284870e045d3802b04860e0401c8b9a84af00ac5f0425380562d7a128c21f023902fe0158342817b02fc05e8032849700acae34247805601a41058a1483a70b0c1d192c480cb168c2da815c8073226417a93a8805700ac03280390f9a074c01c80650432099a001c0031a91008e00180228187000c06141e180060782122c00304f908e60018390845f000cb47422b80060d42040c003010108960018366836f000c0db421f80060c7a0fcc00303f1087600192f88437000c10f42198006094210ac00306e1083e0018a9e8113000c044420d80060ca2104c00305190816001910a8403000cb1f4099800602620d8c003036107fe00183f483fb000c97f41578006055a0fdc003051d07de001893683e7000c1b941a1800606820f8c0031bb507be001968483d7000c98b41e98006476a0efc0032a6507760018aa283ab000c17341d180060ba20e1c00305f507060018292837f000ca6a41bb80065e120d9c0030c5906be00196c4835b000c45e41ab8006210a0d4c003087d069e00183c6834b000c90f41a380060cba0cec0031fe9066600190c6831b000c881418b8006351a0c4c00320e1060e0018f308303000c7f9417f800644020b9c0031a9905c6001910882df000c7d8416d80063b0a0b1c0031cdd057600181ac82b7000c0d5415980060de20a9c00320e9054600190ca8293000c79c41458006339a09bc0031b1d04be0018d22825b000c77f41238006340a090c0032191047e0018f1c822f000c696411580060dea087c0031c6103b6001910681bf000c6a740db8006443a01cc00300ca036c0cb80df005600e206fc00300ca074c447940481b700ac06f81d300ca036c0018739120d037e06f800304fe019206fc00306e2000c37a80652f5e0b5486740db80060ca47b940cfa28602e48e940bf800602fc4c58e02817f0a0c08740bda10e09dc70840bb80063cca05bc00304c902c6001828a8157000c78940a980060c9a053c003034d029619a875c8143000c0d381ad0b3e5ee204ec0030449015633e805481370574198408b80063cea03ac00307b5015615280c0809b02b40e0836d076900de15280bf059a001499287c48067000c79b40318006096a016c003005a559a017c0031ef500b600183a104e209dc6d5402980063cd2013c0031e723d8413c8f0c8033000c136400782462a2a001c09d00060194045818901be026c02688868007001c6ce8019004e000c01b8033000e3da477c9205014e19fc0ec8f4e804f02840588172800701d40198007003200b405d81150006358c82690952012036c14c821900961dd43b887650f6e17dc0fd4003822a02ec01b808b00320154054802d0066001c00187b12a525a1c01880270dce00a4080802f193e3f3c7fe80a5014e02f4803402f803200b402a80bb022a00dc04580030f6200c40549529004e5a1c37380290066001c10c80b7005e3284052402980660744003901f1d36125c8418fdd20be029c8d983fd009604848f44003815200b40198007042208cc00180310052033c80f84971fba02ac8d940cf8066001c080802f1f9e401c7fe80a7017900be0168033000e02dc821802f209102de014829901d900c601680750066001c6948cf51a6a349c2b7829900625dba001c23303ca02a431e80750066001c0018d2919ea34d46938d610cfe0a6401886192ede086c24484248007001c0018f0e8157001c019901f005a1dd43b887650f6e02ac0678e8105a61c0c82f4003846600cc0038003200e02dc8244003820202a401980070c32000c7e780db0ef21da48b040038052079403a8823087a4734001943e822b02ec00c8055005a022c01b80750066001c6778dd51c3e379c6e0867f043204541198e1b0c32192c017821b048a47fc7074115803201540038de700ea33bc05d8dc1043200b470f8c53006e022c05487b1014a383c0178e1a817700dc045801900aa02a411380ba81db029cae5976f0f7a125c3bb80da815300b403a8033000e41446b38e23213644dc05380db0ee21edc054855b11fe398c80693152271015600c802d011600dc0588075000e3da47b18d111da213fc312972f00aa0c0c188862f1dce08547af40b78cfe036c8e7957a806f022c03a8033000e006401680371a223be47b18d9d1e1e029c06d87710f6e572c054855b053638fc77380b71e8d036e053819c819f) (ReplayFast.packedGroup 6 0x3cb2054c009023a0644349823102d5022612480a703221a4c00e83bd022202a4044926d037e05aa044c031231601940c8869302ba1724053843d2f7e00741de80432c2e02240e08b7b0ce638a40b6812f9e5a23e436a4089887a5b0c0768089048502a6088819102ba17240538031087a5efc04e821f0da202a2088c19102ba1724053803d02220882095cbfb054e0a7414f82b1037209ea08bced105e63da208ac0bf0ec60a1207ac5870235030605f808f037d02a643b8d108143065c08a40998322029c01e81a4812f16ec9d8407983ae172c10a822a80e711b408d404f83d604b201ac8f7015100ce27c811a8053048c014844d0305006e00d86d100661b2c04e8073006a0424091804f025900de33e804b006e0302027c101026d00de39a816c806b03cc2808507239a046c0978171009e045c0a2818b031a00d401b404f809601e40a9804f031101e615291d9258101ce00d86d10045006e08e81f10211002605081d100e601e40bf816d014e002401e81fd03be06bc2e48015003604949b580970dfe4b6442f812a80f303d405080a7001200f4039801d02f205fc0b685d900f206ac3a2808d02ba167c40d8143049a026412241438142074203cc07302fe05b40538009007a050c07a86f902f2028400e82d500f2042410386d10d96027448291f50bfe07442ec80a70276077cb8b824d0b3e0b7c40d8745041d01e60bf80a7001200f407a813b01f2028400e81fd00f2097448280b503a1060616a8f6882ff028479640fd8df20b5487c40f7823203dc08440a180120874142400980120a1406180a70276050407a80e100be060407e81df032e167405083bb041e0c6c05f40fd83ee48cc6d34009818603d400480a701fa05fa0c0c09911ee02720bfc885035903f61b581d481eb070c10a80b08013002400e81a703560b9a004ca490212029c0048015231603d40bf81af038603f40d2417f81860174009800903560074053933d0db214c416a8fef20da0ccc86882a104f9044e04e9195016103d6061805d065a083c16e8f1e8187044c07a40738d2616bc03981970b8a17542da80c303c103d607a810882e703cc16c81ab065a0b8416e8e328187029c10a843323ea085400685c50c7e57f40614073832e065405387fb042a0d540f680730381054619d816c82430664090844902a103b6076820482e305cc0bf844d02e104be0978181089a0672001c46b0006046a124c5070235007e8d2801e83d34a34b3a40838106046a099c6ab0ad504264db813303d2059412481bf021226e415b81e90836255c2ee816d011649b412741e9821226e415b8947001a26d44db816d03d2255c1cd86ef2cf611420f4c109001a11540f44249821209240b54109856e04244db42a38862046a0f4c16d08a104260f48109128e04cc99689b1040717240ef4133849226d2084c1972a4e1be4ba989b1001a4d744da89570406042440088cf12ee04c420383cb074604ca0f4c24f03d208bcba982558df205220f4c24f128e07a4930878e849f0e044c7420392ae116c4da41cb8b06046a052d741023501fe0b6808a80d3093c12682d68093072c0248203054501262e2820300fe029403487010092497402988c90381012605280690e02596400693f50416473408d870100fe13c422285dd03be0122052c2e300d201fc10184f10dae222c0e04069814a0924034807f040613c436b86b703822bb44908255086200349d540a589e20462034c70100d100ae01580a484eb00ac13a40618056018217cc02b07b905ae015816a85ef00ac3c042ef80564412176c02b26190bae0158e9685d300ac97542e7805634ba170c02b12a10b76015887485b300ac38642d580565d42169c02b222d0b460158bca859f00ac5e142c58056299a15fc02b178d0aee0158b58857300ac5e242b780562662159c02b17a10ac60158bcc855f00ac58842ab805629a2153c02b17b90a7e0158b5a853b00ac5eb429b80562f4a14cc02b17b50a5e0158be2852b00ac5e44293805627f2148c02b14090a3e0158a00851b00ac4f3428b8056281a142c02b06910a0e0158be6850300ac58c427f80562c3a13ec02b152509ee0158b1284e700ac4ed4271805629b2137c02b14d509b60158a3a841b00ac53741c5805629c20acc02b137d03fe0158be481ab00ac5ae409f80562f7a038c02b170d01a603f820309e21b5c35b826d03ae01a40f381e500e2130406a84d480e309b403f820309e21b5c35d81d700d212040f382b9088a16cc0e5815880d301fc278820d05c600ac08d807f09e211141058249013e03fc03486652d322f1c0e78c0480d300ac124844509e2082c03480711a0e0f7c0e781c481ff00ac12484f1088a01a40388d3119e603fc6ac409f805601a404f426d80fe13c410184450dae1aec0e096110d19083621885830f62119a03fc4f100fe1b1c2f7407f89e217ac2a781fd097d012601583d700fe01220acc02b022a056416c83d8840713c420a86c303fa13c410141bf80560d120dbc6a721fe06fa0b6c02b0eb904e628781392395058e0db814902da0bdc0b141b7836e3b3c17a8e64836f0bcc1788e76833f008c10681b680e300ac03840b5804a067c12680b48123024408d426788d6046a130cf5f1eb211247a74095812a046a0dec4d1037909762e6809c840b0814368800283ff)))) (q (q (ReplayFast.packedGroup 6 0x2462ec80b3032e0db40f7408d802a04fc0d14079800201ae01893e70c7e011c21287b103ae020c0d3405b80ba00cc5ea82d902a2016caaf404b80f60422018c0790096029c9b4817f0c7e011c0ce8079002a012c01886a7038203e40d290ff000206f2018c5230f62230403c80150096011c31f81d7035e06940618031011a01ec114806b100a05ca039c25304ae4ab4106404b809618fc02387b1045e067404a80008097011c31f81d7028a4f9c0ce804a80bf0f2c01940438322072402f914702be0584092938501c202640218009037e480202fc05f228e00740718673008602c202fd14702be04949c2819100ea3814075800b034901560f3809c80970244025404d885601ca025c171021100de0e585c50e0202940e785e914fa01440604005869607da000c1030012000400281070236044c02f802303ce079402580370252082c212858d0da622a201bc05f020607b40048001000a041c08d811300963c2476a802303ca079c06181c111521b4c7838037056a3c044558c6718d253f4212849d0936139c02695a2809707b4004802303ca04046cb8d85009611e41528055025e088c01b405f80be040a088c18f0521017e36888a880b7246400a805f00b60b6c08893a48237040c36588a8820f00240838005800a3af404e812d05e60b94786952f1df50016004809d0002040409b8d8305e60b946cd952f1b15000608d81631a22040c3698d0b19fa048c66e827703ca079c08181ed1a121b2c083811319f2076428b82a5024609dc45586970822214c68287ad084a56542448001000a24220ecc67d054a048c13b88ab0d2e06744298d050f5a4e440ec416382061b44688411b813a33dc09182f305ca343ca978cfe820f089c5244103806a07c408181070211041637c81628177046c133823d02ce4f9a049c0351e1e024c0828d9c816f136426e82b88127002464280a700ca07f400e8109023200f40298093044a0c3446b820504c208dc79640418126042201ac035008202dc1044041844202ec004403581ee3c1401a82210012010405dc2311e45010604e86c31eb100d611081ed006a00247aa821d1d8e02740208f4903c61e8c3e180bb059a0a9476f822d1e4502ee0048035044208740ed8f5500a602ea10ec287046a1b5a05dc22103da00d404e80bb008208720edc221007a029a05dc0f3017602b407b40bb9d8e02ec0ed82f1069a39ca020c2211d8e364c01a81ed0c6e01043538fab084a52fc7a8422195d2042210fc72d02d900d6011803501ed08767638f591e921b3436181e30c563d442468f54842b17140e585ea841f5c5c01941f199ba33f499b81088207040c08441ed84220022038c57505924e841328837107e0e4c95d8783266a0f140a588b0806701c401980d103d900ce1078b5300e200cc3808a6283db083c0388b51006607b43808a6083db01c40f8820f16a200cc0f68049173e029472d875504d1083e5d8820f00e20344531420fa4c207b2052c5c50eaa02920f6c1ed00e1029609480a483db07b45d681cf176907b60f88bb1176a106c0f691e11615081602081988287050c8d241f193f207c40068bac83e327e40f8822f174d07c6053813125d22ec2019c03300ea298c5d6845b176100ce0198bad174e50945d84033845e2eb40f889f9029e1c9417c8bb10e0e4cb4a038ba70b7a2e6c353817f006612920f8c1f1040a11544fc820500ea2ec45a48b0a840b298c1028bad2ae62b5c4fb4205845e07c65d38bad123a49fa0c6c18b054606320f6c07514c507aea0183ee82170b1c08541e18e4e0cfa079c0f32dc1075607992b081d303cc07440eb81e603aa08ec0f311dd042608e810882330464084417182e204220e1c2490211024e04981088123024408441bd8a0204220dcc4f5021106c62848108810f021c084407b80f6042203ac075021101a61b58068835b0ea424c408d8b5202320d4c3af0719018e0d48062812f15a404b402180420c120d5c43d0841067621e8426833310f4211411b88de046a0c6c4670235062e276811a8313117c08d418388c2046a0bfc413023505c627d811a82d719dc08d40938126046a0b3c57f0235055e21a811a82a7007436c41458362042200dc2110116047c11882270466006a0a1c11b0a0a0422094c5030235023e047810882430e043ca41139e1634340808d9882230c54b77403b847200ec13b825f1b99040e67e8ae90206362206ec4eb0235036695d8aef27fa059a060c0490eaa3042054c0d1143102262ee82e9039e1c3a03ac0a7003a0ef4004808924c206440ae85c916f606fc054807525b20c2c33940a983221a4c0ae85c901124984053801d077a06fc79680090832162437c8b7b00625efc08d82111dea167c8c585db01e6055c77e804301ba088433989350e8a159421d86050ce2096411f81110242090c16a90311bfe324c2434089832205742e486f9014e02a402180090832046c77a8089032205742e485b90d260884063824b053606f412b40b58a3e0a62054c0090832046c77a8089032205742e48693006202740588695015209748ca926d0256092c14d8475052902a600e80a703fa462c01780a9276a0bdc061803d016902a6058809d003a0024053918b01b2465493684a1025244f437e860704a24aca044c089023a0464054811324da0644349816d0182) (ReplayFast.packedGroup 6 0x344509402d8746001c064872f036a019c000402580ba1652011d5a31c7d00360058a27000e0034b73883301de21f44e5400d80ba2852005c05d004a001c00680230e02177400582e9039e1c3c05284d30eaa0124ad182131cbd002e02e85dd005a002c0178051180a073c14a402f805e073c14b402f984e002e0128007005a032c011800d0e020124052875509a601bc6ae800b1cbd00b602e870114ee008c0128007099e00d2012c05d00461c0402485dd000e009401682ab14ea073c01b8a7d09b201bc3aa915f1aba29e4102968a805b0124607805d004a01242ee800700a200b4167402580ba003438080490bba270c2f88a0e8047008c380804914f6008c2ee802500a20124607402580ba008c012800d0e0201240038a0f14ea00b606b8b2680470174380802d14ee00b400687011396008c094800700de009401681cf09921714380802f0afa03643f1880d1f3a1bc435580310702083c5454031839e1c041f18393148a1d544a0402f804600b401281cf02521c040038faf15021d5404d86f92eb6038c06d40238252001c0378025005a073c380802f14a21d54094800700de009401685c500925ef40a787890f16111c40487c9080e10247ce86f10d56155c018857d2bda098c09886ef229e008a018c701147d00be5448a53029e4f2c22386ef080e1024afe8a80805b04a42168025039e177400380cb005a5c440288e5b10261e7cb0d8b55001a28ac06689ea805b091c0948e5b000d009602e8129001a1c040248007004a0b141678e5b0525009602480250bba1c0405e402582521c04003802516ae3e74136402580ba04a400687010bba204c3cf802d05d2001c46a8024805b1c04106402582fa04c40404005800a027436880f680470174048808d013653940504019848208ec02b80f2800f017403a8019004617740d88415039e1d540034023833e0024011801d003200b40e1801f0062020c0ca8193005e00940fc8087070203b2017c1c30012006403d8381005d00c602e80a7026205746108c030b924ea460d402d801204240208035011e00b426b8c20805f022c3698028804701740178023003a01d400c8a370ae616f42f188372576029c06181090262031c0dc81c300424ea453d8c0928960514054402f80ba008c03a801914ee28dc22d857316ce017403a8a3714ee00640618109018e13240dc81c30bce2fe4419842d283656e4b0d80c11809008e011808f001100b602e8067003a01d400480a70232021c03d8131024e057453b8a37142a16e450140238032034402e8067003a01d400480a7010e01ec098830d02ba272c51b85b91e850086051915a803300840538131004601d400c802d01d617240df82e6805b01cc148402183620082011c05d0012023c08484c900ea0034053801d00d205140fa81c30ae2178441a866b02620b5405a4021803a002405386930212012c1ab40198502017414a80890e22007403a80190012029c09880230382027402a81f9005a13240dc81c30362030403485bd2752394c41988090042030c063915b00c205141584021814e023c03d823104520c34010402d8212046410e8231015a0264018402380ca029c0048711003a1a843528b0500be04240258119011e00f41868005046208a4010c0210349006603a80190eaa01a401186d10082135c016401980ba1c4400e802f1146006431c80ae8113027c04480a6813f070c020c04100110226098808900ea027c06980690b7a394c26b93a9106649d409281c504de0e0c019412583fa0194148886d236e020c07582a70b3a235a034c06904e1034e02e8089003a002403a81450282023c0cc8109037205b437c82d501a6449c20482b081a7034c40488331ca6095a069d15b0de2034c177409f8112027c07f85bd024a06e40e182b305da150425741258112024e0b680928113017403a85dd036201242e2800d042a022417580eb00ba049416282bf059e053438281a8824b3afc05ec2ab00a20aca031c0c102d900c6388803080bf017c031406980ba0ae4028809e80770a4410681e9248900b602e803b005a561c05e405d80ba01a40db4033840600ca018c03100650246048803282230d2c088411b843e00ca050c0a10065044e9ae803280c30d2c0304081810200ca031c0630065041e459803282070d2c0fd4101834200ca07ccacf006503ae0ef803281d30d2c0e840e386965dc2070d38b006503760d78032819b5bcc01940c185a600ca05dc1cd006502ce96c803281634a94019409ba62600ca04cc34b22dd023639680328107065c0194017879200ca007c017001e03ca005c05301e6002c0744079819a0324155406b87020a5a034c05d003e1a9c0dd405d814e086410d405b849a00ca022c0cb04d9007e022801f0139011e12b829904ea094a022c045031601140c1805b0da2062400f9547016202b4075805d008d016e02281c2808f08f40044045803e07cc04e80b10c6e1a1c21281ab001601142e488b304b100c60d9824d00d20f2c04d401f80d61a8400f80312b0e4f9c31f8047084a059c21487b10272075c0d381df02ba020c2d4819100b6030a00fc03127ce18fc023842502861c043d881d7034e007c04180dd2b46030a035c7b100f2070403581d7008e18fc214803127ce0234212809901c2055c02e816b038602ea04cc06b0185)) (q (ReplayFast.packedGroup 6 0x2c407c86ab18ba303a017c05d002e001c0048c0309b6000c2ba81f50bc620cc0778a87006a053492c802e805b017400b81f50012000c0038c0315a2136c036807114122a1a00bc00900163082006c05d0006002400381650016308438f81f50bc620fc3f4851116850026053805d0262000c2bd80070016002465f81f51e86178c511806f106629dc40484db0efe00d42a2818b14f6085c58a400980ba0024001857b000e010c1c98017079e00340fa85e3276620fc5a387e925c500360058007184a2d04161934e801301740988003001600c40218393005a01740018007006200342bd81f51e86178c1e1806f106620d441f800916ce2dbc404866b0fd205ac3bf851d07ce151420380fb0e46099c0c58b6a80630174001800b197e07d41e18a2314a1003602e800300160034016d6c117fd003602e8067000615ec00381f51e86178c41b883f105e4aec3f4923508e6003417a915107d10036996800280130174001800715422d9c26d80708007017400480070062003407a84dd0006002c01a81d5005a029a006ca29001a002401c8006806300340048007006200dc01cc29123c2278a01bca29006301740068735001605b40048003000e11549c281f50df20e4c01c803701c200c47b48a4b0ed60c4c16180848063017400180070012003422a81f5270a0e4c01c803701c21be439a800b02da03f405f803102de08c4619403180ba000c0038009001a11540fa9385072600e401b80e12846031c01680308073003439a800b00fd00de02e806b0702138c019c4db0529005600382c32651004e0098015026900c602e800d0e6a0024005800700ee04aca45824b27ba0a6a016c155033607aa006c02d001a0a42016c00d0506017400184550012001c3b1829504a60b5414b84db0e0e0b02006c009000e00b4018800d2dce20fc3f48003270a0e4c9718b468063002400184550ec6044c52586f9070203c43b58148805b00b402e8007001228544f196e7107e1fa40888f92805b01740048003005a02ec0638a2d01f2083c50a8133143500b602e8007001228544f189ed2dce0b0c1ce92f0803b01741e7825b00861ca457a40098016289c00480a702f605e452480068013000c053805d08aa508c0058007028204ec00e880f006200b400481d50df25c64103403180ba508c0a0801d0276203c0988021270a0e4c22a81550016001c5fe8c1518162cfc0188b7324c203840f08c22806301740058bfd0b7e001c0738c2301660c2429d402da83e008422a800b005a22b460b805d2846050400e813b101e04c4063800b0de600c45b28b290e0e13bc0d696cb10ce044c2c7927524e63002018c6f30ada002c00395032a2e150c383881922ae2da2016c05d026200849c2839308aa002c00380bf022a54c40708381269e0f846008c190fc216fc2b6935a8013025400440218016095a006c05d1809000e006802d0062000c0108381006601740168007055a29dc54384db05821c143838a8b14a20cf407c802f123e085cad18e48806701740168021070e0e040018007055a29dc54384db058200cc38287070df22a2c528802f21c9008600182ad045e0952001c05d005a08bc0fa812100ba001c016822f000603d426e802103a62cec01c8b2c8043001c00180f509ba159c016822f296a1be4005808b029200d40b6802f0ed5000e016822f014e00dc00386f902620124025800300a2136c01080350da6045a025c17703b9000e00380030116048c369804e8007017437c80030992192441f87e903ba002c1f180ab01160e4c57e828902361b2c3a94049827604c401b800b009223ac06280210036022c0018063017d008602e81f5000e292c02885e3106620fc40487e9030a012c0658b1500420132025c05500a1012602e8131006e001c0fa811f1496178c41f87830092019c3fb805109b6012c00380cb021a14da025c05d000e04c402881f51496178c41f8783009606d402acb3b00724ba40c68c0e80a301745fd92e91805012e02e800709b613740c68bf8809301740fa80071496178c41980ef028201040a99451030e016c08082011d42052c9eb4041858e0e1c0964037833e007c01b805d080e001c098809717f6136c01a403780ba4f9c082403180ba002c51b402d801601a4016803103fd00ce68a801f1e4500c60168007041a00cc01896e7106603bca4080d48067017401682bf041a00b401b80072dce20cc077940b006500de02e800703ea00c4b73883301de502c01b871101f20234a0b82b2806f001c018896d01fd00c602e82be805b0174003820d0ae608bc0fa85e3106603bc016827f06325204a0582d105761c4407c808d282e0b3a016c28100ba083400384db006a15cc11781f50bc620cc077800b281600b401786f902da0602017c00b018100b602e8007041a15cc11781f50bc620cc077948104a5009602e85bd0529003602e800b000e0034012828f02b20a2c149896d04e5009602e800b1422001c006802d09b60092016c007001a00b44e689bb23c22722016c02d13c5009602e8a171382277418c8a12801b01740068007001600940178159052609cc26d96e7006a20cc077948101820a32017c05d004a0034003802f138226ecb7382c3107e1fa401880f90a2226f2018c0072b46084c715402f805e03444f0402f80ba0094003802d09b6) (q (ReplayFast.packedGroup 5 0x149d08837105e004415f947708e651d41688725001a0aea008c003001e00242e4819100021bbc2de801126ee5a52007c005004100360b3801c80131be4000c0050016095c0018575000e001401285e3001a0004037883725764ef41294001801a000c0b280070012000400b811c800300040034009800e00040038005001a000c004801300de009400c800f0115006602e800b000e001405b800302ca00d40ea806f0d961b4401f80f300b2014ca8082a90b4216cc136807d02b5004e02e800b000e001400680b70006059401a830300de3da468786cb0da61b4408e801703da3c347b28f5d004e3b9432282a505950026006800900260174003800b000a02dc01a805d00060594003800b03aa1b4401f80f301ca071c0b6401380ba000c0038015001a0014004801300de002c05b80251a0e007c3698019001e00a200cc003000e53840064009801a00540098003000e01bc002802502ca002408e8d6701be003e00780028027000c003806f000a033c15e82808013000c003800d00de001401280091ace037c007c2f51e850026004805d0006001c006806f0016001405b8575004a178c41b92bb0ffa0594250847b0262010c01e8169061e114c00c4009800e000c0b2800d001e00240f2801301e5005e00181650036001a004c05d002a000c003800d00de002c00280b702ca07546ae80170012400c00dc057045208b4079803d0ffd005e02e80070016001405b80b91c29002602e800b000e00340ea8211002a0c0c00280b7000615d401285e3106e1ff441988092116005c7ce8008802f000c003806f000a0abc165864b0b2d005602e80050529003602e8005000e00cc00b800d24c2001400a8252802f001c01a818b0036005c011401b806a062c36986d10d96001c0f695a3002e38e40878e371c5638ec13c88aa802f00140038079008a0aba00ac0030aea001401285e3106e4aec2a4805d002a000c1818165037e1ffa00ac303000600140b2800b2cfe011a008c005052d00360058093031600340028003000e0a04008829a801b0014141400985360016002800d001217241c08387020d0016002800302ca0a1408f400d8006002409f8147000a059406e828501d1001600680090b9203ac1c0808b00360012006c041000d002602e800d0006005c2ba81f50bc620fc3f48009183e005459d4009801200346138017000e09ac5a1400d801200345bc805d0006005c2ba800703ea178c41988090012002c0168c031262136c01781c7018e042c0188037181e1af40ba93f7005640ea01bc1c7018e002c0038c5d0e461aac21593f7207604f4015c103005500c602e8c030e22) (ReplayFast.packedGroup 2 0x2a0004007800700060594005800909b600d42de8005001a030401d8280801b000c0028009041a053414b800b001e05b4141808b0e0a501a000c00f000e5b9c41b882f00021bbc0028003052e4e04129400980ba00140078007006601740048003001e15d400380010dde)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34139 : (runProg 6 (evenMask 217) (s34139,get4 s34139 0) p34139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h88 h90 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s34139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3660,Z7555,(R u1 Z3 1)⟩,⟨Z971,Z5016,Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5831,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),(R (R (R Z7000 u28 28) u64 64) u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z176,Z3883,(R Z7669 u88 88),Z176⟩,⟨Z1114,Z5302,Z1114,Z1114⟩,⟨(R u109 Z1930 109),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2694 49),Z7193,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z365,(R (R Z4546 u62 62) u126 126),Z7779,Z365⟩,⟨(R (R u26 Z1333 26) u28 28),(R Z5532 u87 87),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R u120 Z2091 120),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2999,(R (R (R Z7335 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z613 u80 80),Z4844,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1520 26),Z5710,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2272 107),(R (R Z6916 u64 64) u70 70),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3395,(R Z7423 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R Z7578 u28 28),(R u65 Z31 65)⟩,⟨Z1002,(R (R Z5045 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1778,(R (R (R Z5866 u62 62) u124 124) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2527 49),(R (R Z7035 u64 64) u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z193,Z4118,(R Z7690 u28 28),Z193⟩,⟨Z1153,(R (R Z5361 u62 62) u126 126),Z1153,Z1153⟩,⟨Z1990,(R Z6448 u64 64),Z1990,Z1990⟩,⟨(R u120 Z2764 120),Z7246,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4686 u62 62) u126 126),(R Z7822 u64 64),(R u1 Z414 1)⟩,⟨Z1397,(R (R Z5556 u87 87) u124 124),Z1397,Z1397⟩,⟨Z2179,(R Z6796 u28 28),Z2179,Z2179⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7355 u16 16) u28 28) u80 80),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4874 u62 62) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,(R (R Z5736 u62 62) u126 126),Z1579,Z1579⟩,⟨(R u109 Z2315 109),(R (R Z6934 u70 70) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3488,(R Z7448 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,Z7614,(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),(R Z5230 u87 87),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1840,(R Z6044 u70 70),Z1840,Z1840⟩,⟨Z2574,(R Z7085 u28 28),Z2574,Z2574⟩⟩,⟨⟨(R Z271 u14 14),Z4270,(R Z7729 u64 64),(R Z271 u14 14)⟩,⟨Z1207,Z5396,Z1207,Z1207⟩,⟨Z2044,(R Z6554 u28 28),Z2044,Z2044⟩,⟨(R u120 Z2867 120),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 Z496 78),Z4740,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1460 u90 90),(R (R (R Z5579 u62 62) u87 87) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2221 43),(R Z6843 u28 28),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3239,(R (R Z7372 u16 16) u80 80),Z3239,Z3239⟩⟩,⟨⟨Z764,Z4929,Z764,Z764⟩,⟨Z1602,Z5760,Z1602,Z1602⟩,⟨(R u109 Z2356 109),(R (R Z6958 u64 64) u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3545,(R Z7485 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R (R Z7643 u28 28) u88 88),(R u65 Z128 65)⟩,⟨Z1098,(R Z5265 u124 124),Z1098,Z1098⟩,⟨Z1876,(R (R Z6234 u16 16) u80 80),Z1876,Z1876⟩,⟨Z2636,Z7170,Z2636,Z2636⟩⟩,⟨⟨Z335,(R (R Z4412 u87 87) u124 124),(R Z7755 u28 28),Z335⟩,⟨(R Z1305 u90 90),(R (R Z5462 u62 62) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2075 u56 56),(R Z6717 u70 70),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u49 Z2902 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z557 107),Z4794,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1497,Z5671,Z1497,Z1497⟩,⟨(R u107 Z2239 107),(R Z6877 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3319,(R (R Z7393 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4976 u87 87) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5781 u62 62) u126 126),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z6977 u70 70) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3615,Z7517,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R Z7563 u64 64),(R u65 Z19 65)⟩,⟨(R Z984 u87 87),Z5023,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1742,(R (R Z5841 u62 62) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2513 113),(R (R Z7015 u64 64) u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z180,Z3992,(R Z7676 u88 88),Z180⟩,⟨Z1130,(R Z5311 u124 124),Z1130,Z1130⟩,⟨Z1943,(R Z6304 u88 88),Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R Z7201 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4592,Z7788,(R Z375 u16 16)⟩,⟨(R Z1382 u28 28),(R (R Z5539 u87 87) u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u120 Z2095 120),(R (R Z6774 u16 16) u80 80),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u43 Z3018 43),(R (R (R Z7339 u16 16) u80 80) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z617 u80 80),Z4851,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1547,Z5716,Z1547,Z1547⟩,⟨(R Z2294 u124 124),(R (R (R (R Z6920 u16 16) u70 70) u80 80) u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3432,(R Z7428 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R Z7587 u64 64),(R u1 Z36 1)⟩,⟨Z1018,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1018,Z1018⟩,⟨Z1782,(R (R Z5968 u16 16) u80 80),Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R (R Z7054 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4200 u87 87),(R Z7695 u28 28),(R u1 Z206 1)⟩,⟨Z1158,(R (R Z5371 u62 62) u126 126),Z1158,Z1158⟩,⟨(R Z1994 u70 70),(R Z6476 u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2785 u126 126),(R Z7251 u28 28),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4702 u62 62) u126 126),Z7835,(R u65 Z440 65)⟩,⟨Z1403,(R Z5561 u87 87),Z1403,Z1403⟩,⟨Z2201,(R Z6817 u64 64),Z2201,Z2201⟩,⟨(R u109 Z3143 109),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z4880 u124 124),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1583,Z5742,Z1583,Z1583⟩,⟨(R u109 Z2321 109),(R Z6939 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3495,(R (R Z7452 u28 28) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3793,(R Z7626 u64 64),(R Z87 u70 70)⟩,⟨Z1065,Z5248,Z1065,Z1065⟩,⟨Z1849,(R (R Z6064 u28 28) u70 70),Z1849,Z1849⟩,⟨(R u49 Z2578 49),(R Z7112 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z308,Z4312,(R Z7735 u28 28),Z308⟩,⟨Z1218,(R (R Z5406 u62 62) u126 126),Z1218,Z1218⟩,⟨Z2049,(R (R Z6568 u28 28) u64 64),Z2049,Z2049⟩,⟨(R u120 Z2872 120),(R (R Z7302 u16 16) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z509 u90 90),Z4768,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5653,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2225 43),Z6850,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3252,(R (R Z7377 u16 16) u80 80),Z3252,Z3252⟩⟩,⟨⟨(R Z774 u80 80),(R Z4934 u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1610,(R (R Z5766 u62 62) u126 126),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6962 u70 70),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3564,Z7490,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z149,Z3859,(R (R Z7648 u28 28) u88 88),Z149⟩,⟨Z1102,Z5270,Z1102,Z1102⟩,⟨Z1885,(R (R (R Z6248 u16 16) u80 80) u88 88),Z1885,Z1885⟩,⟨(R Z2651 u56 56),(R (R (R Z7176 u16 16) u80 80) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z348,(R (R (R Z4416 u62 62) u87 87) u126 126),(R Z7760 u28 28),Z348⟩,⟨(R u26 Z1314 26),(R (R Z5492 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2079,(R Z6726 u70 70),Z2079,Z2079⟩,⟨(R u113 Z2934 113),(R (R (R Z7320 u16 16) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4810 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1501,Z5688,Z1501,Z1501⟩,⟨(R u43 Z2243 43),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3328,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z930 u90 90),Z4994,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R Z5794 u62 62) u126 126),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨Z2482,(R (R Z6982 u28 28) u70 70),Z2482,Z2482⟩,⟨Z3619,(R Z7525 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R (R Z7568 u28 28) u88 88),(R u65 Z23 65)⟩,⟨Z989,Z5031,Z989,Z989⟩,⟨Z1756,(R Z5851 u124 124),Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R Z7023 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z185,Z4032,(R (R Z7681 u64 64) u88 88),Z185⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z5329 u87 87),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1959,Z6330,Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z7223,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z386,Z4624,Z7797,Z386⟩,⟨Z1388,(R Z5544 u87 87),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3044 107),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4859,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z5722 u124 124),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2301 45),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3437,(R (R Z7433 u64 64) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7595 u28 28),(R u1 Z40 1)⟩,⟨Z1029,(R Z5205 u124 124),Z1029,Z1029⟩,⟨(R u107 Z1815 107),(R Z5992 u28 28),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R (R Z7059 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4236,Z7700,(R u65 Z237 65)⟩,⟨Z1163,Z5377,Z1163,Z1163⟩,⟨Z2018,Z6506,Z2018,Z2018⟩,⟨(R Z2809 u56 56),Z7263,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z459,(R (R (R Z4722 u62 62) u124 124) u126 126),Z7846,Z459⟩,⟨Z1409,(R Z5567 u87 87),Z1409,Z1409⟩,⟨Z2205,(R Z6824 u88 88),Z2205,Z2205⟩,⟨(R u109 Z3151 109),(R (R Z7363 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R Z4892 u62 62) u126 126),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1587,(R (R (R Z5750 u62 62) u124 124) u126 126),Z1587,Z1587⟩,⟨(R u109 Z2325 109),(R (R Z6945 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3501,(R Z7460 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,(R Z7632 u64 64),(R u1 Z101 1)⟩,⟨(R Z1089 u87 87),(R (R Z5256 u62 62) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1859,(R Z6094 u70 70),Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R Z7130 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z318,(R (R Z4361 u62 62) u126 126),(R Z7746 u28 28),Z318⟩,⟨Z1254,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1254,Z1254⟩,⟨Z2054,Z6682,Z2054,Z2054⟩,⟨(R u120 Z2880 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u43 Z531 43),Z4774,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1484,(R Z5660 u124 124),Z1484,Z1484⟩,⟨(R u107 Z2229 107),Z6856,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3262,(R (R Z7383 u16 16) u80 80),Z3262,Z3262⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4942,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1619 u87 87),(R Z5771 u124 124),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6967 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3574,(R Z7501 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z160,Z3863,(R Z7653 u88 88),Z160⟩,⟨Z1106,Z5276,Z1106,Z1106⟩,⟨Z1889,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1889,Z1889⟩,⟨(R u120 Z2661 120),(R (R Z7180 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z352 u87 87),Z4492,(R Z7764 u28 28),(R Z352 u87 87)⟩,⟨(R u26 Z1324 26),(R (R (R Z5506 u62 62) u124 124) u126 126),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u120 Z2083 120),(R (R Z6732 u16 16) u80 80),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u26 Z2961 26),(R (R Z7325 u16 16) u80 80),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4816 u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1510,Z5697,Z1510,Z1510⟩,⟨(R u43 Z2247 43),(R (R Z6900 u64 64) u70 70),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3372,(R Z7410 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z934 u90 90),Z5004,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1664,(R (R Z5809 u62 62) u126 126),Z1664,Z1664⟩,⟨(R Z2486 u80 80),(R (R Z6991 u64 64) u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3635,(R (R Z7530 u28 28) u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R Z7573 u88 88),(R u65 Z27 65)⟩,⟨Z995,(R Z5039 u124 124),Z995,Z995⟩,⟨Z1772,Z5856,Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z7029 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z189,Z4092,(R (R Z7686 u64 64) u88 88),Z189⟩,⟨Z1149,(R (R Z5337 u87 87) u124 124),Z1149,Z1149⟩,⟨Z1965,(R Z6346 u64 64),Z1965,Z1965⟩,⟨(R Z2757 u56 56),(R Z7236 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4640 u124 124),(R Z7807 u64 64),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1392,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1392,Z1392⟩,⟨Z2175,Z6788,Z2175,Z2175⟩,⟨(R Z3073 u64 64),(R (R Z7351 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4866 u62 62) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,Z5727,Z1575,Z1575⟩,⟨(R u45 Z2311 45),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3463,Z7442,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R Z7604 u64 64),(R u1 Z44 1)⟩,⟨(R Z1036 u88 88),(R Z5224 u87 87),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u107 Z1828 107),(R Z6034 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R (R Z7064 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z263,Z4252,(R Z7722 u64 64),Z263⟩,⟨Z1202,Z5389,Z1202,Z1202⟩,⟨Z2026,(R Z6529 u64 64),Z2026,Z2026⟩,⟨(R u120 Z2818 120),(R Z7292 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4732 u62 62) u126 126),(R Z7852 u64 64),(R Z481 u14 14)⟩,⟨Z1444,(R (R Z5574 u87 87) u124 124),Z1444,Z1444⟩,⟨(R u43 Z2213 43),Z6837,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3234 u64 64),(R (R Z7368 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4903 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1591,Z5755,Z1591,Z1591⟩,⟨Z2329,(R Z6952 u70 70),Z2329,Z2329⟩,⟨Z3519,Z7476,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R Z7639 u88 88),(R u65 Z118 65)⟩,⟨(R Z1094 u87 87),Z5260,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1867,Z6206,Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z7146,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z328,(R Z4374 u87 87),(R Z7751 u28 28),Z328⟩,⟨Z1293,(R (R Z5428 u87 87) u124 124),Z1293,Z1293⟩,⟨Z2062,(R Z6710 u64 64),Z2062,Z2062⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7311 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u107 Z548 107),Z4783,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1490,Z5664,Z1490,Z1490⟩,⟨(R u107 Z2234 107),Z6869,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3300,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3300,Z3300⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4968 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1623 u87 87),(R Z5776 u124 124),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6972 u28 28) u70 70) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3589,(R Z7508 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z172,Z3875,(R (R Z7659 u64 64) u88 88),Z172⟩,⟨Z1110,Z5292,Z1110,Z1110⟩,⟨(R u45 Z1905 45),(R (R Z6269 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2678 u124 124),(R (R (R Z7187 u16 16) u64 64) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z357,Z4512,(R (R Z7768 u28 28) u64 64),Z357⟩,⟨(R (R u26 Z1328 26) u28 28),(R Z5523 u87 87),(R (R u26 Z1328 26) u28 28),(R (R u26 Z1328 26) u28 28)⟩,⟨(R u120 Z2087 120),(R (R Z6765 u16 16) u80 80),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z7331 u16 16) u64 64) u80 80),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z606,(R Z4825 u87 87),Z606,Z606⟩,⟨Z1516,(R (R (R Z5705 u62 62) u124 124) u126 126),Z1516,Z1516⟩,⟨(R u43 Z2251 43),(R (R Z6907 u28 28) u70 70),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3380,Z7417,Z3380,Z3380⟩⟩,⟨⟨Z958,(R (R Z5010 u62 62) u126 126),Z958,Z958⟩,⟨(R (R Z1676 u80 80) u88 88),(R (R Z5821 u62 62) u126 126),(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),(R (R Z6996 u28 28) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3652,Z7547,Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R Z7556 u64 64),(R u1 Z4 1)⟩,⟨Z972,(R Z5018 u124 124),Z972,Z972⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5835 u62 62) u124 124) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7003 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z177,Z3884,(R (R Z7672 u64 64) u88 88),Z177⟩,⟨Z1115,(R (R Z5305 u62 62) u126 126),Z1115,Z1115⟩,⟨(R u109 Z1931 109),(R (R (R Z6291 u16 16) u64 64) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),Z7195,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,(R (R Z4548 u62 62) u126 126),(R Z7781 u64 64),Z366⟩,⟨Z1360,(R Z5533 u87 87),Z1360,Z1360⟩,⟨(R u120 Z2092 120),(R (R Z6770 u16 16) u80 80),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u43 Z3002 43),(R (R (R Z7336 u16 16) u80 80) u88 88),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4847 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1521,Z5712,Z1521,Z1521⟩,⟨(R u107 Z2273 107),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3399,(R (R Z7424 u28 28) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7580,(R u65 Z32 65)⟩,⟨Z1005,Z5046,Z1005,Z1005⟩,⟨Z1779,(R Z5867 u124 124),Z1779,Z1779⟩,⟨(R u49 Z2528 49),(R (R Z7036 u64 64) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z194,Z4120,(R Z7691 u28 28),Z194⟩,⟨Z1154,Z5362,Z1154,Z1154⟩,⟨(R Z1991 u70 70),(R (R Z6454 u28 28) u88 88),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u120 Z2772 120),(R Z7247 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z429,(R (R Z4688 u62 62) u126 126),(R Z7829 u64 64),Z429⟩,⟨Z1398,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1398,Z1398⟩,⟨Z2196,Z6797,Z2196,Z2196⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7356 u16 16) u28 28) u80 80),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4875,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1580,Z5738,Z1580,Z1580⟩,⟨(R u109 Z2316 109),(R Z6935 u70 70),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3489,(R Z7449 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R Z7617 u64 64),(R u65 Z69 65)⟩,⟨Z1044,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1044,Z1044⟩,⟨Z1841,(R Z6048 u70 70),Z1841,Z1841⟩,⟨Z2575,(R Z7097 u28 28),Z2575,Z2575⟩⟩,⟨⟨(R Z272 u14 14),Z4280,(R Z7731 u64 64),(R Z272 u14 14)⟩,⟨Z1209,Z5398,Z1209,Z1209⟩,⟨Z2046,(R Z6556 u28 28),Z2046,Z2046⟩,⟨(R u120 Z2868 120),(R (R Z7298 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u78 Z498 78),Z4741,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),(R Z6846 u28 28),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3241,(R (R Z7373 u16 16) u80 80),Z3241,Z3241⟩⟩,⟨⟨Z767,Z4930,Z767,Z767⟩,⟨Z1604,Z5761,Z1604,Z1604⟩,⟨(R u109 Z2357 109),(R (R Z6959 u70 70) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3546,Z7486,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R (R Z7644 u28 28) u88 88),(R u65 Z130 65)⟩,⟨Z1099,(R (R Z5266 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1878,(R (R Z6236 u16 16) u80 80),Z1878,Z1878⟩,⟨Z2642,(R Z7172 u64 64),Z2642,Z2642⟩⟩,⟨⟨Z341,(R (R (R Z4413 u62 62) u87 87) u126 126),(R Z7756 u28 28),Z341⟩,⟨Z1306,(R (R Z5471 u62 62) u126 126),Z1306,Z1306⟩,⟨Z2076,(R (R Z6719 u70 70) u88 88),Z2076,Z2076⟩,⟨(R u113 Z2921 113),(R (R Z7317 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4797 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1498,(R (R Z5678 u62 62) u126 126),Z1498,Z1498⟩,⟨(R u107 Z2240 107),(R Z6880 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3321,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z906,(R (R (R Z4977 u62 62) u87 87) u126 126),Z906,Z906⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z5786 u62 62) u124 124) u126 126),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6978 u70 70) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3616,Z7519,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,Z7564,(R u65 Z20 65)⟩,⟨(R Z985 u87 87),(R (R Z5027 u62 62) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1752,(R Z5844 u124 124),Z1752,Z1752⟩,⟨(R u113 Z2515 113),(R Z7017 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z181,(R Z3996 u87 87),(R (R Z7677 u64 64) u88 88),Z181⟩,⟨Z1139,(R (R Z5312 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1944,(R Z6310 u28 28),Z1944,Z1944⟩,⟨(R u113 Z2719 113),(R Z7203 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4596,(R Z7790 u64 64),(R Z377 u16 16)⟩,⟨(R Z1383 u28 28),(R (R (R Z5540 u62 62) u87 87) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2097,(R (R Z6775 u16 16) u80 80),Z2097,Z2097⟩,⟨(R u107 Z3037 107),(R (R (R Z7340 u16 16) u80 80) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,Z4853,Z618,Z618⟩,⟨(R u78 Z1548 78),Z5717,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2297 45),(R (R (R Z6921 u16 16) u70 70) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3433,(R Z7429 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R Z7590 u28 28),(R u1 Z37 1)⟩,⟨Z1019,(R Z5055 u124 124),Z1019,Z1019⟩,⟨Z1784,Z5970,Z1784,Z1784⟩,⟨(R u49 Z2532 49),(R (R (R Z7056 u16 16) u80 80) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4206,(R (R Z7696 u28 28) u64 64),(R u65 Z231 65)⟩,⟨Z1159,Z5372,Z1159,Z1159⟩,⟨(R Z1995 u70 70),(R (R Z6492 u64 64) u88 88),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2787,(R Z7253 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4703 u62 62) u126 126),(R Z7841 u64 64),(R u65 Z446 65)⟩,⟨Z1404,(R (R Z5563 u87 87) u124 124),Z1404,Z1404⟩,⟨Z2202,(R (R Z6819 u28 28) u88 88),Z2202,Z2202⟩,⟨(R u109 Z3145 109),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4881 u62 62) u126 126),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1584,(R Z5744 u124 124),Z1584,Z1584⟩,⟨(R u109 Z2322 109),(R Z6940 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3496,Z7455,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,Z7628,(R u1 Z91 1)⟩,⟨Z1067,Z5252,Z1067,Z1067⟩,⟨Z1850,(R Z6072 u70 70),Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z7116 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z309,(R Z4316 u87 87),(R Z7736 u28 28),Z309⟩,⟨(R Z1223 u56 56),(R Z5409 u124 124),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2050,Z6612,Z2050,Z2050⟩,⟨(R u120 Z2874 120),(R (R Z7303 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z512,(R Z4770 u87 87),Z512,Z512⟩,⟨Z1466,Z5656,Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z6851,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3258,(R (R Z7379 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4935 u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1611,Z5767,Z1611,Z1611⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6964 u70 70),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3569,(R Z7491 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z155,Z3860,(R (R Z7649 u28 28) u88 88),Z155⟩,⟨Z1103,Z5271,Z1103,Z1103⟩,⟨Z1886,(R (R Z6250 u16 16) u80 80),Z1886,Z1886⟩,⟨(R Z2653 u56 56),(R (R Z7177 u16 16) u80 80),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4420 u87 87),(R Z7761 u28 28),(R Z349 u87 87)⟩,⟨(R u26 Z1315 26),Z5494,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2080,(R Z6727 u70 70),Z2080,Z2080⟩,⟨(R u113 Z2937 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4811 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1503,(R (R Z5691 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u43 Z2244 43),(R Z6890 u70 70),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3337,(R Z7399 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z931 u90 90),(R Z4999 u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1652,(R (R Z5800 u62 62) u126 126),Z1652,Z1652⟩,⟨(R Z2483 u80 80),(R Z6987 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3620,(R Z7526 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R Z7569 u88 88),(R u65 Z24 65)⟩,⟨Z990,(R Z5033 u124 124),Z990,Z990⟩,⟨Z1768,(R (R Z5852 u62 62) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2519 113),(R Z7025 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z186,(R (R Z4044 u62 62) u126 126),(R Z7683 u88 88),Z186⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z5330 u87 87),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1960,Z6332,Z1960,Z1960⟩,⟨Z2731,(R Z7227 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z4626,Z7798,(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1389,(R Z5545 u87 87),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6779,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),(R (R Z7344 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4861,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,(R (R Z5723 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u45 Z2307 45),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3439,(R Z7434 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R (R Z7596 u28 28) u64 64),(R u1 Z41 1)⟩,⟨Z1030,(R (R Z5206 u62 62) u126 126),Z1030,Z1030⟩,⟨(R u107 Z1818 107),Z6010,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R (R Z7060 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4244 u124 124),Z7703,(R u65 Z239 65)⟩,⟨Z1164,(R (R Z5380 u62 62) u126 126),Z1164,Z1164⟩,⟨Z2020,Z6514,Z2020,Z2020⟩,⟨(R Z2810 u56 56),(R Z7271 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u26 Z462 26),(R (R (R Z4724 u62 62) u124 124) u126 126),(R Z7847 u64 64),(R u26 Z462 26)⟩,⟨Z1410,(R (R Z5569 u87 87) u124 124),Z1410,Z1410⟩,⟨Z2206,(R Z6825 u88 88),Z2206,Z2206⟩,⟨(R Z3153 u126 126),(R (R Z7364 u16 16) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z724,(R Z4895 u124 124),Z724,Z724⟩,⟨Z1588,(R Z5751 u124 124),Z1588,Z1588⟩,⟨(R u109 Z2326 109),(R (R Z6947 u70 70) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3505,(R Z7467 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R (R Z7633 u28 28) u88 88),(R u65 Z115 65)⟩,⟨(R Z1090 u87 87),Z5257,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1862,(R (R Z6100 u64 64) u70 70),Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R Z7132 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z320,(R (R Z4362 u62 62) u126 126),(R (R Z7747 u28 28) u64 64),Z320⟩,⟨(R u26 Z1255 26),(R Z5416 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2056,Z6684,Z2056,Z2056⟩,⟨(R u120 Z2883 120),(R (R Z7307 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u107 Z542 107),Z4777,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1487,(R (R Z5661 u62 62) u126 126),Z1487,Z1487⟩,⟨(R u107 Z2230 107),Z6858,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3263,(R (R Z7384 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4950 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1620 u87 87),(R (R Z5772 u62 62) u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6969 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3575,(R (R Z7502 u28 28) u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z161,Z3864,(R Z7654 u88 88),Z161⟩,⟨Z1107,(R (R Z5283 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1890,(R (R (R Z6255 u16 16) u28 28) u80 80),Z1890,Z1890⟩,⟨(R u120 Z2666 120),(R (R Z7182 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z353,Z4496,(R (R Z7765 u28 28) u64 64),Z353⟩,⟨(R u26 Z1325 26),(R (R Z5508 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2084,Z6743,Z2084,Z2084⟩,⟨(R u26 Z2962 26),(R (R Z7328 u16 16) u80 80),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z593,(R Z4821 u87 87),Z593,Z593⟩,⟨Z1513,(R Z5699 u124 124),Z1513,Z1513⟩,⟨(R u43 Z2248 43),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3373,(R Z7411 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z936,Z5006,Z936,Z936⟩,⟨(R (R Z1672 u80 80) u88 88),(R (R (R Z5814 u62 62) u124 124) u126 126),(R (R Z1672 u80 80) u88 88),(R (R Z1672 u80 80) u88 88)⟩,⟨(R u49 Z2490 49),(R (R Z6992 u28 28) u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3639,Z7532,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R Z7574 u88 88),(R u65 Z28 65)⟩,⟨Z996,(R (R Z5040 u62 62) u126 126),Z996,Z996⟩,⟨Z1774,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R (R Z7030 u64 64) u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z190,(R Z4112 u124 124),(R (R Z7687 u64 64) u88 88),Z190⟩,⟨Z1150,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1150,Z1150⟩,⟨Z1970,(R Z6348 u64 64),Z1970,Z1970⟩,⟨(R Z2759 u62 62),(R (R Z7237 u64 64) u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4644 u62 62) u126 126),(R Z7811 u64 64),(R (R Z404 u80 80) u88 88)⟩,⟨Z1393,(R Z5550 u87 87),Z1393,Z1393⟩,⟨Z2176,Z6789,Z2176,Z2176⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R Z7352 u16 16) u64 64) u80 80),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4867,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1576,(R (R Z5730 u62 62) u126 126),Z1576,Z1576⟩,⟨(R u45 Z2312 45),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3464,(R Z7443 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,Z7607,(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),(R Z5225 u87 87),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1833,(R (R (R Z6037 u16 16) u70 70) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4260 u87 87),Z7724,(R Z268 u14 14)⟩,⟨Z1203,Z5390,Z1203,Z1203⟩,⟨Z2035,(R Z6530 u64 64),Z2035,Z2035⟩,⟨(R u120 Z2819 120),(R (R Z7294 u16 16) u80 80),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u78 Z486 78),Z4734,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1445,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1445,Z1445⟩,⟨(R u43 Z2214 43),(R Z6838 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3235 u64 64),(R (R (R Z7369 u16 16) u64 64) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4923 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1592,Z5756,Z1592,Z1592⟩,⟨(R u45 Z2330 45),(R Z6954 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3521,(R Z7478 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R Z7640 u88 88),(R u65 Z125 65)⟩,⟨Z1095,Z5261,Z1095,Z1095⟩,⟨Z1870,Z6218,Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z7147,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,(R Z4376 u87 87),(R Z7752 u28 28),Z330⟩,⟨(R Z1301 u90 90),(R (R (R Z5429 u62 62) u87 87) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2064,(R Z6712 u64 64),Z2064,Z2064⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7312 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4785 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1493,Z5666,Z1493,Z1493⟩,⟨(R u107 Z2236 107),Z6872,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u120 Z3310 120),(R (R Z7388 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4969 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1624 u87 87),(R (R Z5777 u62 62) u126 126),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6973 u70 70) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3591,(R Z7510 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z173,Z3880,(R Z7661 u88 88),Z173⟩,⟨Z1111,(R (R Z5296 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u109 Z1918 109),(R (R Z6280 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R Z7190 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z359,Z4520,Z7774,Z359⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z5525 u87 87),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2088,(R (R Z6766 u16 16) u80 80),Z2088,Z2088⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R (R Z7332 u16 16) u80 80) u88 88),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z607,Z4838,Z607,Z607⟩,⟨Z1517,(R Z5706 u124 124),Z1517,Z1517⟩,⟨(R u43 Z2252 43),(R Z6910 u70 70),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3382,Z7419,Z3382,Z3382⟩⟩,⟨⟨Z959,Z5012,Z959,Z959⟩,⟨(R (R Z1677 u80 80) u88 88),(R (R Z5826 u62 62) u126 126),(R (R Z1677 u80 80) u88 88),(R (R Z1677 u80 80) u88 88)⟩,⟨(R u113 Z2506 113),(R (R Z6997 u28 28) u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3653,Z7549,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,Z7559,(R u1 Z8 1)⟩,⟨Z982,(R (R Z5019 u62 62) u126 126),Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5837 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7005 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z178,Z3885,(R Z7673 u88 88),Z178⟩,⟨Z1126,Z5306,Z1126,Z1126⟩,⟨(R u109 Z1936 109),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2713 113),Z7198,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z369,(R (R Z4582 u62 62) u126 126),Z7782,Z369⟩,⟨Z1371,(R Z5536 u87 87),Z1371,Z1371⟩,⟨Z2093,(R (R Z6772 u16 16) u80 80),Z2093,Z2093⟩,⟨(R u43 Z3005 43),(R (R (R Z7337 u16 16) u80 80) u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z615,Z4848,Z615,Z615⟩,⟨(R u26 Z1524 26),(R Z5714 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2275 107),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3403,(R Z7425 u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7583,(R u65 Z34 65)⟩,⟨Z1008,(R Z5048 u124 124),Z1008,Z1008⟩,⟨Z1780,(R (R Z5868 u62 62) u126 126),Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R (R Z7037 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4192,(R Z7692 u28 28),(R u1 Z195 1)⟩,⟨Z1155,Z5368,Z1155,Z1155⟩,⟨(R Z1992 u70 70),(R (R Z6456 u28 28) u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u120 Z2773 120),(R Z7248 u28 28),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4700 u124 124),(R Z7831 u64 64),(R u65 Z434 65)⟩,⟨Z1399,(R Z5558 u87 87),Z1399,Z1399⟩,⟨Z2197,Z6801,Z2197,Z2197⟩,⟨Z3105,(R (R (R Z7357 u16 16) u28 28) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z716 78),Z4876,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1581,(R Z5740 u124 124),Z1581,Z1581⟩,⟨(R u109 Z2317 109),(R (R Z6936 u28 28) u70 70),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3491,(R Z7450 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R Z7622 u64 64),(R u65 Z70 65)⟩,⟨Z1045,(R Z5234 u87 87),Z1045,Z1045⟩,⟨Z1843,(R Z6058 u70 70),Z1843,Z1843⟩,⟨(R u49 Z2576 49),Z7102,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z273 u14 14),Z4296,(R Z7732 u64 64),(R Z273 u14 14)⟩,⟨Z1212,(R (R Z5401 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2047,(R Z6562 u28 28),Z2047,Z2047⟩,⟨(R u120 Z2869 120),(R (R Z7300 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z500,(R Z4748 u124 124),Z500,Z500⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5585 u87 87) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2223 43),(R (R Z6847 u28 28) u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3244,(R (R Z7375 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R Z772 u80 80),Z4931,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1605,Z5763,Z1605,Z1605⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6960 u70 70),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3547,(R Z7487 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z139,Z3854,(R (R Z7645 u28 28) u88 88),Z139⟩,⟨Z1100,Z5267,Z1100,Z1100⟩,⟨Z1879,(R (R Z6242 u16 16) u80 80),Z1879,Z1879⟩,⟨Z2648,(R (R Z7173 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨Z344,(R (R (R Z4414 u62 62) u87 87) u126 126),(R Z7757 u28 28),Z344⟩,⟨(R u26 Z1312 26),(R (R Z5479 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2077,(R (R Z6721 u28 28) u70 70),Z2077,Z2077⟩,⟨(R u113 Z2924 113),(R (R Z7318 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z565,Z4798,Z565,Z565⟩,⟨Z1499,Z5682,Z1499,Z1499⟩,⟨(R u107 Z2241 107),(R Z6882 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,(R (R Z7395 u16 16) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z921,Z4991,Z921,Z921⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5787 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6980 u70 70) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3617,(R Z7521 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R Z7566 u64 64),(R u65 Z21 65)⟩,⟨Z986,Z5028,Z986,Z986⟩,⟨Z1754,(R (R Z5845 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R Z7020 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z4004,(R Z7678 u88 88),Z182⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z5325 u62 62) u126 126),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z1955,(R Z6312 u28 28),Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z7209,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4612 u124 124),(R Z7793 u64 64),(R Z378 u16 16)⟩,⟨(R Z1385 u28 28),(R Z5541 u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6776 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),(R (R (R Z7341 u16 16) u80 80) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4854,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u78 Z1553 78),Z5719,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2299 45),(R (R (R (R Z6922 u16 16) u28 28) u70 70) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3434,(R Z7430 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R Z7592 u28 28),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5056 u62 62) u126 126),Z1023,Z1023⟩,⟨(R u43 Z1789 43),Z5972,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R (R Z7057 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4208,Z7697,(R u65 Z232 65)⟩,⟨Z1160,Z5373,Z1160,Z1160⟩,⟨Z1996,(R Z6494 u28 28),Z1996,Z1996⟩,⟨Z2804,(R Z7255 u28 28),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4704 u62 62) u126 126),(R Z7842 u64 64),(R u65 Z449 65)⟩,⟨Z1407,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1407,Z1407⟩,⟨Z2203,(R Z6820 u88 88),Z2203,Z2203⟩,⟨(R u109 Z3147 109),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4886 u124 124),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1585,(R (R Z5745 u62 62) u126 126),Z1585,Z1585⟩,⟨(R u109 Z2323 109),(R Z6942 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3498,Z7457,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3795,(R Z7629 u64 64),(R u1 Z92 1)⟩,⟨Z1076,Z5253,Z1076,Z1076⟩,⟨Z1853,(R Z6076 u70 70),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z310,Z4340,(R Z7739 u28 28),Z310⟩,⟨(R Z1224 u56 56),(R (R Z5410 u62 62) u126 126),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2051,(R Z6628 u64 64),Z2051,Z2051⟩,⟨(R u120 Z2877 120),(R (R Z7304 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4772,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1467,Z5657,Z1467,Z1467⟩,⟨(R u107 Z2227 107),Z6853,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3260,(R (R Z7381 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z776,Z4936,Z776,Z776⟩,⟨Z1614,Z5768,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6965 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3570,Z7499,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z158,Z3861,(R (R Z7650 u28 28) u88 88),Z158⟩,⟨Z1104,Z5272,Z1104,Z1104⟩,⟨Z1887,(R (R Z6252 u16 16) u80 80),Z1887,Z1887⟩,⟨(R Z2654 u56 56),(R (R (R Z7178 u16 16) u28 28) u80 80),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z350 u87 87),Z4480,(R (R Z7762 u28 28) u64 64),(R Z350 u87 87)⟩,⟨(R u26 Z1316 26),(R (R Z5497 u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u120 Z2081 120),(R Z6729 u70 70),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2942,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z589 u28 28),(R Z4814 u87 87),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1506,Z5693,Z1506,Z1506⟩,⟨(R u43 Z2245 43),(R (R Z6891 u28 28) u70 70),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3339,(R Z7401 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z932,(R (R Z5000 u62 62) u126 126),Z932,Z932⟩,⟨Z1655,Z5802,Z1655,Z1655⟩,⟨(R Z2484 u80 80),(R Z6988 u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3632,(R Z7528 u28 28),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7571 u88 88),(R u65 Z25 65)⟩,⟨Z992,(R (R Z5034 u62 62) u126 126),Z992,Z992⟩,⟨Z1769,(R Z5854 u124 124),Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z187,Z4048,(R (R Z7684 u64 64) u88 88),Z187⟩,⟨(R Z1146 u70 70),(R Z5331 u87 87),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1962,Z6334,Z1962,Z1962⟩,⟨Z2734,(R (R Z7228 u28 28) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4628,Z7803,(R (R Z401 u70 70) u80 80)⟩,⟨Z1390,(R Z5546 u87 87),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6781 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3047 u124 124),(R (R Z7345 u16 16) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4863,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,Z5725,Z1573,Z1573⟩,⟨(R u45 Z2309 45),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3460,Z7435,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,Z7599,(R u1 Z42 1)⟩,⟨Z1031,(R (R Z5220 u62 62) u126 126),Z1031,Z1031⟩,⟨(R u107 Z1819 107),Z6012,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4246 u62 62) u126 126),(R Z7704 u64 64),(R Z244 u70 70)⟩,⟨Z1166,Z5385,Z1166,Z1166⟩,⟨Z2021,Z6516,Z2021,Z2021⟩,⟨(R u120 Z2815 120),Z7278,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4728 u124 124),(R Z7848 u64 64),(R u26 Z473 26)⟩,⟨Z1411,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1411,Z1411⟩,⟨(R u43 Z2211 43),(R (R Z6828 u64 64) u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3211,(R (R Z7365 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z741,(R (R Z4896 u62 62) u126 126),Z741,Z741⟩,⟨Z1589,(R (R Z5752 u62 62) u126 126),Z1589,Z1589⟩,⟨(R u109 Z2327 109),(R Z6948 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3506,(R Z7473 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R Z7634 u88 88),(R u65 Z116 65)⟩,⟨(R Z1091 u87 87),Z5258,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1863,(R (R Z6170 u16 16) u80 80),Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R Z7133 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z321,(R (R Z4363 u62 62) u126 126),(R Z7748 u28 28),Z321⟩,⟨(R u26 Z1258 26),(R (R Z5417 u62 62) u126 126),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2058,Z6694,Z2058,Z2058⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R (R Z7308 u16 16) u80 80) u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u107 Z545 107),Z4779,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1488,Z5662,Z1488,Z1488⟩,⟨(R u107 Z2232 107),(R Z6862 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u120 Z3298 120),(R (R Z7385 u16 16) u80 80),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4951,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1621,Z5773,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6970 u64 64) u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3578,(R Z7503 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z164,Z3866,(R Z7655 u88 88),Z164⟩,⟨Z1108,Z5285,Z1108,Z1108⟩,⟨(R u45 Z1892 45),(R (R (R Z6256 u16 16) u28 28) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2667 120),(R (R Z7184 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z354,(R (R Z4506 u62 62) u126 126),(R Z7766 u28 28),Z354⟩,⟨(R u26 Z1326 26),(R Z5521 u87 87),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u120 Z2085 120),(R Z6763 u64 64),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7329 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z594,(R (R Z4823 u87 87) u124 124),Z594,Z594⟩,⟨Z1514,(R (R Z5700 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u43 Z2249 43),(R Z6902 u70 70),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3375,(R Z7413 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z941,Z5007,Z941,Z941⟩,⟨(R Z1673 u88 88),(R (R Z5816 u62 62) u126 126),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u49 Z2491 49),(R (R Z6994 u28 28) u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3641,Z7534,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3712,(R Z7576 u88 88),(R u65 Z29 65)⟩,⟨Z999,Z5042,Z999,Z999⟩,⟨Z1775,(R Z5861 u124 124),Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R Z7032 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z191,(R (R Z4114 u62 62) u126 126),(R Z7688 u28 28),Z191⟩,⟨Z1151,(R Z5339 u87 87),Z1151,Z1151⟩,⟨Z1980,(R Z6364 u28 28),Z1980,Z1980⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7238 u28 28),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),(R (R Z4668 u62 62) u126 126),(R Z7816 u64 64),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1394,(R Z5553 u87 87),Z1394,Z1394⟩,⟨Z2177,(R Z6792 u64 64),Z2177,Z2177⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z7353 u16 16) u28 28) u80 80),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4868,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1577,Z5732,Z1577,Z1577⟩,⟨(R u109 Z2313 109),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3465,(R Z7444 u28 28),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R Z7611 u64 64),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),(R Z5227 u87 87),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1837,(R (R (R Z6040 u16 16) u70 70) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R (R Z7066 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4266,Z7725,(R Z269 u14 14)⟩,⟨Z1204,Z5392,Z1204,Z1204⟩,⟨Z2038,(R Z6532 u64 64),Z2038,Z2038⟩,⟨(R u120 Z2821 120),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z489,(R Z4737 u87 87),Z489,Z489⟩,⟨Z1447,(R Z5576 u87 87),Z1447,Z1447⟩,⟨(R u43 Z2217 43),(R Z6841 u28 28),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z3236 u64 64),(R (R Z7370 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4925,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1599,(R Z5758 u124 124),Z1599,Z1599⟩,⟨(R u45 Z2331 45),(R Z6956 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3524,(R Z7482 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R Z7641 u88 88),(R u65 Z126 65)⟩,⟨Z1096,Z5262,Z1096,Z1096⟩,⟨Z1873,Z6227,Z1873,Z1873⟩,⟨Z2626,Z7148,Z2626,Z2626⟩⟩,⟨⟨Z331,(R Z4386 u87 87),(R (R Z7753 u28 28) u64 64),Z331⟩,⟨(R Z1302 u90 90),Z5448,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2067,(R (R (R Z6715 u16 16) u70 70) u80 80),Z2067,Z2067⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7313 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4789,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1494,(R Z5669 u124 124),Z1494,Z1494⟩,⟨(R u107 Z2237 107),(R Z6873 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7390 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4971 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1625,Z5778,Z1625,Z1625⟩,⟨Z2435,(R (R Z6975 u70 70) u88 88),Z2435,Z2435⟩,⟨Z3613,(R (R Z7511 u64 64) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z174,Z3881,(R (R Z7666 u64 64) u88 88),Z174⟩,⟨Z1112,Z5297,Z1112,Z1112⟩,⟨(R u109 Z1924 109),(R (R Z6286 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),Z7191,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,Z4532,Z7776,Z360⟩,⟨(R (R u26 Z1331 26) u28 28),(R Z5527 u87 87),(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R u120 Z2089 120),(R (R (R Z6767 u16 16) u80 80) u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R (R (R Z7333 u16 16) u28 28) u80 80) u88 88),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z611,Z4842,Z611,Z611⟩,⟨Z1518,(R (R Z5707 u62 62) u126 126),Z1518,Z1518⟩,⟨(R u107 Z2269 107),(R Z6911 u70 70),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3384,Z7421,Z3384,Z3384⟩⟩,⟨⟨Z960,Z5013,Z960,Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5829 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z6998 u28 28) u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3654,(R Z7551 u64 64),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R Z7560 u64 64),(R u1 Z18 1)⟩,⟨(R Z983 u87 87),Z5020,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1731,Z5838,Z1731,Z1731⟩,⟨(R u113 Z2512 113),(R (R Z7008 u64 64) u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z179,Z3886,(R Z7674 u88 88),Z179⟩,⟨Z1128,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1128,Z1128⟩,⟨Z1939,(R Z6302 u88 88),Z1939,Z1939⟩,⟨(R u113 Z2714 113),Z7200,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z372,(R (R Z4584 u62 62) u126 126),(R Z7786 u64 64),Z372⟩,⟨(R Z1381 u28 28),(R Z5537 u87 87),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u120 Z2094 120),(R (R Z6773 u16 16) u80 80),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u43 Z3009 43),(R (R (R Z7338 u16 16) u80 80) u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z616 u80 80),Z4850,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u26 Z1530 26),(R (R Z5715 u62 62) u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2277 107),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3417,(R Z7426 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3721,Z7584,Z35⟩,⟨Z1017,(R (R Z5049 u62 62) u126 126),Z1017,Z1017⟩,⟨Z1781,(R (R (R Z5872 u62 62) u124 124) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z200 1),Z4196,(R Z7693 u28 28),(R u1 Z200 1)⟩,⟨Z1156,(R Z5370 u124 124),Z1156,Z1156⟩,⟨(R Z1993 u70 70),(R Z6464 u88 88),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u120 Z2776 120),(R Z7250 u28 28),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4701 u62 62) u126 126),(R Z7832 u64 64),(R u65 Z437 65)⟩,⟨Z1400,(R Z5559 u87 87),Z1400,Z1400⟩,⟨Z2200,(R Z6805 u64 64),Z2200,Z2200⟩,⟨(R u45 Z3121 45),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4878,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1582,(R (R Z5741 u62 62) u126 126),Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R Z6937 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3493,(R Z7451 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,Z7625,(R u65 Z71 65)⟩,⟨Z1046,Z5247,Z1046,Z1046⟩,⟨Z1847,(R (R Z6062 u28 28) u70 70),Z1847,Z1847⟩,⟨(R u49 Z2577 49),(R (R Z7108 u28 28) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z300,(R (R Z4308 u62 62) u126 126),(R Z7734 u28 28),Z300⟩,⟨Z1215,Z5403,Z1215,Z1215⟩,⟨Z2048,(R Z6564 u28 28),Z2048,Z2048⟩,⟨(R u120 Z2871 120),(R (R Z7301 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4749 u62 62) u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R (R Z5586 u62 62) u87 87) u126 126),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2224 43),Z6849,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3246,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z773 u80 80),Z4932,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1608,(R Z5765 u124 124),Z1608,Z1608⟩,⟨(R u109 Z2360 109),(R (R Z6961 u28 28) u70 70),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3563,(R Z7488 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R (R Z7647 u28 28) u88 88),Z141⟩,⟨Z1101,Z5269,Z1101,Z1101⟩,⟨Z1884,(R (R (R Z6246 u16 16) u80 80) u88 88),Z1884,Z1884⟩,⟨(R Z2650 u56 56),(R (R Z7175 u16 16) u80 80),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R Z347 u87 87),(R (R (R Z4415 u62 62) u87 87) u126 126),(R (R Z7758 u28 28) u64 64),(R Z347 u87 87)⟩,⟨(R u26 Z1313 26),(R (R Z5486 u62 62) u126 126),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u120 Z2078 120),(R Z6722 u70 70),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u113 Z2928 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4799 u87 87),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1500,(R (R Z5685 u62 62) u126 126),Z1500,Z1500⟩,⟨Z2242,(R Z6883 u64 64),Z2242,Z2242⟩,⟨Z3325,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z922,Z4992,Z922,Z922⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5788 u62 62) u126 126),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z6981 u64 64) u70 70) u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3618,(R Z7524 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R Z7567 u88 88),(R u65 Z22 65)⟩,⟨(R Z988 u87 87),Z5029,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1755,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z184,Z4012,(R Z7680 u88 88),Z184⟩,⟨(R Z1143 u88 88),(R Z5328 u87 87),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1956,Z6320,Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R Z7217 u28 28),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4616 u62 62) u126 126),(R Z7796 u64 64),(R Z379 u16 16)⟩,⟨Z1387,(R Z5543 u87 87),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6777 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),(R (R (R (R Z7342 u16 16) u64 64) u80 80) u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4857 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u78 Z1559 78),Z5720,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2300 45),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3436,(R Z7432 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R Z7593 u28 28),(R u1 Z39 1)⟩,⟨Z1024,Z5203,Z1024,Z1024⟩,⟨Z1807,(R Z5984 u88 88),Z1807,Z1807⟩,⟨(R u113 Z2550 113),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4224,Z7698,(R u65 Z233 65)⟩,⟨Z1161,Z5374,Z1161,Z1161⟩,⟨Z2017,(R Z6496 u28 28),Z2017,Z2017⟩,⟨Z2807,(R (R Z7256 u28 28) u64 64),Z2807,Z2807⟩⟩,⟨⟨Z455,Z4708,(R Z7845 u64 64),Z455⟩,⟨Z1408,(R Z5565 u87 87),Z1408,Z1408⟩,⟨Z2204,(R Z6823 u88 88),Z2204,Z2204⟩,⟨(R u109 Z3150 109),(R (R Z7362 u16 16) u80 80),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z4887 u62 62) u126 126),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1586,Z5746,Z1586,Z1586⟩,⟨(R u109 Z2324 109),(R Z6944 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3500,Z7459,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,Z7630,(R u1 Z100 1)⟩,⟨Z1077,(R Z5255 u124 124),Z1077,Z1077⟩,⟨Z1856,(R Z6084 u70 70),Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z7125,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z314,(R Z4360 u124 124),(R (R Z7740 u28 28) u64 64),Z314⟩,⟨(R Z1227 u56 56),Z5411,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2053,Z6646,Z2053,Z2053⟩,⟨(R u120 Z2878 120),(R (R Z7305 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4773,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,Z5658,Z1477,Z1477⟩,⟨(R u107 Z2228 107),(R Z6855 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3261,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4938 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1617,Z5769,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6966 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3572,(R Z7500 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z159,Z3862,(R (R (R Z7651 u28 28) u64 64) u88 88),Z159⟩,⟨Z1105,(R (R Z5275 u62 62) u126 126),Z1105,Z1105⟩,⟨Z1888,(R (R (R Z6253 u16 16) u28 28) u80 80),Z1888,Z1888⟩,⟨(R u120 Z2660 120),(R (R Z7179 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z351 u87 87),Z4484,(R Z7763 u28 28),(R Z351 u87 87)⟩,⟨(R u26 Z1317 26),(R (R Z5501 u62 62) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2082,(R (R Z6730 u64 64) u70 70),Z2082,Z2082⟩,⟨Z2946,(R (R Z7323 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4815 u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1507,(R (R Z5696 u62 62) u126 126),Z1507,Z1507⟩,⟨(R u43 Z2246 43),(R Z6893 u70 70),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3357,Z7406,Z3357,Z3357⟩⟩,⟨⟨(R Z933 u90 90),Z5001,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1658,(R (R Z5805 u62 62) u126 126),Z1658,Z1658⟩,⟨(R Z2485 u80 80),(R Z6989 u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3633,(R Z7529 u28 28),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R Z7572 u88 88),(R u65 Z26 65)⟩,⟨Z993,Z5035,Z993,Z993⟩,⟨Z1771,(R (R Z5855 u62 62) u126 126),Z1771,Z1771⟩,⟨Z2522,(R Z7028 u70 70),Z2522,Z2522⟩⟩,⟨⟨Z188,Z4056,(R Z7685 u88 88),Z188⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z5335 u87 87),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z1964,Z6338,Z1964,Z1964⟩,⟨(R (R Z2756 u56 56) u62 62),(R Z7234 u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4632,Z7806,(R (R Z402 u70 70) u88 88)⟩,⟨Z1391,(R (R Z5548 u87 87) u124 124),Z1391,Z1391⟩,⟨Z2155,(R Z6783 u28 28),Z2155,Z2155⟩,⟨Z3054,(R (R Z7347 u16 16) u80 80),Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4865 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1574,Z5726,Z1574,Z1574⟩,⟨(R u45 Z2310 45),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3462,Z7440,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,Z7601,(R u1 Z43 1)⟩,⟨Z1035,(R Z5223 u87 87),Z1035,Z1035⟩,⟨(R u107 Z1827 107),(R Z6025 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R (R Z7063 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z251,(R (R Z4248 u62 62) u126 126),(R Z7711 u64 64),Z251⟩,⟨Z1167,(R (R Z5388 u62 62) u126 126),Z1167,Z1167⟩,⟨Z2022,Z6518,Z2022,Z2022⟩,⟨(R u120 Z2816 120),(R Z7289 u64 64),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4730 u62 62) u126 126),(R Z7851 u64 64),(R u26 Z475 26)⟩,⟨Z1412,(R Z5572 u87 87),Z1412,Z1412⟩,⟨(R u43 Z2212 43),Z6830,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3232 u64 64),(R (R Z7366 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4901 u62 62) u124 124) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1590,Z5754,Z1590,Z1590⟩,⟨(R u109 Z2328 109),(R (R Z6949 u28 28) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3517,Z7474,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R Z7638 u88 88),(R u65 Z117 65)⟩,⟨Z1093,Z5259,Z1093,Z1093⟩,⟨Z1866,(R (R Z6172 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2614 113),(R (R Z7136 u28 28) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z323,(R (R Z4364 u62 62) u126 126),(R Z7749 u28 28),Z323⟩,⟨Z1292,(R Z5426 u87 87),Z1292,Z1292⟩,⟨Z2060,(R Z6708 u64 64),Z2060,Z2060⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4782 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1489,Z5663,Z1489,Z1489⟩,⟨(R u107 Z2233 107),(R Z6868 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u120 Z3299 120),(R (R Z7386 u16 16) u80 80),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4964 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1622 u87 87),Z5774,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6971 u70 70) u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3579,(R Z7507 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z165,Z3868,(R Z7656 u88 88),Z165⟩,⟨Z1109,(R (R Z5290 u62 62) u126 126),Z1109,Z1109⟩,⟨(R u45 Z1904 45),(R (R Z6264 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2673 120),(R (R Z7186 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z356,(R (R Z4508 u62 62) u126 126),(R (R Z7767 u28 28) u64 64),Z356⟩,⟨(R u26 Z1327 26),(R Z5522 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2086,(R (R Z6764 u16 16) u80 80),Z2086,Z2086⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R Z7330 u16 16) u80 80),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z605,(R (R (R Z4824 u62 62) u87 87) u126 126),Z605,Z605⟩,⟨Z1515,Z5701,Z1515,Z1515⟩,⟨(R u43 Z2250 43),(R (R Z6905 u70 70) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3378,Z7414,Z3378,Z3378⟩⟩,⟨⟨Z957,(R Z5009 u124 124),Z957,Z957⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5820 u124 124),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2495 49),(R (R Z6995 u28 28) u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3645,(R Z7545 u64 64),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3713,(R (R Z7577 u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z1001,(R Z5044 u124 124),Z1001,Z1001⟩,⟨Z1776,(R (R Z5862 u62 62) u126 126),Z1776,Z1776⟩,⟨(R u49 Z2526 49),(R (R Z7033 u64 64) u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z192,(R (R Z4116 u62 62) u126 126),(R Z7689 u28 28),Z192⟩,⟨Z1152,Z5352,Z1152,Z1152⟩,⟨Z1981,(R Z6400 u64 64),Z1981,Z1981⟩,⟨(R u120 Z2763 120),Z7239,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z406,(R Z4684 u124 124),(R Z7817 u64 64),Z406⟩,⟨Z1395,(R Z5554 u87 87),Z1395,Z1395⟩,⟨Z2178,(R Z6794 u88 88),Z2178,Z2178⟩,⟨(R Z3076 u28 28),(R (R (R Z7354 u16 16) u28 28) u80 80),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4873 u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,(R Z5735 u124 124),Z1578,Z1578⟩,⟨(R u109 Z2314 109),(R Z6933 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3467,(R Z7447 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,Z7613,(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),(R Z5229 u87 87),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1838,(R Z6042 u70 70),Z1838,Z1838⟩,⟨(R u113 Z2558 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z270,Z4268,(R Z7726 u64 64),Z270⟩,⟨Z1206,(R (R Z5395 u62 62) u126 126),Z1206,Z1206⟩,⟨Z2043,(R Z6552 u28 28),Z2043,Z2043⟩,⟨(R Z2839 u87 87),(R (R Z7296 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z492 78),Z4739,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1456,(R (R Z5578 u87 87) u124 124),Z1456,Z1456⟩,⟨(R u43 Z2218 43),(R Z6842 u28 28),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3237,(R (R Z7371 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨Z750,Z4927,Z750,Z750⟩,⟨Z1601,(R (R Z5759 u62 62) u126 126),Z1601,Z1601⟩,⟨(R u45 Z2334 45),(R Z6957 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3525,Z7484,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R (R Z7642 u64 64) u88 88),(R u65 Z127 65)⟩,⟨Z1097,Z5263,Z1097,Z1097⟩,⟨Z1875,(R Z6232 u64 64),Z1875,Z1875⟩,⟨Z2628,(R Z7162 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z333,(R Z4392 u87 87),(R Z7754 u28 28),Z333⟩,⟨(R Z1304 u90 90),(R (R Z5452 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2072 u56 56),(R Z6716 u70 70),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2893,(R (R Z7314 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z556 107),Z4791,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1496,(R (R Z5670 u62 62) u126 126),Z1496,Z1496⟩,⟨(R u107 Z2238 107),Z6876,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3317,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z883,(R Z4972 u87 87),Z883,Z883⟩,⟨Z1627,(R Z5780 u124 124),Z1627,Z1627⟩,⟨(R Z2456 u64 64),(R (R Z6976 u70 70) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3614,Z7513,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z175,Z3882,(R Z7668 u88 88),Z175⟩,⟨Z1113,(R (R Z5301 u62 62) u126 126),Z1113,Z1113⟩,⟨(R u109 Z1925 109),(R (R Z6288 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R Z7192 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z363,Z4536,Z7777,Z363⟩,⟨(R u26 Z1332 26),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨Z2090,(R (R Z6768 u16 16) u80 80),Z2090,Z2090⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z7334 u16 16) u80 80) u88 88),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4843,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1519,Z5709,Z1519,Z1519⟩,⟨(R u107 Z2270 107),(R Z6913 u70 70),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3392,(R Z7422 u64 64),Z3392,Z3392⟩⟩,⟨⟨Z970,Z5014,Z970,Z970⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5830 u62 62) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6999 u28 28) u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3656,Z7554,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34139 ok34139)
