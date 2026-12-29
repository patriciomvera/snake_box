import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s13450 : Store4 := (N (N (N (N (L 3589 33325631 32408720081 7472303592996904) (L 21243958406 15187877449 34021432029 8458432386473032) (L 14103629349 108187 214357 12942115361804) (L 90673 119401 28502960186 12942926962724)) (N (L 39129733 50691773 34022484709 8953896059334700) (L 77461 109141 203659 15972885909516) (L 46486181 115297 200045 31712139276) (L 32262677160 28628523 33885845616 12942928535594)) (N (L 43851399 102985 66973427 33878505556) (L 49100427 111255 202021 108220) (L 31455795371 124651 215421 16792824113172) (L 98985 34019330733 33327476766 8317004481071152)) (N (L 44898955 28609037 32831091 8740317803096122) (L 10280714513697284 65389273 220469 26342361096) (L 23801976461 64342725 25008567336 44646442) (L 8809037429298330 15195757161 8741138678726686 51476548))) (N (N (L 71301 17062196767 16593130201264 8458428091505704) (L 47000211 29672017 17419646130364 8953903038656608) (L 6587435529 8811378329097370 207763 12942920671244) (L 10703754299201576 16267907625 33871689786 23933772836)) (N (L 43326085 50690737 17350658483428 33334816826) (L 82569 8600134121530564 197903 15346766466084) (L 31317117577 30255981217 218023 42018836) (L 63534259 62772907 34157427836 8315766725174314)) (N (L 18147312929796 31325523653 25854794590312 33881651296) (L 10069198377858070 8670640303869078 202023 18826139656) (L 88621 27576901 211867 31714236436) (L 8471209515 122479 7471889933956126 31721576496)) (N (L 44906123 32132931215 66451187 8952248670928954) (L 15691170269828 127705 210235 6202638773266444) (L 25412589197 29151847 88108 13080633310258) (L 34006726317 15195230801 23129511976 62486638))) (N (N (L 75403 34276212383 8813030826419378 8741140020903976) (L 55913107 32405562057 130687 15346759126024) (L 23800925861 49759 218465 12943189107724) (L 10703754299201576 33483510501 30115151936 31718430756)) (N (L 51726981 100933 17350658476244 32262643776) (L 79387 8600133718083732 215325 58542116) (L 61166217 15491735330976 214393 6204151675507732) (L 13388309 29678125 7892865451577374 8317003675764778)) (N (L 52761223 31329718981 25854794059864 34156379256) (L 7824008820894862 25473609 199979 6203737748031496) (L 6051088909 26511909 22590017566 25276006436) (L 25416263339 34288819943 8738939655454750 16243076159538)) (N (L 37033092 7825252091006094 66975467 8953897938382906) (L 44125830 114397 211265 11291505739788) (L 23801973389 64869095 98368 16793095694398) (L 17343127581868 12955629021876272 32256352296 32800565316))) (N (N (L 18092549 17480567059614 32827989 25814925356) (L 77459 43603 17557085600958 15346760174604) (L 23800925833 115423 199017 49354764) (L 32397157033 8741766846058664 34141699136 23934297126)) (N (L 10231303 54366919 65143 30117249096) (L 41760403 111315 213279 58548272) (L 20492642702858 120549 199555 23661142036) (L 41369494548 34019333805 26885001246 8315767530480688)) (N (L 11278859 8177645701663880 65393369 7895068232945722) (L 30249665183 56994505 201009 8174887233413128) (L 14642600485 61196965 32253730846 25276530726) (L 6697975103968410 16524813913294 7895889108576286 31185227826)) (N (L 45161092 21274185 51035567220 8459668263321664) (L 60378758 113307 220481 42014732) (L 8316454742348964 62770887 127096 6203878945082404) (L 17071675 32409246385 7471891276133416 32811051116)))) (N (N (N (L 5637 17062723103 32408720049 7894516061208616) (L 27686409350 15192072783 34021431997 8459669337063496) (L 6587436553 128715 218453 6907838048785420) (L 15179471401 16270021193 30113579066 8174890991509540)) (N (L 43324037 25954187953 34022484693 25818595386) (L 82583 15725791765 198921 58529804) (L 23800924809 24202299617360 197999 32785885196) (L 91699 29152811 34154282096 6908254392180778)) (N (L 52240007 10890807817 66973415 34146942036) (L 74462228 108231 207141 114364) (L 31452124810 32542149860 219517 49358868) (L 65372841 17349582640356 33864349726 27963465776)) (N (L 53287563 22829382800452 32831035 8459667458015290) (L 30781295237 115417 210231 31711090696) (L 25412589221 64342693 25813876776 16241460828208) (L 8809174868251802 15195757105 8742238190362654 54622288))) (N (N (L 75397 33324575 64349875 7895890450753576) (L 47001235 15192072777 17419646122172 8953905186140272) (L 14105727525 59095765 211297 6908250365648908) (L 20905766180904 6489413298765219880 34140126266 16243072489508)) (N (L 51714693 50690721 17350658483412 33871689786) (L 111265 7755433910044820 206095 15348108648484) (L 46486153 15491736383696 203659 12941312149524) (L 63530642 65918635 22590017566 23935345706)) (N (L 9293627404848132 28104298121 25854794590296 34150087776) (L 7821947101064334 111193 207143 19899885576) (L 6588487205 27576869 213375 32787982356) (L 11056284949046298 17075330639 8879264827995166 32795322416)) (N (L 53302923 27836386959 66451179 8882979437862970) (L 30645766788 63051 212283 12939162560524) (L 31859235499 27577895 25009615916 46743602) (L 34007775917 15195230769 8737566608087080 64059508))) (N (N (L 19632032900 34275686047 125557 8881877510307880) (L 55913093 30119664840 13449173917023294 15348101308424) (L 44388005 48719 220075 8315762698642444) (L 25950509737 33483510473 32262643776 32792176676)) (N (L 69127 30791797381 126583 33336389696) (L 15899 61017 218397 15348109172774) (L 8174891678910600 54887 215971 8315214016566292) (L 30696997 6561611630829422636 8737290388000798 8601227433662506)) (N (L 52777609 31325522569 65400565 34157427836) (L 7824008685366414 31769177 203051 8174062599686152) (L 14641550885 62247653 80926 13078754262052) (L 25416259227 32409243343 8879677144858654 16792831977522)) (N (L 23122482308 8389164252632206 66975419 8954172816291898) (L 60379303 113363 213313 11703822603276) (L 25412586125 61198023 108628 49889342) (L 33872508076 12955629020815408 33330098216 31193092176))) (N (N (L 9705989 98881 34022484723 8458016311513132) (L 81559 109267 17557083503806 14526153000972) (L 31319216807 114383 202089 26343409676) (L 25816291496 8742248285573288 33341632596 49368102)) (N (L 37556871 52792967 65400563 30120394836) (L 41760395 114393 218399 55403570) (L 25144153739 124645 201607 12943191204884) (L 41369487380 34020383461 28495620126 23936918576)) (N (L 11279883 40523 17144231350488 8458018190561338) (L 59081377 65385173 203057 8315624722817032) (L 14642600461 64346853 33864349726 43597862) (L 8809175004832938 17487022118094 8458839066191902 31722100786)) (N (L 18564731638790 25469519 51035567212 8952249476235328) (L 86569 128735 222127 12941310052364) (L 8316454742348940 62770855 129148 8174203796737060) (L 8740697631 32409244369 7894103744345128 8740697631)))) (N (N (N (L 5639 16545311 16593399697584 8950047231737896) (L 27690344074 25469513 34021423805 8459670142369870) (L 14105727527 104091 221525 8596687921632268) (L 15183667753 16270021161 32261070906 23665336356)) (N (L 51712645 50691761 33484557013 28502960186) (L 77449 11970669802988564 201993 55388180) (L 44386953 47270116440 209263 49355790) (L 30259 62773995 33887942776 8597104265027626)) (N (L 43855495 14112033289 17488097961190 32271032416) (L 74462220 126663 208165 61980268) (L 16105367230090 117349 221565 25540197396) (L 127681 16524545476780 34132786206 8319478382252080)) (N (L 44899979 106063 33355323 8741142436823098) (L 23129574020 65385161 214327 32784836616) (L 23264578189 60132005 30108860456 46219312) (L 25953662637 15195755057 8882975679766558 60913768))) (N (N (L 71303 25954186911 64874163 8740315387177000) (L 76309 30253883081 17419644025020 8954181137791096) (L 14103628297 66437853 213345 8597100238495756) (L 20905770115628 6489131342348980264 26893914176 16792828307492)) (N (L 43330181 50684577 17075377129684 28504533056) (L 111241 8600134121530516 211229 15972892200996) (L 61170345 15491736383648 211321 22050523156) (L 32529540754 61707947 6555859302240286 16243074062378)) (N (L 18151616025094 31327621829 13237654830239832 33885845616) (L 7824008820896918 25473621 208167 42012680) (L 6588487181 28625477 215423 11704364717092) (L 25685227187 12885191691914318 8949633572697118 13081980206130)) (N (L 23053 32132402831 66451131 8953348182564922) (L 30646815364 63003 219451 8313701114325004) (L 31855040141 29150759 32257400876 32798490740) (L 25819444396 15195218481 25813876776 32798992446))) (N (N (L 3412485 25819968670 32830069 8883526777761832) (L 28493292676 32271082190 13449173378055230 15972884860936) (L 22726658697 65119 221537 23927481356) (L 32392960681 8742248285587624 33336389696 8174891259944998)) (N (L 3936775 30654171780 33354359 33873262656) (L 30235 45591 220445 15972895346736) (L 20486200251914 24342023425124 217465 22855832596) (L 30696981 34020383467 25005945886 31720003626)) (N (L 13766479907972 31327621769 65400553 7894518477127738) (L 50676383 31765065 208171 6203875186985992) (L 14641550861 64344805 25005945886 16239850215460) (L 33738290859 34288819919 8950045889560606 49374258)) (N (L 45161098 8389164252630158 65918651 8740318608402496) (L 30914203270 113355 217409 12116139466764) (L 31855037069 61197991 114784 61948012) (L 33873296044 32409246441 33866971176 31736256616))) (N (N (L 18106885 42966744112 33484564181 8739491290320940) (L 77447 124627 17556546632894 15350786721804) (L 61166247 130783 207209 31175266316) (L 16518490708136 8742248285049000 32271032416 31718955046)) (N (L 43848327 54365831 66974455 32267886676) (L 49102491 111303 198949 58549298) (L 31590275755 120551 212349 23929578516) (L 16541223 32408717997 30106239006 16243075635248)) (N (L 37558923 28615237 128635 7895480549809210) (L 30115185310 111317 207153 23657996296) (L 14641547789 62245573 34132786206 12117486886954) (L 8809175004832922 17487022116046 8881051534403614 32795846706)) (N (L 27824823947 29663823 51035564140 8883529998987328) (L 6587436581 114331 212301 22048425996) (L 8316454338906252 64868007 130174 12942121653284) (L 17062723131 32409244337 8738528680768552 17062723131)))) (N (N (N (L 69253 33324603 16593399685296 8458015774642216) (L 27690344070 29663817 17419646130396 8881883415887956) (L 14103629321 128667 210267 22853735436) (L 20899323729960 15194165801 33334816826 12943195399204)) (N (L 39131781 50691745 34021427925 30113579066) (L 82581 32941386389 206089 58533908) (L 61166245 47270116432 216433 25274951700) (L 48850578 62248619 34156379256 23666909226)) (N (L 52252295 14114132489 127609 33344778336) (L 74459148 126615 197927 64071284) (L 31455794826 28627557 210303 26345506836) (L 127657 17349179197612 6768202486936606 8601228238968880)) (N (L 53288587 14919441935 66976507 8881879926227002) (L 30646816933 111305 219447 5991532539160588) (L 31855040165 118375 32256352296 25279676466) (L 34007775931 15195742769 8953344424468510 61962348))) (N (N (L 75399 34276212411 65922739 8459665042096168) (L 43541 32405562063 17418838718652 15346490689544) (L 14105727497 66435797 215393 23659044876) (L 20905770115624 33483510503 27699223616 49367076)) (N (L 51718789 13288409751712 17350255036628 30115151936) (L 14864921208968 8599858840176788 212253 55396388) (L 31319216777 15491736379552 213369 22318959636) (L 32529540754 32825965 6766965536346142 49370154)) (N (L 18151616025092 28104297097 25854794584152 33887942776) (L 7824008820896910 31765077 197931 5851894024521736) (L 14642600491 28625445 219519 12116681580580) (L 25685227179 34288819947 7472302250819614 13494297069618)) (N (L 23122482308 8389164252632262 66975475 8883529193680954) (L 20217226874374 12182189156897818 209815 19900934156) (L 25413638821 62771943 95290 96416) (L 33873296058 15194169905 30108860456 31726819396))) (N (N (L 9703941 34141732538 31779413 25009615916) (L 15895 32271082184 17557085609182 14522126453772) (L 31317118629 48671 202083 16792822016012) (L 32397157037 8460291869348008 33873262656 8315628749348902)) (N (L 10228231 30657317508 62071 34141699136) (L 15482395 60951 210207 55402544) (L 20492646373419 118501 219513 8315626333429780) (L 30689813 32408721069 25811255326 32793749546)) (N (L 3938827 8177644761352328 65399529 7261749530628154) (L 59064991 59093717 198961 8174200038640648) (L 6588484109 61196997 25811255326 43073572) (L 25684698795 17487022118118 7473264323501086 25548061746)) (N (L 23122482308 107089 129661 8881056097806400) (L 30914203270 128733 219457 16239308101644) (L 6626779844921484 64872167 122992 64045172) (L 97855 32409246417 34135407656 32810002536))) (N (N (L 37032581 83919422 34021435093 8742240069410860) (L 41758355 108179 8989227831901374 15971275296780) (L 31317118601 114335 209257 8601223407130636) (L 32258742440 29153899 34150087776 32792700966)) (N (L 39657095 15833181032070 65400551 33341632596) (L 49100435 126681 199973 96339) (L 25009673866 124647 213919 16243068295188) (L 21318891758614 34020383405 32253730846 49373232)) (N (L 40704651 28615181 33356411 8458430507424826) (L 11817509 59093705 219445 49352712) (L 23801976485 62245541 86056 16240655521834) (L 8809175004828826 123505 8951420279105566 49903678)) (N (L 27824823943 13040393801 34023008957 7895482428857416) (L 5513169417 128723 212309 22316862476) (L 8316454742345868 60657319 25818595386 22860026916) (L 17071647 32409232049 8879266170172456 17071647)))))
set_option maxRecDepth 524288 in
private def p13450 : Prog := (q (q (q (packedGroup 6 0x12855527dc11a157494718586551a8c6a22514623188910d249c206369454b0838bd514cc532152464f188864d18ac62a24949c327d89c1252ca56252497f29d897d28fca6629849fb29f89f9177ca9217749d32a489d1277c9de2924a132778a3d255ca12255494f284894d283ca72291495329c8951177ca0e177462f04b819318b8191191c622191411720581160d5519304d819924ac62a24a50bb18e90b9197c632197465b18c8659195c632195456314d8561155c536155455f14d855d138c636138466318c8661139c63613944df18d84dd13ac63613a493f18e893d24bc63a24b493718e8935068c63e068419718f8195066c63e066419f18f819d24cc63a24c493b18e8939463c8ce45041a718f81a5462c5ca461c72622d518319f87291dac76a4474a0320c8a0145fc83225850130599011280c532280517b1ac872d280c8f20478a01448d122226464b188864945dc86e22548c723190c5263c63206b898d45cc86a22f882a29e88f125ac9f625a4a8f2278a5a2a4862a2a3892545bc63242e516b29b889d459c8ca18a840e21c8925458c8ca1038705457c74a4474c371c2871230d511316d9111258c11e258515b0478185455c36a06151530ec818240f455b14d861e1564fff18b84163ff4a270538e71281ca26281514f186914b18c81ae1718659208c8b620890c1451c5da061511314d911144fc532167811e20b8549294c62244f4a4f2948a4d21fc87e1c788b5450c63a21e8931444c846444513f43b910d29ec896297ca5e29e513b4488895437c62a437513720f868542dc5a6400882e42d4a87047882e2584a5f29f8a5d259c9662898a8544cc8c644bc82a23c511b18e911944ac5ee17c83b9449c4d2042512327f8a5d431c62216990c5275ca7e27549c72a489c5447c882221868515bc5da15b455b16e8559148c63214885be19549f327d89f1446c8ce24c501318b8416404511720a8895402c86e402510f1698649407c3f210f47070d2901d16ac5aa1c1889d439c3ce43948d71da88d6243441b18f8419404c8be4438ffd106c41a40451131878559422c53642249cb29989c921dc87e21d8685443ca9e15b50db22f90d9439c8da24550db10090da439510b0d98ead43cc63a108819a183893125bd0f225b510723888de1a1482314e88de208510314d8559154c5361544a232898a21425c74a1fa9095044c1120d350fb05a8185430c72243041ef1b786a607b48430d28fa920dc87a18e883621088ce43e496314c896143fc8c623c4f9b0d28f9943ec92e43dc79e1e8868543cca9228550e318c90e143bc43e2888a2627b50eb2a48a8d439c62a21c8402249456f18a88721058925101c40615b50e316d861619650df24990db2a38a92278843d25cc16e231862e04b834a10283962758a7e25c8191434c87243450cb18c90c9435c47212c4a8329f8a79280ca82280854940ac8f240a9001280ca66280502f14c859a152902e40050d318a88be42b892629e8a7e2a5456f18a88be42b8a7a29f89722a5819215b8925433c8e621e863a1078931432c5c242e49631528a02299896206150c723c864a40ad02a29e50c321e863a1c78686238879e24b50bf20d88421a149772898975257ca7e25750bb186865942dc89629bca222898a6d42cc3fe401843e25b8a9227850af22f88f142ac1664018186429c96e2a48959263c136404494700e81c11bfc0962638a7225146fb1bf86fa164408f1bf808d428c04e03b509f03080dd426c6a61ca50971a9878903cc0d218440eb03a801203c50471bd875241181f1424c74e0a046531b0885115ec57a15f8651423c0b609c508b1858559421c0ca0a15083003810141fc8160d5507b24183e9417c97e417831141dc5b216441ef1fa872d023c08e07b4a372958a3505fc18205f802541cc9a6250903941bc6821eb506b2638a7226b830d247d0520c7491324485ee24750671b7872d290c6de1ca47671d983124178a410b9c0520b981c9418c08207a505f29d89b1416ca72263499301886ca07549432508991136c08613686f211f50570c490532638a7226b49a329d89a1413c74e0a1504b01886ca11a499f29c899d411c01a0a1504301886ca0744983295898128bc75a03582890d6c11220583a20d6466b2508a2e19a503f1d4828540ec07207750372a4896d043c6ba243410b042801a0434c3b2cd88322d24bd701b873b1b581dd1c3cbd61c38c39194c632194892e18184dd1cdc73a19b8735369c20a07e8da5409c63640944a303082c20374493128849216450331d487b140bca1a27fca7e27f502b29f8a19409c47213a50230e283822d947bb1d4828d1edc7ba19e87b52a7c9762898a9d407c16a0e5501b1d686110edc3a603482890ecc3b618383b1405c6d21d18799401c62e05990051dcc7721e08685404c17a066500f0fc900b0d2837d0dcc34a0dc50070ff8ffd400c62216686493ffc12e06440c702f80c61844ffb19c805a0764ff70448355) (packedGroup 6 0x446858a15f83b205484ad1b0c8ce06386720e0845e4468886162858e15f893646386b61b0891a46b85ea17c8bf205484ae1e087b214b84e20ec82f20bf80c242080e10ecc18e4468882233893646380ea1fc870e0ec8c2e380484f46e90f6458437722091c621389110afc10e063911a221888223389360af80ea1dc82f2246875203085f20a383ba0d5801603842bf0af833f1878a090afc18e04382be446888622088ce24d8a0a0cf837624447831ea8526204433f1d287720cf4377463890221682fe19c833f1fc8fb1043cbf6063911a221888215f88ce37591ba04387820dd833e1dc832624486c21b18fca063891220988ce246861a17c911a22088664638c360ee8ff62b58aee1c28b360808e5a0478c7d2cdcb360478e5d2b5cace2b5811e39f8e8e1308ddd2b5cc1a2b58c1530dc18e0af8df51fcc3560d480220a18ffd1c3cbd230d870e30f433f37587820cf8377233911a06386720af888224d87f20cb891a24486c20dd8ffe2068fa238884c23e747832338dd606382be1e0891a03a82c23ff8df72068fa91e0c78203a433f0e0833d0ddd1d60dd4dd7063911a22088ce24d918e447874a246891218788592fdd11a22183820794ad7169851246f43931fa90990ddc3b230b43471af81d10afc18e0d18a0a44a83760e482be0cb8ad50afca0a18783920af818e0d1912a0dd911a220918e2b5877e0bc91c62444ad70d28ad50e4c3820e4818e3ef43932fd818e0af83923d74bf70638346282912a186861e446886637d8bf63754df70638346282912a4638b0d375d18e446888606391623f24bf306a81990afc18e0d18a0a44a861a187911a221888221988ce24d918e0af8382375916237d8bf23f24df70d28b092fcd2260d28bf1375cc2e1ee877e030891243d86c60bf42bf0638346282912a18788ce24d8c2e0af87ba004802204a845a39343770dd8a092c0c1b645b43770a4818e03a8376117838205380da37583620da8df638b89c31b181cd0ddc2920d2861a187915e0d189c2063911a22188660e088ce24d918e48487f224488262c08ac206f8375484d1623f28bf72c28bf31c28bf642d8bf1458d1ba1ca515f0d182922709229454c0520724a0b063911a15f88ce24d918e458891a043915d270c18e233893645483b9213c74a1af911d063c456063410f187884e04385510ddd13e0478a0a27083753a5c3663a5510b3c28dfa0ad8f2129bc3923b04a2f28b87520ed8611227ca6e2274c2f1d48281063c18e484834a446857e45b83ce313418f442922e4848c2e44685a60f584524868eca1928eae28683620ab818d442d22e169921244688663b9864a0de8a1e3ad8a3e089910a2254c2f0f383d648c8c2d3bcc20e3bc52330d2921145ac5a61c2916a192522f0f3921248ad18e489c34a314522309181c9487c02204a521b163857e0728046016815d485c55204a52130f3881a3b5453320b8531483c6be073404f013812944ec6f644e46e31b88889482c61e1dd884e243520702e80e1480c0c203851ff14991fb20484d220251f71108edd47cc05a018855507cc1f222186f624f4a9b1698a9a19243b30ec83ba060828547bc5ae1858659206c352207881a24c4fff17b85f20ef492b105892a3ff51eb013805615551e74478939470c05247051e319d8351477c71a2848989476c17a0674ea31a08859393ce4e0d88ea104fc17204f819940bc83240b51d70d580220a1437320b913e047837128ec94e28e51d31348529063c95e0634a7f1678a7d2a1c77e24649cf1678a8526fc9be273816d46bc61a458d11a233888224591ae246512345889d62a59165369cda6196900b15f858243c4da717c85ee1088da6384c42224c4533167912214c49bf04b89bd273c97627348c720a88c526fc40a402437326f837129ec82a29e4e034748e023848f41380c2960ab8e01384c2a238451d33c091d23be4f5b0a582b23d64f7b0a98f79474c29a37d51cf1b181d9472c40e1058b691b9c6e61b88591471c6c621651bb1aa91b9470c6be0ba81d946fc89629bca6e19151b3004828544cc0b609a465f147865d0b6c2da4134a0703091b126fca0626f4a7b29e9131268c9a226c50034008a1a257818546ec6a62444a9f03082852a6ca76285492b2a78929272c75a035828515bc9ce27289762a6856d46dc05207651b319c828546bc6b621651ab1d28685469c8e60ee446b1ae846903ec17603e81953ffc1663ff51a30598191467c47e164519b167917d465c8e624f48f32578a8223c418705981851daca2219345df1dd876912dc4b6177513b02081f1443c8ce18bc87a24b462b21c862905bc40a05b862d43ac74a1e2503f0158469369c58e0664bd71098a93239893129fd13e20b913929dd03643a856f15b8ffd251c5ae2514a732099101299c17a06948bf032903d18ac8be18a48f345188f1218c6c211a485721886762154a6341781c1295c6f607c4a4b1ab8469291c0621b2c6ca076404b233892d010c042)) (q (packedGroup 6 0x414a870f58a85299c1ba04d8a65208c87a2084f4305e86113c6c87a2f54f171878611259c96642b4f0f21185ad3c0d03646847b713487b515bc6c615b4efb416899e40e86664234e830778bf61c5493f0798d5224f4cfb1df864516bd1ee05385ad33bc53e3fd881e18440bf02f80e1033c0ce0414b6b0ff83f22da4ceb3a78eba0a88de930ecc3a20b8ae532bccee33e883233a4ad72b58f5a3de8f412b5cf023c5829e3be43bf107810d05fc17e0ef44db174887a04d863e06b8ad617985ee17c859218b84da06541eb06b81e9285c156051859100dc69e0ae8035026c8ca103834a0269165246c8721008cad191c8da0f4891912dc4f619184b628548170c489b62508d01198d07242345b31d0908d07ac5c619841171cd86aa04588161ca86e616c8859022c08e07a808a1644e7712991dd395c01a00480a926ac9aa3958f1a0da8f0d26ac9aa39d83663a049ab0db83623e9427326689aa077800a09c51df1ab8731475c4220434ee706d8ad50dfc8720df4a6f3b98a6e3b54e5339483623b54e873c78e860d88fa9471cdbe1228fc146fc01e008810546ec01246e40a3003801e04a80a146ec0ca3c1489f169889d12bc99207586b212b465320a865129ec86e2de8b8629e8b6943cc1aa04d887a43c51af011916b1ac81d5010c5ba049804144dc61e4829136243511b01a911700a80953e7c68e1b5848e1f487191d5c012041428b1d58289139c53e35d44df1ea910d11ec4de139847a040485f2178f9e21451030858035189c7560a044b718984b516fc61e233890d029c0a616f50df00580120e882c60a286820d7509f0b390b9421c61e21190e5401c74e4214a7b1698a793bdca1e28f91750fdc3fe0fd40a317380a11d6c75a3bd4f070bd911a0bb453f14f853a0d5488b1bb88893adcefe3c882aa37e4d9b3c18931334ceae07e8eb532bd0de32b843d32fc2ba3b14a8f26f8cd1277c9de266486b21a8a8d32dc05a07241ff3668eae07f8eb532bc9e6257914525bc96e4014c7f0818c7d145c5a61928a1e21b8a3e44545071ae86b615444ff141851613f8cbd141ccae1418cb5422d1ea03844c710d84c5194c5a646f45d7155865244044c70f78edd11dc8f617584c504ec13a11d4d0f0b2909d197c82a20b8d0d195c70a22445af16b908915ec7aa147865e15e8655457d0f624b512f0a58f1d1bfc54a01b86fd24fc88624f46fb1be81e935ec0760404d4f3588d4e0d88d7915bc05a075437f15b84160df4da707881e602286f9218c5ae42288623694ef7035828d11dc4763bd511f10284163344a4b1268a49446c6be07551071d3878543bc6721a0885115dc57618450d719d86821e150bb1af81d90efc2760ef50831b181d541dc44e3b74ea323389191dbc76e1a14b9b19c8ea1010c0420574a5f29788910fdc4020fd8b993d8ca8244b4f47003801204045bf16f851a43548fb1d788f933bc82a20b8ced386c28a19c81d9275ce1a1518dd1228c8a20ad829a3d848a33e082aa3d1409f01d803e02a409b2a589d60e5400302680020274893224856622840a304e80a205750532208355412c86e45a502b20c9029400c29a1e045df14485dd3dec2963de440705984050e4c6de0e44bf304d8bf1080c0c20804fb301192213a3c0ca09f441b04d8419369c5ae3a34b031718b0106cc1b236945db16785d93e8c11e4004f2b06d91ed106c1aa1064f07221888244190f624d4ef714d9075176d17e1768a0136cca8242b4daf07589270638db22498ef60848dad36cc18e36c8f0607f8f293e7c5b61554ef304790a93a3c6161554e7f17190b9302cc0a1058b5d349c27e0a0801239f42db03082d91fcc0721fc4d1f3478d250d1c0520d14e7f19c81d1397c0c209f4e4f1ac8e2f01481d1388c6ea0794d6b0ae8d89356c23e2fb4d2b261894e024467b19e878902cc29a02c4d1f3478d2a0848d59347c2163474d5712a80a9349cd56349821a35a4d671d08271347c21e3474d531bd81e5348c08207843fb0fe8d6634981fe35543fb0fe81fa0818d1d0fecd220848d510fdc3f60fe8b89380c07a07a4df701e81e1375c9a20c64bef01e86ea07a4be72d58bde2fb8a9a2f944133118b6e1048c6d31fc06e31f4dab18d863a1ed4da31d18271367c7ca1b48719340c07231fc6da0774c3f18d863a1fa87b530dc746213473b01c873930bc0ca1ee4c1b25289b5305c71a2fdca12266484f02d884e0c34b371bd90612b5c5c61964a0b00b81c1240c6d228240b302c8901282c696477803700d81c1127c49e41249031d18316213c9a209c47f30c59052077478302c82711b0c03e48145df13d850a34043b31d287850ddc5b6187884615441f302081f10cfd0ee19242bf1d386be0b38789080c2ca01480ed063c18e085820a0878d9d063c782086820236a410f233818e375867246389364468882221810e0cf838221383760af86c224589121dc85de1ae83b11c3c70e3df47833bc8da11c3cf1e0ab8e310ecc18e0e0845e) (q (packedGroup 6 0xeb843a0738ad62f48f1e3df81fa3cd443b0bc821a0bd430b007813246740ff14080fe3bc85420658b7d07ac16607a40ff03f850107ad15a05b896103fcef210d854206580fe0e381ea2ad838e43283421f840ff065885e21e8436069892e1e483ee0e381ea03f843907ac30a2d54197174887a18e813613681ae07a914a14685e617c859206584961c184d5140caea166864a28a89f2140918e0fb843d140c5022bd47e30478a25171c30a2b24503047902d13fc4fe33184fe32c84fe1408cb903fc75e27989ea2a08a4e23e85c61f840fb03e80fe00949771098a65245d2020bc48bb42388b9207c0ea38c45eb17a8606245437b0de8d991ddc15618b476b2ef90da2ee45671da89ed0fcca1a192433f0fc833e407856a159897627845c720987020d145870bf82ee1419105135c5c606b813605740cf021858618484d6033446b18f83560d3853e2078f41086c05245a40df36f8f1e0868fc9013c0de01343c323690e617c83c1017c7760dd8876017918a11a4cbf38f836a389473b2478739312c8da0f0458312285812fecf7e2fccbf23d7495703d895626e48d33d7912e3df46272368625074d1b2074483f18788d220f89152fcc29a38c4bc314d8f152e4ccd23b2412b007800e04a4b6b16e8b690abcb923788eaa0ab8ded2e4ce9e32f8de9034c0d20654b6b1878a464039165158c61e1584a7b39882b63734a5f3d28e0a0ad8f65280ca020a682aa39b4a03374829e376455340385510a5c2960ab8e0d0a8c2a23c240df008801603742a33d382a238749d33e482ba38749ab004921d243cdfa3c2829a3bf45f71b191b5178c5e217d890d268c30244282b20ab8e4124ed0ce107872a2908886465404b012916d24cc076042810605d8bf1238c67e41b48df19d81d504fc13e0d38a6d22ecbf217c9149217c87a0558931210c4523b747570e28bf91c1d1be1d54447111810d0a0c286272828206086111bfceba3de46ab03190a119ec5ca21e918517fc4563b245ef10991a5032c07613480ca04145971a5821a070458f19b8679160c20e131c02a1bf43ff2de8ef231d43170a785b226883150e5c45a3b7437b23788e243d91e505bc95a15a8f0100ec03a29841570de860e0698a8a424815605b88c60e28b8105bc8ba05b437b069837a0e285ee3b9860e2a28bc217b8ee61838a8a23388e629e437b4248972055435329790fd069c8e623388de05583de0d48841055c8e60558c4606985ee3b98379069d0920e281a62398c510dec8e631341a720a88ba431419f1ab86aa154416f102816e1c1415723388e610d83de131815605388e6237835206788ce17b838e2178e85067c5d221e88de23885fe18e88b605189a9055d09223388e610d83de055854220c81a5055c37a131815642488ce23988de22e85ee053843e06789e22798cc2274895e2a0816a0e5915643f437b055909222e843e3d889e5069c8563f5419f16e85d5055c3ee23388e610d83de23783523e68155066c13606b8199055c3ee18385820558136069415723988de0d488ce10d83de055837a3ea415705583fe160819e0fb88ce23984360f788de17b858e05385d5163c87a280419f23988de0d483ee23384360f7860e066819e163893a44e8ece0de8eb1160c8e62da43ff0ff85822398aa9160c3ee183919242488e622e81ae160902a31345832398c49055c3ee183858216581560664a0324e913a3cd459723990920ff85ba16588ba2808b91217c9921b1885d26ac8ae1b98e0226a51ab0169169424c8ce2bd49db2648555131c8e623384c505bc16e27642d70b59091385c20a1ce4e031ac868508ac22a3804de725389ba0c34d031b7853a1a991a9277c06a025457715c85751b6c6da34089de1e647af19b86721eb44d718d85861358611275c9d63854ceb3798ce9469c17a4694f5b02e84d23d651e31ff91d146ec0ba46e51030b18d2542bc2ae44045b30a785b1386d0de386434721e90ad0bac2ea0d1437f04b837d476c12e0644de30ac82b63784e970d8836a3c94e5b3a58e593a3ce8e4764a0b1a78a09476c19e05d827d460c6764604cfb1868cf9012c57e0124a6729991d943ed08e1174a8b1088bf125ad0fa25a8a8a43f4f233c88e420a88f69477cf5e3df829e3f351af279843d468c25246b516718785511dbc77a1db50af17088b5429c4c238c4e1b0b183a238650031d090011d5c12a0038755423c44e47d501b47881d5403d1f2473419305981864298191271d01a0f14977271900d05bc97605b5073059917d14cc11e14c503b113810d40dd20e27089113e6c3f23e6457b15e87aa17b862d11ec47a0424fa71ab903d2fdc6d61c68bf640e4c1728387991d8c5ba15446cb08386d6122869a1528762305406301882921b24e83092829201181c901cc6d601c8e813a6c90643b878d379ce9a37982963784e9b0ab829a3a64ec73af8df23b2829a3b04ebf0a480e93aecebe0ad82aa3ae4ebf3af829a3b14f7b37a8dee0a78de53d6c082) (packedGroup 6 0x2698f3628d871a1b38229039c03e3438f5e3df8fce14b8526132851a39280e616c8fca20289a61e9894208a8425039c7be09480e61fd807a10c8fd1039c03e35540533f38fca1a38f7e1f5805202e80e60b28f5e1d085523cd8f5a3f4880a36786d214a8a321328c15154c6d61c68a1209c454347f852d0c5c05214b87be0c58d0e3d7451b011807647e825202a450f1b7825245e45030a4846113ec64214b84be3f1426f3f18fce20484ba09b44d71ae903d09bcfa63f0426b22a8089097cfce3d7874207d8292097824608c8fca0be8f361b086d61988e49002d05a267913209a826e392800a19987460778fd22cd8f35134c2da0ba88d110ccf361cf86d9109ce163cd437f13490310d1cb3a1718b210a3c4fa1438cfd06bc20a07e82063f283463c7419b102819903cc74e1d680f20a3409b0268ae9065c5ba047ca46154409b026811e2c0838a3ca829203a885630e80da391411f047809a06581a7059818b036818a29d8959065c09a01781a606b819643241af0a483ea0a480ea0368e31069c09a13581a60a4805e0fa8cae2158eda01781ae2e88ba61768b9d069d1ee017819706b8aad047cc9610c838a3ca81a62b940a70e58f7d026c11e0e28ad204780a6026837e4478426159911e2a3819614044270f581990dfc11e02680a632583ca105819b41d8fbd047c19a029c09a0478b0202941eb07a8f05029c0a62b4437714d8375029c432029816629d8f0e256915a2b940a710c81660178b2a21c912229d84260df8afe296895a33e91562c98892195879616a87022b18b1e0298b19047c09a15a811e0e2809a3ca8ad206d8ae605985423b783ca2738519150c166150411f026856a0e2809a0478569069c4922d3411f06d809a0598f2a2b9885604781a62738eda3468c420f2896a338456b10c805e4048c69150c832259915914ed1222c4451b4488cdd026c09a146853a1508b79159cd124488cc9150cc96448841a313453b026819a146cb02135c05e4538b6d10dc05e318409b0268ad1069c83220b8d19026c09a06984d632541a7069809a1068b79069c09a066c05e317409b069809a22e8b8a10d91ca06d91220668b9510dd1ca44881962e5419b448819a18a8ae62a5883236c419b4388c51026c05e02681632e391222ea409b10b805e066816231b809a31143474688dbd069c402069805e0d18b6d10cc05e31b434726383ee06b805e31a8c6e319862a2a583464388c59069c1a6100c3ca0ffc1b63b741a7069833f0178b6d069c98e0fb805e2cb8b32065c82a43440d30348a6d017c51a0ff896e0178aa5033c5ba369405f017851a1008431017c51a0cf851a2be853a10d81a625d83fe2878a3e28689fe01785a6033913e2b940cf239817a04d863e14d85ba18780ce1848592065886622088963fd8a7114ec3fe2878a3e01785a645d882a2bd45233ab83663b5451f0678729146c1a62ba44f71dc8645136d1821b841a701781a62b9849321b8a7d11fc45217f44770838f9d118c02e165443f1a590ad10cca5201744070158a490ffc622017411722b81150f1c6b63a641a706991ed0ddc0c642241eb47c82ed069c1ae42c8aa5017c05e2bc419723981a607a85ed03fcb464488b09017c0fe065805e0dd8ae616b884620983fe0f184062bd43c716b884a20e88460f143ff16b8946147861614891ee14d8632229814e2858862003847e1bc87762be43c715a887a055915d0ddc05e0dd819642c8b7e0f18f0e2e143c70f188ee15a43c710f8b8625184ee21783ee17083c646b437742c819603f8b75017c19611883fe11d843e0dd88460e3899216d887e18788d64448436017814e44d85e2181860e2368cee10c83f63b88ea60d98ed111dc0fe2b943ff065846203f83fe11d911204690a911dc4da2e2843f0dd911221185b614d863a21e910e16f88b60e3814212481ed0ffc3fe13d90b22ef840210f43ff46383ee0ff847610fcbb6144856610f44771468c79118c19603f846242c8b7a11d856a1dd885e1e787a20fb8541118c0fe065853a42c846115acaba4368ab5118cb7a1748ab21188ab5150c43e27b8a2219285a22dc867a20e884a1a143f30618192257856a0fc44771da877621787aa0fb84762eb453b31e8c762dd851b144896e19344f742c8bb1065c4f645384f603f81ae4388c8206590da32145034488ccd13dc4f603f85021368ae5140c4f64368af513dc4f62ba833f0cf8add13dcf1a2be44db444811a246447710f84f61594463144864e28683c725789fa2a088fa209875e23d8476451846227d40ff0f180fd135d1222c1442721c892903fc0fe2be434704783450f1c11e246434720c88f103fc0fe2bc41eb0f489c9069c42605e83c503fc542140819603f81a60d1882621783ee07a8aa50ebc03e39580e1069c436069862e1e8857a0c285d20e383ad034c7ba30b80d10c2c5d221e863a1c988ae430882214e830a0d344970548edd0ebc436069862e2178d521c888ae1fa87fa208839a)))) (q (q (packedGroup 6 0x1268fc200c8095027c7ce02a4093120849a27780323f0408b0b3900501ec6ea42686a61cb85ca1d28d0230f8876022407342f85e9019c5de34184f23424053144828d00fc696149403b005834d00ac2ce1d381d1002c3563124003000803a0898fce002803a00a82ca38c84c2109402b4108fc2130802900ec03a0e0803a07d8f1e3f380523df82b2000803e295806601e807236f403f014805e3f38f7e3f487c63188fce0148f7e3f487c600e81f63c782b20178002202823e36f905e282403b3c78fce0148f7e0ac800200f8bd20bf803a3df8d523f487c62f8403b3f38f7e1a782b23548fd21f1805e00e403f00f8f1d00ec80a203840600e8fc100fcf7e084821600f40533c7800a000809e01480920c99045024cfce00280521438e32000823236f81f60328091014c00208d8fca3f38fd21f081ae014832603741af00082363f28fce3f487c207d800a01780ca33c82c238c82ba240848213e40cb017832a03a80ca30c409f0e5809d037c0ea032c2ba38c409f0178bda0008e2237d80dd002cfce000800a02780ca3df87d63f2822e38840cb027800a1ef80020e582220d0409f0028f5e3f380023c782a615e8f7e0bc87d63f2823a2f482123568dbd024c092027400b000800a089800a07d856a3f38f5e01780023c782a61a780523df81ae0328fd106bc31226d89ae260899e07040cb07d80ca027d13a39240530c983322b6400b3d7805e3f3800215e8f7e477800a2cd8e4a16c809e2678fca26b8312087849d002c57a3f38f5e3df91de01487420178d7e3f4809e3f2868e1b481ae30787660c489b626b8a3619a8a0e002871a230901605a85a212d41af3df8d8636080020878dbe01e814a05686f9027ce22000405315e91de3df81ae3d7805e3f38002086809e014421b3f390423f084c220741af3f38f5e0008f1e0a9857a3df82f22f482120858dbe3568fc9027cb363928dd616c405310e880900fcfca2fb8dbd00dc6ea45840070a48285000c0060e08001001c05e3cd8fce00081f60148fca0018f7e1f5803638c82b630c82fe092805e1668dbd00dc4960148fca0018f3600081f636f82660808fce3df87d601791de166400700082560008dbe090800638c80523f2805e3cd8fce00081f63c782ba00d8c32262832a0be8a1202484763928fc60278fd21f08435001c0520178fce0008006091803e1288f1e3d782a60978c31001c0060b880e9001cdbe3f28f3607d8f1e06b87c21f48fd23f1850e4788f5e0018e4906bc4360ca80e9032cf7e0178fce3d791de1d0884d014c05e0328f7e3f3805238c82b60008c3209382fd014c0ca3df8fce00081ae1f68fc609384063f08f7e0178fce00081f63c782b201486a106bc24e3f38f7e07d8f1e06b826236f41af1a782b20178525032c25a000409300d898625384be0248fc5001c2a600140ab2478c7d027c37e30b4093446848214b407300b8d2a28240073be897a282400315e8f3600180023f28f7e0828fce1f58acd00ace322818e2d000c57a3cd80063df8fce06b800236f802a2f887da1f18fc608a8fd100ac00236f8fce3df85ae00181ae2f482fe00a8fc612a83ad00ac7da307802a12980a900ac7da1428c0d000c0063df81ae3f385ae01780720008fc600a8fd2159849a3f0821a429400306b85ae01787da14a83223f489b6159894a120800101ccfce3df85ae06b805e3c78a0a014c97e26c830d00ac7c614a40073df8fce1ef8006223802a3f2881220286d61a3820a01c87163928a32416899e027809203280523d7900238c409f1528dbd00acf7e3f3805e1c985ae06b8bd200a8dbe02787f609b91a20bf402b06b85ae1ef852a3f487f63f1832226d898228284ba1098f1d001c7be3df8fce0018fca204880a1b5820a00a80920148e320ad8bd20bd80ca1fc8e49024cf7e0828fce0178f1e0ac8bd20bc80ca3929056385402b1ef80063f28f7e082855236f806e3f3805e09c8e3200a82b60c8809226d42733df8fca0828fce1a386d620487be0c584821c682022848f5e47782710c5cf7e3f28fce0c5854239243170828315154cdbe3f3868e3df805e3c782b2149c02e29840073df8fce01785aa0018dbe02786de1fd8e763f180ab12e8fc1027cfce3df85ae2f487be017880e3f484aa2058e4a02a809e01182fd001c5ae2f487be01b852a3f4832226d89ae260894a2678a0a3c7855212085260258e3200182ca3598f5d16bc2920ad82b238c8e4e3c745ab06b8f7d166d056152459707381ca19c91b10b0c2c203a457b0e5856b0178ae1159c6b241942731d08271154c6de1ac873114ad05631f426b1ba88b209a437f1ff91260df87b61bb8bd5149c4822529115146c45a210450f1d48431127c49636f44330b08a9d109c9923f040ab01d80a908ac4aa08a40932528091094c4ca1e6422b1fd850d070cda200181c1039cdbe3f091c600c86922778a3a36740533df803e3f3849e3f0869a3438f5e47780e612084aa0148fca39287d616c8bf6) (q (packedGroup 6 0x3f88ff232281fa12e87e5044c866041d0b62b940af0f2841e4338382041832e0de845e2a4877a010c14e02b912a41480160448041041c3820418122326851632241234128ae9044d08203d41072f785162fa40e3422858502dd12a3ff907e09d801603880421ad80b503ec99215b9082155801641f9129015c5ba44a805615781263fd90d6010405703e846601580b503ec0e201086ba02d40f716e89921d8855e44a81262378ff5014c4ea0148fe60878f8502dc2ee0bf827a1e140b302c80b603d89be02c838a2d240f731580b303d88c602c897203dc38a1458c5102cc38a02c40d30348fa22b940e70e28bc5034c38a2b980261248b8102dc0262e140b30098b81027c5d220d887a137809e22d40771b98925009c02615a404324582fd009c0b20098a8a183842224d87aa384886606a900a04d81a207c80d205d817217c91d610680e604183820de807605780b604a8506067804207f8bfd010c642194800213b8452204402703480b203d84922b981aa04d8a8a17c804243c91d616e8422068817605c8602106863e19080fa009838224c80861648866221851e04486522278cd61c28bfd044c4ee12c84fd03dc0d202c80e743c80e5034c1aa04d80b21088a8a05c860e18285f2106846a0348935037c47e02940b310681aa0e080b203780f616986222868a1e27f8a3e44f8ae645d861e16e8826156811204880b614840f70e280e71068c51037c0b210680e603785a645c8c55039c41a02c838a31440b302c841a06a8ede11083d63a3813d02cc0e610688c602c40e70e280b9037c51633940cb1458ca502ed1222d340b715b8992016921502cc53a2d440af15f888217540ab16986222098ef5019c5a645c40530148065027c71e0c2409723a89c5024c3ce0f0408b26889d244240830a88296243407b0a483e101cce0e0ae8efd01bce6e3e085463e3406b0a68f69012c56a00c806e00c856a18c807218688ce0f383d6115844601a865a012857228b8ec501cc56a3ca885606d8c3a3bb406f110885d01ac3d62b4403f0fd841100cc642026402f0f48ad100ac05e2bf40030e58dbe01780023df802a1ef803e00b82120878f1e3f282ea1fa880238c8fd23f18032392808a3d78bf21d18dd61e040331ef805e01a80ae13380f625489ae036831900bc03e00c802e3488e4900bc03e00a87be3df8dbe017800201b8fd201c831e26d89ae260894a254807a3f280e60208f1e00b8462277809e03740830b3904101ec06a00086a62008fc6133809603d848212180ae3f0903e38c406f01a87be01780021fb87ea3f18fca123807a025403f02a8fd200c806e02081f600a87be3df8dbe01780020248fca1b4803e017874602c831e38c89ae02e8a0e094810502ac06e44e803101bc1f600a87be3df803236f805e0008e4a08e8fca01b8fd2039831e26d898225282263c7802e10f89de38c809f12084d501ec94e26e831d01bce4a3df823a3f280021fb8fc612381f61ef805e0c789b625289de00b82263c7402b00c806e348806e3df8dbe00a8fca087803201780023928d523f487ca039831e1ae89b62608072027800101ccf7e0008f5e01c80b20ba8e3101bc03201b802a3f28f7e44e8fd21f28aed00fcf5e401808a0a4803e3c7406f3df8dbe00a8fca0878032392806e3f480e63df821e01787ca0c789b626080021ae807a027c74e0af878a1408f1d01ec22601c406f36f8e4a00a80321bd80021d28f7e01a8fca087805e1ec84ca01b82da4118e320a480ae255830d01bcf7e01780023d780b603d895226b81ae0c3402b00c8d8636080021ba86a600a81f609a872900ac0321ba8dbe01b802a01e9062024c23a00c407b3df8fd23f187ce00086a61ba8e4a133823a30490261cb402b1ba802a392823a418402b01b8fd200086a61ba8f7e017823a1cb809225389ba0c3829200a82ea1e2874e01ccf7e0178f5e2348c3501bc00208e807900ccdbe0008f3600c806e0cc88063f2820e2af406f00c87be3cd8dbe0178f7e081806e02a8fd101bcf3636f80323df80723f286d608187be01b805e000873a39281c20744073081805e00087ea2008fd20278fc500cc3960e08f3636f805e0008f7e08180723f48c7e02789962668fc62538a1200c8fca1f2852a032868a1ae91c636740333df820601b8031032c29203a802b00a800101ccf360e0807236f8f7e081806e01780020328fca07091d23f187de12383223068095074d06a07741c30a488be06bc8d24708bf1032cf7e081806e01780021a981ee12080ca379809700091160258e3200b82ea3c7407336f8f7e081805e0008e4a06b8fca1a980723f48c7e02789964168fc625389ae024830e1cb8292163402b2fe802a1c341af3df8dbe081805e0008e16265905a25389ae0c384d2037c29236f8e321c3911a41091c501cc0021d28e4a3df8dbe1a9839207b86de03787b21d2847213880720ec40df081805e000809225389ba0c3829242540cb000829243a403314b8482) (packedGroup 6 0x3ce8fea1608fdd038c0e20628095063c6ca37f418b0ad8d3e34d86ca34b40e30ad8d3234e86ca350401b04980120388136052806a387801a04d80620528e1e2288132093822607d81260118db63cb8f8a12284c501ac17a0ad806905ece0e0a78e41057c4560528136054cdf23ba82b63b2413704c81360e1813903fc5f203f890604c815e0e3885503fc0fe0498012054814a11586fd03fc18a17c815e0528b9a03f817a01281ba1bf418b0e3813105ec17a02941530e980e1013c04e05441870e9809504bc3aa04b404f187804d05fc5d222d417700283dd059c00a15a414f1398d5e0d98d8d051c076053807d01dc0763c48fba0db8e79039c05e30140d30178ca9025c09605140ab38a8dde0da8e45028ce723dd836a3e5406702680262ac80662d190122d0406710d8166019800a062843602680d24448d1602a8559019c43602680d2046806602883f2061840a105895e3368a1a421862234540a302680262ac406710d809a04680260288bce2f280660394173444811a476416f0a48625047c292047400b0028ad105ac292165415f0a48195056c29245441570a4904d013c29201341530a486a9052c29217d41470a48281050c292397413f0a48cb504ec29241e41370a483c504cc292270412f0a4828904ac29227241270a491cd048c29242e41170a48b69044c2923ec410f0a4920d042c2923fe41070a481d9040c2de2b440ff0a483b503ec2c62b440f70a481cd03cc29207240ef0a4833503ac2920ce40e30a4827d033c2921e340cb0a480ed02fc2920f940b70a483e9029c2920f640a304b81921058b45023c00a40d806f02484520f3800a2b480b6410920e07381ca32d89c2349856219d80162b9835e023806e02980a232f836a0a68a5d02dc3ce11580b60028ad20b582ad02dc45602d40733c88eb60a9807102dc00a02d40bb002870e2b440b733a8ad1023c0b6297808e1518a7902dc29e0aa89d502ccd920ad8db9029cf72389829a3d440a32808e65024c00a03a408f2288e05021c87a10b407f3ab8ed60d98eed01dce9639640530028bfa2b4403b3948ead00cc05e2d740230b48a9d007cd6235a8d45006c2aa3d3400f00e9019002c3820068b0200680320e2801a06c800a05a804a00381b63ca88421178ae60fb837230a8022408400b0068642003800a2ff809a003800a00681b22d681661d58f2a4668ae5006c382002800e006801e1d580520e28c21014c3d6009838a0668b65007c00e0028ac22b2802626f8aa1006c00a00380b20e08bdd003c38a003830200683d6029400f003801e00280ba2c340370098099007c01a0f5800a0038b02007809a0f5877e02a8911007c01e06a90f9007c01e00d88ca03f870a02685a6103886900dcb3e4128b45007cb062c58a9a2aa400f006810e112903a07d800a39f800e233863a0f5853618785ba0dd8ea203c81e9006c01a007845a0128edd008d17e05b9159007c01a01281b643e401b146800a006801e11080222178099008c44207d847e0268156206893e3248c4e323882a0d283520828f31007d0761178152000401b02c800b146801a236800a2a1861e33e800f0348ae9002c38a0e0800a00683be1068b022f9400b10683ca0e0800a46e801a032838a3d18d2235e808601f810a18d83be2c0800e11380361cd801e008403717380a204e84ae20f86e2249402335e8f461cd852e249847a42085e9003cb020ef800e038401f1eb8dad003c53616e80b616484da249400b0e2801a007844e0ef83820028daa35488e21eb888a290800e216853616e861e19187721bc859205281422768925003c38200683be1eb8a42238888a3548daa0f289121dc86f201d8102024400b00683822c0801e11383ca00380fa03885ba187883e07a861e47a908a02f8022002400f2c080360798df6078808e19b867e00381d6347805214d80cd014c00e2b980a204a885a11b852e01480f503ec01e006844e03e861e19181030b38b91007c38a007407714f8356005813207585920568925007c38200688da0f2801e44a83ba18085fa03e85ba02d8da6117883e051815201d84f5007c01a0e08b020f2853e007845e054814e03880b615683fa045892503ec01a2c080e32b98492038401b100801903dcdca370854636540cb46e8101010c6760d5401f07981e219f801e0d5401b106801a026801a0e280422e28b8601080af0198b81010c04240480572a68c9d010c0ca328401b02b841e2a4888222183ca4338382006832e117876e010401b0f283821078a9202b857e0e580b6239801a01540af02b90ce038c0d232340b716e80fa03d401b006801205f405703880b601540af10680ae2b9859e0e081060348b6241c8c25041c41e23983ca2a48866162857e0e0893e02b8ae6044832e0de845e054810614c871206381c612b8c71044c41e2a490ce2158ae6167811219781223fb870a32241231078a9221988e624d879224f90ce1c0893a1ac86ae0e4889a29a8a4e3cf8f26))) (q (packedGroup 5 0x43b802100cc45601f802a11584520028202054402b00c80fa00a810a02e80b500ac03203e80b200d83a2016802a028403700c83a208080a900cc3a2051402f35d8d5e0d88d4900ac24205a402701283fd005c0623df400f00380161b1838e03d8165005c1663af800e0e3838a03b80da0e280b5003c38a00380b6059400f0e38032003802e005816a00d400f00a918e0e3803201b804a0038046013802600f404f3f68fae0da8e89011c11a017809900ac38e00c806e011802a46a808605f402b0e380320119102003803604080a20e3802a01b804a01a40370b98035011c2e600b839a0e78037043813e015403300a838e01b8046236802e053803206f8d6200d839a0e7807603a804e0204037011802e00c81be00a838e01b885e019830603b8f0900cc0460e3806e01280e6031885e00d80320178fa2302817230040372178035031c39a051406b01a8429011c38e01b80a60594027017802633d840e034402b17480460e3806e00a409b026803600f83f205840bb001811626a408f01b80b901cc18203186120358071018c302268805a05e8e4238c801a01880fe0388e3604186b238e8e82089818e364405b0c082b60a68fce3da801a3fc80f201690de02340f30ad80623f7810603c86b23fa8e820898dc61608f39038c05a03840ff03c813e038d0de02a40af11580b5015c0ae01540db2418089033cd8a35c82b2358402b017802902fc14205b839e0e8818502ec0be05d40af02a82aa3fc808f3ed836a3a440573d58e6a0da8f6d00acb32023805e00980ae015802a0cf8b2e3e8841605c8ae500ac08e00a80ae009800a0f381a62ad4057023802a02b802602e83ce0158ab502ec08e01780260cf8a9a2ca40af02380ba0e2808e009901202b40bb00990120cf402b448808e00a80260e28aaa2a68b0d023c922026406b0098345014c06a115851a024805201a845602e874e00286be02380cd02ec06a116809202e407f0e8807d01ac00a0248069023c382023406b0368df1010c74e01a401703c80f60058041027c09e23440b30558012427409f47791c22fe406b0018009011c8ce4508836208862e21e88b61fa89120e6809d006c15e02d81360528126004804604c80fe089824e23f890a006806a3e4814a04d8126004804604c80fe089824e23f890a006806a38782aa3d3814a0498012011813203f8136089824e23f890a006806a35c8d6e04a861101ac06a38680e202c8dc5038c06201a839e0388e42) (q (packedGroup 3 0x1c01a00c80061148029001c0320ea83a604a801e04986c600480061a0800e214885a2428576047401f04a80320ea83a60068036242800e15d801e03084322e691ea032401f00c8036003890a04a83aa0e983a20078bc22e6800626a8d4e00b807100dc02202d40330298023114801b00d803204e80360068022022403700c8035008c032008803700a80a5008c0360038b9a008403700d803200f807a0e880ae006803900fc536006890624280ce02f403714d801a030812e00c80b60d6854e24180a60e783a6033809500cc05200380320e0808d00cc032006808a00c83ce) (packedGroup 2 0x56a003845a000800a0248019000c3820028026056800a00181120004007001800a005812200480420274017001801600240030018001006c0061c3400f3b78007001845615a40070018ec20038df215a800a0a680dd003cebe0594007059800600880a604e8029)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13450 : (runProg 6 (evenMask 217) (s13450,get4 s13450 0) p13450).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s35438 : Store4 := (N (N (N (N (N (L 3589 201065 5992772710976548 3589) (L 6051088909 17342305170460 6051088909 6051088909) (L 29663821 66649164 29663821 29663821) (L 17074804303 12938356202504 17074804303 17074804303)) (N (L 40704651 33874049052 26351274026 40704651) (L 30696981 8948671500015646 30696981 30696981) (L 31769177 7895068232945722 31769177 31769177) (L 34022484693 5991532539160588 34022484693 34022484693)) (N (L 42282645 25812566070 31726819396 42282645) (L 34141732538 8882975679766558 34141732538 34141732538) (L 24202299617360 8459669337063496 24202299617360 24202299617360) (L 17419644025020 8388193027661836 17419644025020 17419644025020)) (N (L 30781297317 11566088993820 30781297317 30781297317) (L 31329718981 17065547164716 31329718981 31329718981) (L 16267907625 14526155098132 16267907625 16267907625) (L 214325 16792824113172 214325 214325))) (N (N (L 83603 203659 7330603494040612 83603) (L 31859235499 17344184225820 31859235499 31859235499) (L 108227 33887942776 108227 108227) (L 17487022116046 6203737748031496 17487022116046 17487022116046)) (N (L 10346576397 17339227109406 8598067143015472 10346576397) (L 8471209515 14589757516830 8471209515 8471209515) (L 42523 8741142436823098 42523 42523) (L 65400551 16239308101644 65400551 65400551)) (N (L 7616019 14594750326842 7616019 7616019) (L 25954181793 13216704916520 25954181793 25954181793) (L 120551 17350626701388 120551 120551) (L 17556546632894 22048950286 17556546632894 17556546632894)) (N (L 86569 12804386476060 86569 86569) (L 54367883 17477865609260 54367883 54367883) (L 31332864681 15348108648484 31332864681 31332864681) (L 217409 13078754262052 217409 217409))) (N (N (L 43326085 221565 31718430756 43326085) (L 8316454338906252 17070915889180 8316454338906252 8316454338906252) (L 8599858840176788 17480549957686 8599858840176788 8599858840176788) (L 32409244369 8315624722817032 32409244369 32409244369)) (N (L 27690344070 23128206380 15968198250546 27690344070) (L 6697975103968410 7050089782607902 6697975103968410 6697975103968410) (L 128715 15418957797440 128715 128715) (L 65393369 6274519346467852 65393369 65393369)) (N (L 10069198377858070 17343120734272 10069198377858070 10069198377858070) (L 30791799493 8950047231737896 30791799493 30791799493) (L 30722597 8953903038656608 30722597 30722597) (L 211229 32786409486 211229 211229)) (N (L 23800925833 17065547159580 23800925833 23800925833) (L 6020685853485732878 55617590 6020685853485732878 6020685853485732878) (L 62248651 15971285258290 62248651 62248651) (L 218445 15965777612842 218445 218445))) (N (N (L 52252295 51145756 6274935689863210 52252295) (L 32397157033 6766965536346142 32397157033 32397157033) (L 111303 17070915889206 111303 111303) (L 64874163 7331836686534664 64874163 64874163)) (N (L 47000211 51213370 51476548 47000211) (L 8740697655 17063668127774 8740697655 8740697655) (L 66437853 8741143242129472 66437853 66437853) (L 66975419 12943189107724 66975419 66975419)) (N (L 59064991 34142485580 59064991 59064991) (L 14112034373 25814925356 14112034373 14112034373) (L 29150759 14522126453772 29150759 29150759) (L 208165 6204151675507732 208165 208165)) (N (L 87595 19950620 87595 87595) (L 107089 50370624 107089 107089) (L 6561611424266754092 16798749354088 6561611424266754092 6561611424266754092) (L 218459 32798490740 218459 218459)))) (N (N (N (L 69253 199021 22323153956 69253) (L 14642600485 14182002491420 14642600485 14642600485) (L 29672017 30120394836 29672017 29672017) (L 12885191691914318 12939161511944 12885191691914318 12885191691914318)) (N (L 44899979 51199006 32793749546 44899979) (L 41369487380 26885001246 41369487380 41369487380) (L 65385173 16517668313146 65385173 65385173) (L 17350658483428 6906326220285964 17350658483428 17350658483428)) (N (L 77449 51157046 31729965136 77449) (L 98881 23129511976 98881 98881) (L 7931769028452512 8954174695340104 7931769028452512 7931769028452512) (L 13449173917031518 8601223407130636 13449173917031518 13449173917031518)) (N (L 8033879178167428 13215362726940 8033879178167428 8033879178167428) (L 29180138121 7260785578898476 29180138121 29180138121) (L 6489413298765205544 28363014180 6489413298765205544 6489413298765205544) (L 213303 25540197396 213303 213303))) (N (N (L 5509637 215971 14318927126564 5509637) (L 31856089765 30089975836 31856089765 31856089765) (L 12505623061 24984450102 12505623061 12505623061) (L 15195757137 6203875186985992 15195757137 15195757137)) (N (L 23122482308 44123688 8177091625394224 23122482308) (L 25685227187 17338547072030 25685227187 25685227187) (L 6237280849675981850 8882979437862970 6237280849675981850 6237280849675981850) (L 127609 6203738284902412 127609 127609)) (N (L 41760395 16518895689786 41760395 41760395) (L 50684577 17477328727080 50684577 50684577) (L 120515 8459670947676244 120515 120515) (L 203659 12943189632014 203659 203659)) (N (L 6587436553 14591099686940 6587436553 6587436553) (L 10891856397 7895890987624492 10891856397 10891856397) (L 33481396905 16246159497252 33481396905 33481396905) (L 198981 16239850215460 198981 198981))) (N (N (L 51726981 215423 8174891259944998 51726981) (L 12868137 17072526508060 12868137 12868137) (L 61017 17481623703606 61017 61017) (L 32408720049 8175024672367624 32408720049 32408720049)) (N (L 12852745 13770112929836 8598067411450930 12852745) (L 8809037429298330 7894514719031326 8809037429298330 8809037429298330) (L 113245 17480549963840 113245 113245) (L 32831091 8315212942824460 32831091 32831091)) (N (L 21650814607 26863505443 21650814607 21650814607) (L 14595424355460 17339889260584 14595424355460 14595424355460) (L 61196997 8954180064049264 61196997 61196997) (L 218397 25274951700 218397 218397)) (N (L 31317118601 50364444 31317118601 31317118601) (L 28105873039 66123830 28105873039 28105873039) (L 62772907 58549298 62772907 62772907) (L 216399 25279152176 216399 216399))) (N (N (L 9293627404848132 26894700572 8315629286219818 9293627404848132) (L 32262677164 7892865451577374 32262677164 32262677164) (L 126675 17072526508086 126675 126675) (L 16808995443 31711090696 16808995443 16808995443)) (N (L 76309 99916 60913768 76309) (L 17062723127 7895476791712798 17062723127 17062723127) (L 48719 8882980243169344 48719 48719) (L 26130210416748 13081970244620 26130210416748 26130210416748)) (N (L 18979 17345813477460 18979 18979) (L 14114132489 28499290156 14114132489 14114132489) (L 61197991 29979908108 61197991 61197991) (L 208167 6697145205284884 208167 208167)) (N (L 5372024290913567754 32241642524 5372024290913567754 5372024290913567754) (L 21274189 32262643776 21274189 21274189) (L 34020383461 64077428 34020383461 34020383461) (L 213345 49889342 213345 213345)))) (N (N (N (L 99973 209261 8315216164049956 99973) (L 23801976485 17068231524380 23801976485 23801976485) (L 32405562057 34146942036 32405562057 32405562057) (L 32409243343 11703821554696 32409243343 32409243343)) (N (L 72205 13426109218846 13081979681840 72205) (L 10915272581735446 32253730846 10915272581735446 10915272581735446) (L 115417 8458430507424826 115417 115417) (L 17350658476244 11428944694284 17350658476244 17350658476244)) (N (L 56961673 33337176118 32004693096 56961673) (L 42966744112 25813876776 42966744112 42966744112) (L 52837 17344989535308 52837 52837) (L 6885977045520137278 12939163084814 6885977045520137278 6885977045520137278)) (N (L 10351222039006754 14589757504540 10351222039006754 10351222039006754) (L 8177095005538440 8949635451745324 8177095005538440 8177095005538440) (L 32407670441 55408800 32407670441 32407670441) (L 212283 31177363476 212283 212283))) (N (N (L 18094597 199555 7331428127767588 18094597) (L 25412586125 34124371996 25412586125 25412586125) (L 6128983214411523092 17479744648246 6128983214411523092 6128983214411523092) (L 15195230769 22315813896 15195230769 15195230769)) (N (L 73231 13425306530856 31184703536 73231) (L 25416263323 12803049026590 25416263323 25416263323) (L 128733 8954172816291898 128733 128733) (L 13237654830239832 8314800625960972 13237654830239832 13237654830239832)) (N (L 12803069781130 17343529416762 12803069781130 12803069781130) (L 101059 7894103744345128 101059 101059) (L 8530729332999330 8742245438120020 8530729332999330 8530729332999330) (L 203021 49355790 203021 203021)) (N (L 14105727525 17339889242140 14105727525 14105727525) (L 5984586550283113540 8952246791880748 5984586550283113540 5984586550283113540) (L 8741766846058664 28369308710 8741766846058664 8741766846058664) (L 209221 12116950016038 209221 209221))) (N (N (L 10231303 99875 8175028698899494 10231303) (L 17064489 17349552955420 17064489 17064489) (L 42519 33855412278 42519 42519) (L 16593399697584 14318919786504 16593399697584 16593399697584)) (N (L 21240329 15419380383788 31185227826 21240329) (L 34006726317 8950045889560606 34006726317 34006726317) (L 25475613 8739906291539008 25475613 25475613) (L 33355371 12942920671244 33355371 33355371)) (N (L 25677346447 17481641819208 25677346447 25677346447) (L 20746823 8951421621282856 20746823 20746823) (L 62245541 15346759126024 62245541 62245541) (L 215327 42018836 215327 215327)) (N (L 44386953 55617564 44386953 44386953) (L 27836386959 48797754 27836386959 27836386959) (L 121453 108220 121453 121453) (L 214357 16241460828208 214357 214357))) (N (N (L 52761221 28505319452 8315766725174314 52761221) (L 15494707 8948396622106654 15494707 15494707) (L 102039 17488066179126 102039 102039) (L 32830069 5780013988191244 32830069 32830069)) (N (L 28493292676 58820192 26356516926 28493292676) (L 17062196767 8458839066191902 17062196767 17062196767) (L 114383 14183076239432 114383 114383) (L 34023009005 49354764 34023009005 34023009005)) (N (L 84643 17347424090208 84643 84643) (L 28104298181 33868019756 28104298181 28104298181) (L 64868007 15972885909516 64868007 64868007) (L 207147 12943191204884 207147 207147)) (N (L 16105367230114 13219120837660 16105367230114 16105367230114) (L 15192072783 30117249096 15192072783 15192072783) (L 17349582640356 5990982246471688 17349582640356 17349582640356) (L 220075 15970877886544 220075 220075)))) (N (N (N (L 99975 211313 8315628480913444 99975) (L 25412589221 14183076237340 25412589221 25412589221) (L 16522794081480 34150087776 16522794081480 16522794081480) (L 8953355324476622 15964429144072 8953355324476622 8953355324476622)) (N (L 20191749 14594742986782 49373232 20191749) (L 127681 12803044305950 127681 127681) (L 47691 8740317803096122 47691 47691) (L 31780407 13078212148236 31780407 31780407)) (N (L 111241 13219146793018 32811575406 111241) (L 25954187953 33330098216 25954187953 25954187953) (L 120549 17347405463628 120549 120549) (L 34290392767 25274948622 34290392767 34290392767)) (N (L 30914203298 17338547059740 30914203298 30914203298) (L 104011 8739491290320940 104011 104011) (L 33483510501 32804520052 33483510501 33483510501) (L 209815 11704364717092 209815 209815))) (N (N (L 39129733 213919 26349701156 39129733) (L 6626779844921484 17344989535260 6626779844921484 6626779844921484) (L 32939281045 14594320924726 32939281045 32939281045) (L 12955628752379952 22852686856 12955628752379952 12955628752379952)) (N (L 21243958406 16515252389416 32795322416 21243958406) (L 25684698779 8457052359783454 25684698779 25684698779) (L 114331 8739493974675520 114331 114331) (L 65400565 12941578488844 65400565 65400565)) (N (L 19528687039500 26222827584 19528687039500 19528687039500) (L 11428729413 7472303592996904 11428729413 11428729413) (L 27576869 8954176305952852 27576869 27576869) (L 215313 26343933966 215313 215313)) (N (L 44388005 12804923349020 44388005 44388005) (L 5984586550283110412 50364470 5984586550283110412 5984586550283110412) (L 28628523 15972895346736 28628523 28628523) (L 221513 12117486886954 221513 221513))) (N (N (L 39657095 26217568284 8175853332626470 39657095) (L 10703754299201576 17488603052060 10703754299201576 10703754299201576) (L 60951 17344989535286 60951 60951) (L 124531 8175849306094600 124531 124531)) (N (L 18702447680524 83510 15968469307454 18702447680524) (L 17343127581868 8880226900676638 17343127581868 17343127581868) (L 32815693 8740318608402496 32815693 32815693) (L 66451179 8174887770284044 66451179 66451179)) (N (L 7824008820896910 32263430220 7824008820896910 7824008820896910) (L 60661447 8882977021943848 60661447 60661447) (L 8601235784829092 14519710525452 8601235784829092 8601235784829092) (L 198949 22050523156 198949 198949)) (N (L 61170345 66123804 61170345 61170345) (L 7825252091006094 33334816826 7825252091006094 7825252091006094) (L 16805829165 58555454 16805829165 16805829165) (L 210263 16791485081650 210263 210263))) (N (N (L 3938827 32241632796 6909216464862250 3938827) (L 16655124874386 7048715393062942 16655124874386 16655124874386) (L 25473621 7894518477127738 25473621 25473621) (L 34022484723 8313288797461516 34022484723 34022484723)) (N (L 81559 66160252 31725246526 81559) (L 34276212411 8741138678726686 34276212411 34276212411) (L 12391577405141072 7895482428857416 12391577405141072 12391577405141072) (L 34021423805 7331837223405580 34021423805 34021423805)) (N (L 84517 17487010528368 84517 84517) (L 28104298121 14179318131756 28104298121 28104298121) (L 15194181161 58529804 15194181161 15194181161) (L 201009 13494289205268 201009 201009)) (N (L 88621 14593515615260 88621 88621) (L 15187876425 58769484 15187876425 15187876425) (L 17349179197612 8313150821636104 17349179197612 17349179197612) (L 202083 16799269709932 202083 202083))))) (N (N (N (N (L 5637 202089 6203878945082404 5637) (L 14641550885 17479744648220 14641550885 14641550885) (L 15192072777 28508203086 15192072777 15192072777) (L 17074802255 6694807132445704 17074802255 17074802255)) (N (L 44898955 34142485532 8319477576945706 44898955) (L 30689813 41446430 30689813 30689813) (L 31765065 8458018190561338 31765065 31765065) (L 33484557013 6202638773266444 33484557013 33484557013)) (N (L 77461 26222821430 31995255876 77461) (L 17480567059614 8953344424468510 17480567059614 17480567059614) (L 30257029793 8952250549977160 30257029793 30257029793) (L 8918858818762940 27954028556 8918858818762940 8918858818762940)) (N (L 30781295237 41434140 30781295237 30781295237) (L 29178038921 17477865597996 29178038921 29178038921) (L 6489413298765219912 16246155302932 6489413298765219912 6489413298765219912) (L 219445 49358868 219445 219445))) (N (N (L 99987 211321 8315765919867940 99987) (L 31855040141 17481623703580 31855040141 31855040141) (L 124627 34156379256 124627 124627) (L 17486886587598 6696318960945160 17486886587598 17486886587598)) (N (L 4830535840238408708 17343522076702 25547537456 4830535840238408708) (L 11056284949046298 15414394383390 11056284949046298 11056284949046298) (L 63051 8881879926227002 63051 63051) (L 66973427 16789063919628 66973427 66973427)) (N (L 15481371 15418170064954 15481371 15481371) (L 50690737 22568528936 50690737 50690737) (L 124647 8881057976854606 124647 124647) (L 8989227831901374 12942921195534 8989227831901374 8989227831901374)) (N (L 6587436581 13216704909340 6587436581 6587436581) (L 16108059722890 7895478670761004 16108059722890 16108059722890) (L 33483510473 29979920420 33483510473 33483510473) (L 219457 13491071125540 219457 219457))) (N (N (L 51714693 210303 32792176676 51714693) (L 8316454742345868 17345794844700 8316454742345868 8316454742345868) (L 8600133718083732 26863505462 8600133718083732 8600133718083732) (L 32409244337 23657996296 32409244337 32409244337)) (N (L 3938825 26217573420 16243076159538 3938825) (L 8809175004832938 13215365890078 8809175004832938 8809175004832938) (L 104091 16518473619520 104091 104091) (L 17144231350488 12942115361804 17144231350488 17144231350488)) (N (L 10069198377858062 17343530989632 10069198377858062 10069198377858062) (L 28641168005 13766463885352 28641168005 28641168005) (L 26511909 8954177916565600 26511909 26511909) (L 212253 11291507836948 212253 212253)) (N (L 31319216807 17477865592860 31319216807 31319216807) (L 6020685853485730830 58769462 6020685853485730830 6020685853485730830) (L 62248619 15972895871026 62248619 62248619) (L 210255 16240655521834 210255 210255))) (N (N (L 6977933276680327 26221245468 12942928535594 6977933276680327) (L 25816291496 7048440515153950 25816291496 25816291496) (L 126681 17345794844726 126681 126681) (L 65922739 26342361096 65922739 65922739)) (N (L 47001235 50415168 15970885226576 47001235) (L 8740697631 17338547083294 8740697631 8740697631) (L 66435797 8881880731533376 66435797 66435797) (L 65922747 6697281570497548 65922747 65922747)) (N (L 30249665183 15421668114516 30249665183 30249665183) (L 14114132549 26888671276 14114132549 14114132549) (L 62771943 15346760174604 62771943 62771943) (L 197927 8315214016566292 197927 197927)) (N (L 10488934528992266 27669326876 10488934528992266 10488934528992266) (L 10892384841 27699223616 10892384841 10892384841) (L 34020383467 16799283079276 34020383467 34020383467) (L 221531 96416 221531 221531)))) (N (N (N (L 71301 200045 6204153822991396 71301) (L 14642600461 14594320924700 14642600461 14642600461) (L 30253883081 32267886676 30253883081 30253883081) (L 34288819947 6695219449309192 34288819947 34288819947)) (N (L 53288587 21918936094 6697286402335792 53288587) (L 8470160935 41457694 8470160935 8470160935) (L 111317 17067426224186 111317 111317) (L 17350658483412 8313701114325004 17350658483412 17350658483412)) (N (L 42281609 28505319478 31998401616 42281609) (L 42966744112 8737566608087080 42966744112 42966744112) (L 15491736383648 15420836846668 15491736383648 15491736383648) (L 13449173917023294 31712139276 13449173917023294 13449173917023294)) (N (L 15690632610948 13765120637980 15690632610948 15690632610948) (L 31327621769 7471891813004332 31327621769 31327621769) (L 6489413298764681256 29973626916 6489413298764681256 6489413298764681256) (L 214327 26345506836 214327 214327))) (N (N (L 9703941 217465 16243072489508 9703941) (L 25413638797 32241653788 25413638797 25413638797) (L 15725791765 14181197182006 15725791765 15725791765) (L 15195757105 6274243931687944 15195757105 15195757105)) (N (L 45161098 51204136 27963465776 45161098) (L 25685227179 17475986549790 25685227179 25685227179) (L 114397 8953348182564922 114397 114397) (L 13237654830239832 6274107029604364 13237654830239832 13237654830239832)) (N (L 49102491 17067437518906 49102491 49102491) (L 13288409751712 6768203829113896 13288409751712 13288409751712) (L 120483 8741145926484052 120483 120483) (L 208131 23928005646 208131 208131)) (N (L 14105727527 15415736553500 14105727527 14105727527) (L 14651005453 8458840945240108 14651005453 14651005453) (L 8742248285587656 55396388 8742248285587656 8742248285587656) (L 200005 16789606033444 200005 200005))) (N (N (L 6907426824589445 217471 8315628749348902 6907426824589445) (L 15179471401 17347405463580 15179471401 15179471401) (L 45591 27669338166 45591 45591) (L 32408707761 23926432776 32408707761 32408707761)) (N (L 21241353 26217584684 25548061746 21241353) (L 8809174868251802 8457464676646942 8809174868251802 8809174868251802) (L 25475669 7473268886903872 25475669 25475669) (L 32831083 8596687921632268 32831083 32831083)) (N (L 25677872795 26894702664 25677872795 25677872795) (L 15694935983236 7895890450753576 15694935983236 15694935983236) (L 61196965 8954181137791096 61196965 61196965) (L 220445 13078214245396 220445 220445)) (N (L 46486181 52465692 46486181 46486181) (L 32132931271 66649142 32132931271 32132931271) (L 65918635 28374562896 65918635 65918635) (L 221519 13080364874800 221519 221519))) (N (N (L 44372615 51157020 8597104265027626 44372615) (L 32262677160 8455815409192990 32262677160 32262677160) (L 114375 17347405463606 114375 114375) (L 31779443 31979527176 31779443 31779443)) (N (L 22297109 54101582 61962348 22297109) (L 17062723103 8739901728136222 17062723103 17062723103) (L 65119 8883529998987328 65119 65119) (L 26130210416732 14318920835084 26130210416732 26130210416732)) (N (L 20003 17483252431956 20003 20003) (L 5912387943877872708 30109909036 5912387943877872708 5912387943877872708) (L 64872167 14526153000972 64872167 64872167) (L 197931 6908251439390740 197931 197931)) (N (L 25144153739 33317481500 25144153739 25144153739) (L 13040393801 33336389696 13040393801 13040393801) (L 32408717997 5005819820644360 32408717997 32408717997) (L 215393 14319999819844 215393 215393)))) (N (N (N (L 71303 197999 22860026916 71303) (L 25413638827 17343110479900 25413638827 25413638827) (L 30119664840 32271032416 30119664840 30119664840) (L 34288819919 12116138418184 34288819919 34288819919)) (N (L 7608843 13770109259806 13494296545328 7608843) (L 10915271640894486 33327476766 10915271640894486 10915271640894486) (L 65385161 8739905486232634 65385161 65385161) (L 126583 11703822603276 126583 126583)) (N (L 111253 33874049078 32810002536 111253) (L 42966744112 44079144 42966744112 42966744112) (L 54887 17070915889228 54887 54887) (L 34291445487 19901458446 34291445487 34291445487)) (N (L 10351220159693830 15414394371100 10351220159693830 10351220159693830) (L 8177644761352328 7261747651579948 8177644761352328 8177644761352328) (L 33481412297 28371402820 33481412297 33481412297) (L 219451 31714236436 219451 219451))) (N (N (L 9710085 201607 8175853064191012 9710085) (L 31859235493 14596199980060 31859235493 31859235493) (L 6128983214008076308 13769684058166 6128983214008076308 6128983214008076308) (L 15195218481 6204150064894984 15195218481 15195218481)) (N (L 20725263 13770111881256 8601228238968880 20725263) (L 25416259227 7260783699850270 25416259227 25416259227) (L 113307 13769685110848 113307 113307) (L 25854794584152 22048425996 25854794584152 25854794584152)) (N (L 19520230533132 17480968371258 19520230533132 19520230533132) (L 102083 8738528680768552 102083 102083) (L 117349 8882982927523924 117349 117349) (L 206093 8386956345506830 206093 206093)) (N (L 14103628297 17477328719900 14103628297 14103628297) (L 5984022775292528652 8742240069410860 5984022775292528652 5984022775292528652) (L 8742248285573288 55399466 8742248285573288 8742248285573288) (L 211273 25276530726 211273 211273))) (N (N (L 37556871 21918923804 23934297126 37556871) (L 15183667753 17486992433180 15183667753 15183667753) (L 48663 34124372022 48663 48663) (L 8495820645179568 15968187240456 8495820645179568 8495820645179568)) (N (L 21258765 17068647837740 31722100786 21258765) (L 34007775917 7472852006637598 34007775917 34007775917) (L 24422989 8880643780942912 24422989 24422989) (L 33355323 6697144131543052 33355323 33355323)) (N (L 25677344399 27700010060 25677344399 25677344399) (L 54366919 8459665042096168 54366919 54366919) (L 64342725 15348101308424 64342725 64342725) (L 217375 12941312149524 217375 217375)) (N (L 61166245 58769436 61166245 61166245) (L 32132404879 28502960186 32132404879 32132404879) (L 16806894157 114364 16806894157 16806894157) (L 217429 46219312 217429 217429))) (N (N (L 52777609 30089954844 23935345706 52777609) (L 25011504274 23126890526 25011504274 25011504274) (L 126615 17488603052086 126615 126615) (L 31779429 5991120222297100 31779429 31779429)) (N (L 77335 63014512 8599305972654142 77335) (L 17062194719 8740314044999710 17062194719 17062194719) (L 130783 15420031539272 130783 130783) (L 34023008957 7331424906542092 34023008957 34023008957)) (N (L 85667 17484863044704 85667 85667) (L 31325523653 34136456236 31325523653 31325523653) (L 60657319 16795909023756 60657319 60657319) (L 208171 6697282644239380 208171 208171)) (N (L 16103487915146 13768878748700 16103487915146 16103487915146) (L 25469519 33338486856 25469519 25469519) (L 8882986311862444 6202088480577544 8882986311862444 8882986311862444) (L 221537 16245755795536 221537 221537)))) (N (N (N (L 75403 216433 23665336356 75403) (L 23264578189 14595394670620 23264578189 23264578189) (L 32271082184 33348972656 32271082184 32271082184) (L 17487022118118 16239307053064 17487022118118 17487022118118)) (N (L 11811341 15419376713758 6909217270168624 11811341) (L 127657 13215362739230 127657 127657) (L 63069 8881055292500026 63069 63069) (L 33353271 13490529011724 33353271 33353271)) (N (L 14864921208968 13426116558906 14864921208968 14864921208968) (L 25954187937 33866971176 25954187937 25954187937) (L 124645 17484844941388 124645 124645) (L 17557085609182 14315163262990 17557085609182 17557085609182)) (N (L 15828072088710 17475986537500 15828072088710 15828072088710) (L 20748875 8950597524426796 20748875 20748875) (L 32407669417 82003 32407669417 32407669417) (L 211265 12116681580580 211265 211265))) (N (N (L 43324037 215421 8599302482993188 43324037) (L 8316454742348964 17482429013020 8316454742348964 8316454742348964) (L 8600134121530564 15418957791286 8600134121530564 8600134121530564) (L 32409246441 12942919622664 32409246441 32409246441)) (N (L 14177456166022 17480963652648 13081980206130 14177456166022) (L 25684694683 8738527338591262 25684694683 25684694683) (L 108235 8880231464079424 108235 108235) (L 65400553 8314938064915468 65400553 65400553)) (N (L 19528687036428 14594751899712 19528687036428 19528687036428) (L 5840188786643076100 7894516061208616 5840188786643076100 5840188786643076100) (L 30726757 8882984538136672 30726757 30726757) (L 216337 8317824551395342 216337 216337)) (N (L 22726658697 23105394716 22726658697 22726658697) (L 106063 52465718 106063 106063) (L 29152811 55402544 29152811 29152811) (L 211277 12254925841450 211277 211277))) (N (N (L 43851399 83484 25544916006 43851399) (L 25950509737 22590017566 25950509737 25950509737) (L 6165082517612825622 17482429013046 6165082517612825622 6165082517612825622) (L 64875251 8316586795498504 64875251 64875251)) (N (L 18702447680520 34358 49903678 18702447680520) (L 33872508076 8950595645378590 33872508076 33872508076) (L 24418845 8881056097806400 24418845 24418845) (L 66451131 8315625259687948 66451131 66451131)) (N (L 7824008820894862 33337176140 7824008820894862 7824008820894862) (L 54365831 8883526777761832 54365831 54365831) (L 118375 21511579148 118375 118375) (L 199973 12941580586004 199973 199973)) (N (L 31319216777 66649116 31319216777 31319216777) (L 8389164252632206 33871689786 8389164252632206 8389164252632206) (L 6561611630829422668 16795923703876 6561611630829422668 6561611630829422668) (L 214359 46743602 214359 214359))) (N (N (L 11278859 32241649180 8175853869497386 11278859) (L 16655124874386 11840976345118 16655124874386 16655124874386) (L 23374409 8738943413551162 23374409 23374409) (L 33484564181 19095624716 33484564181 33484564181)) (N (L 77447 66684542 31993683006 77447) (L 34276212383 8881876168130590 34276212383 34276212383) (L 12391577405141072 8458432386473032 12391577405141072 12391577405141072) (L 17419646130396 8316999649232908 17419646130396 17419646130396)) (N (L 11817509 17350645315704 11817509 11817509) (L 31325523593 14591636565036 31325523593 31325523593) (L 16270021193 28369296398 16270021193 16270021193) (L 203057 14318922932244 203057 203057)) (N (L 6588487205 15418152481820 6588487205 6588487205) (L 21273161 62971980 21273161 21273161) (L 17349582637228 18826139656 17349582637228 17349582637228) (L 207203 61948012 207203 207203))))) (N (N (N (N (L 5639 207209 6696460157996068 5639) (L 14641550861 13769684058140 14641550861 14641550861) (L 25469513 30118821966 25469513 25469513) (L 6597710796861000782 19094576136 6597710796861000782 6597710796861000782)) (N (L 53287563 11566791020574 8601227433662506 53287563) (L 41369494564 25005945886 41369494564 41369494564) (L 59093717 14593515624506 59093717 59093717) (L 34021427925 12939162560524 34021427925 34021427925)) (N (L 42282633 26886311990 32800565316 42282633) (L 17480567059614 8883525435584542 17480567059614 17480567059614) (L 30255981217 8742243827507272 30255981217 30255981217) (L 17418838718652 8319473550413836 17418838718652 17418838718652)) (N (L 11842341913732 21220572188 11842341913732 11842341913732) (L 31325522569 7049679344792620 31325522569 31325522569) (L 6489413298765219880 55388180 6489413298765219880 6489413298765219880) (L 220469 7331425980283924 220469 220469))) (N (N (L 6836920372497540 213369 23933772836 6836920372497540) (L 25413638821 27669338140 25413638821 25413638821) (L 108179 34157427836 108179 108179) (L 123505 8174062599686152 123505 123505)) (N (L 23122482308 17476666063902 8317004481071152 23122482308) (L 11056284949042202 16513910205470 11056284949042202 11056284949042202) (L 38427 8952248670928954 38427 38427) (L 66973415 42014732 66973415 66973415)) (N (L 15482395 15419384053818 15482395 15482395) (L 50690721 14591099694120 50690721 50690721) (L 118467 8459670142369870 118467 118467) (L 199555 7330463102296078 199555 199555)) (N (L 5513169417 13766462820380 5513169417 5513169417) (L 14649955909 8739903607184428 14649955909 14649955909) (L 33483510441 15971281588260 33483510441 33483510441) (L 220481 14315704852516 220481 220481))) (N (N (L 43330181 211867 6204154091426854 43330181) (L 90673 17483234322460 90673 90673) (L 45651 14183076237366 45651 45651) (L 32409232049 12943188059144 32409232049 32409232049)) (N (L 12852749 12804950881324 16792831977522 12852749) (L 8809175004832922 7261196016713758 8809175004832922 8809175004832922) (L 128667 17068231530560 128667 128667) (L 128635 6907838048785420 128635 128635)) (N (L 10069198377856014 17480559688768 10069198377856014 10069198377856014) (L 30791797381 14591099705384 30791797381 30791797381) (L 62247653 8883536441438320 62247653 62247653) (L 215325 11703824700436 215325 215325)) (N (L 44387977 27676 44387977 44387977) (L 6020685853350202382 62971958 6020685853350202382 6020685853350202382) (L 65920747 16246163167282 65920747 65920747) (L 213327 16790411339818 213327 213327))) (N (N (L 70153 25812566044 6908254392180778 70153) (L 16518490708136 11566098436126 16518490708136 16518490708136) (L 111255 17483234322486 111255 111255) (L 8813030826419378 27952979976 8813030826419378 8813030826419378)) (N (L 47003283 51216448 16245763135568 47003283) (L 17062723131 17475986561054 17062723131 17062723131) (L 33881701076 8952249476235328 33881701076 33881701076) (L 65918651 8315762698642444 65918651 65918651)) (N (L 59081377 16521179750484 59081377 59081377) (L 10890807817 45127724 10890807817 10890807817) (L 64869095 14523468636172 64869095 64869095) (L 200999 22855832596 200999 200999)) (N (L 10492234943190562 28476206108 10492234943190562 10492234943190562) (L 13040393805 28504533056 13040393805 13040393805) (L 32408721069 61980268 32408721069 32408721069) (L 207763 16380778830910 207763 207763)))) (N (N (N (L 75397 203117 6274522567693348 75397) (L 14641547789 15418957791260 14641547789 14641547789) (L 32401366729 33341632596 32401366729 32401366729) (L 32409245391 19899885576 32409245391 32409245391)) (N (L 44906123 26213903390 8315767530480688 44906123) (L 10911423350197270 28495620126 10911423350197270 10911423350197270) (L 59093705 17479744657466 59093705 59093705) (L 17075377129684 19900934156 17075377129684 17075377129684)) (N (L 82581 30115938358 32803711056 82581) (L 42966744112 44067880 42966744112 42966744112) (L 15491736379552 16520352668748 15491736379552 15491736379552) (L 13449173914926142 31980575756 13449173914926142 13449173914926142)) (N (L 15691169481860 21226339356 15691169481860 15691169481860) (L 8177645701663940 7894104281216044 8177645701663940 8177645701663940) (L 33483510503 29974151206 33483510503 33483510503) (L 219447 8599300335509524 219447 219447))) (N (N (L 18092549 219513 16792828307492 18092549) (L 31859237549 33317492764 31859237549 31859237549) (L 6128983214411523140 15418152481846 6128983214411523140 6128983214411523140) (L 15195755057 6696456399899656 15195755057 15195755057)) (N (L 23122482308 26216524840 8319478382252080 23122482308) (L 25685227163 6768202486936606 25685227163 25685227163) (L 113363 8883529193680954 113363 113363) (L 25854794590312 12941310052364 25854794590312 25854794590312)) (N (L 49100435 17068651507770 49100435 49100435) (L 99907 12804391203880 99907 99907) (L 124611 8881883415887956 124611 124611) (L 209815 13494287632398 209815 209815)) (N (L 14103629321 16515252375580 14103629321 14103629321) (L 12502469133 8459665578967084 12502469133 12502469133) (L 8742248285587624 58542116 8742248285587624 8742248285587624) (L 202053 43073572 202053 202053))) (N (N (L 69127 219519 23665860646 69127) (L 17064493 17484844941340 17064493 17064493) (L 42567 32241653814 42567 42567) (L 32407659185 13081969196040 32407659185 32407659185)) (N (L 21258767 14591657289772 8599304362041394 21258767) (L 25953662637 8738939655454750 25953662637 25953662637) (L 25475661 7895481355115584 25475661 25475661) (L 32831035 22853735436 32831035 32831035)) (N (L 21650812559 14183106911304 21650812559 21650812559) (L 15696546595972 8458840408369192 15696546595972 15696546595972) (L 64346853 14521856968712 64346853 64346853) (L 210207 16239310198804 210207 210207)) (N (L 23800924809 38940 23800924809 23800924809) (L 28105870991 25818595386 28105870991 28105870991) (L 61707947 31193921640 61707947 61707947) (L 211285 13492681738288 211285 211285))) (N (N (L 52761223 27691621404 23666909226 52761223) (L 16518490708136 8737290388000798 16518490708136 16518490708136) (L 126687 17484844941366 126687 126687) (L 30729813 32784836616 30729813 30729813)) (N (L 55913107 55658068 62486638 55913107) (L 8471211551 8880639217540126 8471211551 8471211551) (L 48671 8953898743689280 48671 48671) (L 26130210412636 16243066198028 26130210412636 26130210412636)) (N (L 22051 16522790363232 22051 22051) (L 5911824443228325896 32257400876 5911824443228325896 5911824443228325896) (L 62770887 15350786721804 62770887 62770887) (L 199979 8315626333429780 199979 199979)) (N (L 31590275755 33855400988 31590275755 31590275755) (L 15187877449 33873262656 15187877449 15187877449) (L 34020383405 5216926054750216 34020383405 34020383405) (L 217441 16244145182788 217441 217441)))) (N (N (N (L 75399 203119 12942926962724 75399) (L 23801976461 17480549957660 23801976461 23801976461) (L 32267148488 33344778336 32267148488 32267148488) (L 34288293583 25274945544 34288293583 34288293583)) (N (L 20191755 26213914654 14318930272304 20191755) (L 98985 33864349726 98985 98985) (L 111305 8880642975636538 111305 111305) (L 33354359 12116139466764 33354359 33354359)) (N (L 82569 34134096950 32005741676 82569) (L 83919408 30108860456 83919408 83919408) (L 6381115388755739682 16522768597068 6381115388755739682 6381115388755739682) (L 34291445439 11291506264078 34291445439 34291445439)) (N (L 31048683143 16513910193180 31048683143 31048683143) (L 8177645701663880 7895066353897516 8177645701663880 8177645701663880) (L 33481412265 31197053032 33481412265 33481412265) (L 220475 32787982356 220475 220475))) (N (N (L 18106885 211325 8598065532402724 18106885) (L 31855037069 16520352668700 31855037069 31855037069) (L 32940337813 25789759542 32940337813 32940337813) (L 12955629021863984 6696731277808648 12955629021863984 12955629021863984)) (N (L 27824823947 14594745608232 31721576496 27824823947) (L 33738290859 7471889933956126 33738290859 33738290859) (L 114387 7895069038252096 114387 114387) (L 25854794059864 5992769489751052 25854794059864 25854794059864)) (N (L 9998687764228108 13770118172736 9998687764228108 9998687764228108) (L 104131 8879266170172456 104131 104131) (L 28627557 8883532683341908 28627557 28627557) (L 211217 25538624526 211217 211217)) (N (L 14105727497 45111324 14105727497 14105727497) (L 5984585725245949964 8953896059334700 5984585725245949964 5984585725245949964) (L 8742248285049000 28369313840 8742248285049000 8742248285049000) (L 213321 14315973287974 213321 213321))) (N (N (L 43848327 26213891100 13081977060390 43848327) (L 29647401 17350626701340 29647401 29647401) (L 60999 14596199980086 60999 60999) (L 16593399685296 49352712 16593399685296 16593399685296)) (N (L 21258761 17480964701228 31990537266 21258761) (L 25819444396 8458014432464926 25819444396 25819444396) (L 32815701 7895893671979072 32815701 32815701) (L 66976507 6908250365648908 66976507 66976507)) (N (L 7821947101064334 28505319500 7821947101064334 7821947101064334) (L 60658375 8741140020903976 60658375 60658375) (L 64342693 15971274248200 64342693 64342693) (L 218399 6696320571557908 218399 218399)) (N (L 31317117577 62971932 31317117577 31317117577) (L 32132402831 30113579066 32132402831 32132402831) (L 16806894125 15972899016766 16806894125 16806894125) (L 218453 25279676466 218453 218453))) (N (N (L 13766479907972 30089971228 16243074062378 13766479907972) (L 32529540770 6556134180149278 32529540770 32529540770) (L 8670640303869078 13219123986490 8670640303869078 8670640303869078) (L 31779413 6202226456402956 31779413 31779413)) (N (L 14433815 65111672 27967135806 14433815) (L 11197297449266206 8881051534403614 11197297449266206 11197297449266206) (L 114335 16519547361352 114335 114335) (L 34021432029 8598062311177228 34021432029 34021432029)) (N (L 87715 17074693664880 87715 87715) (L 27030030985 12804923354156 27030030985 27030030985) (L 8671741968485542 36742668 8671741968485542 8671741968485542) (L 216365 7330601346556948 216365 216365)) (N (L 8245948021818506 24984450076 8245948021818506 8245948021818506) (L 29663823 34143796296 29663823 29663823) (L 16524545476780 12938087766024 16524545476780 16524545476780) (L 197987 54607952 197987 197987)))) (N (N (N (L 83595 218023 12943195399204 83595) (L 31855040165 16519547359260 31855040165 31855040165) (L 43603 33885845616 43603 43603) (L 16524813913294 42012680 16524813913294 16524813913294)) (N (L 20199949 16518888349726 7331429738380336 20199949) (L 65110184 13765120650270 65110184 65110184) (L 47643 8951424037201978 47643 47643) (L 65400563 14315162738700 65400563 65400563)) (N (L 79387 25007265850 79387 79387) (L 50691761 34135407656 50691761 50691761) (L 117443 17074673999948 117443 117443) (L 17557085600958 16789064443918 17557085600958 17557085600958)) (N (L 15828072088710 44060700 15828072088710 15828072088710) (L 20223499 15416273442860 20223499 20223499) (L 33481411273 114336 33481411273 33481411273) (L 213313 12254120535076 213313 213313))) (N (N (L 51712645 217469 27960320036 51712645) (L 8315629705185420 15421642156060 8315629705185420 8315629705185420) (L 7755433910044820 17068231524406 7755433910044820 7755433910044820) (L 32409246417 6697143594672136 32409246417 32409246417)) (N (L 27686409350 45172268 13494297069618 27686409350) (L 33738815147 8879264827995166 33738815147 33738815147) (L 128723 8950600208781376 128723 128723) (L 65399529 22316862476 65399529 65399529)) (N (L 81439 15419385626688 81439 81439) (L 5840189336398889988 8457466018824232 5840189336398889988 5840189336398889988) (L 28625477 8953353282838624 28625477 28625477) (L 218385 27954552846 218385 218385)) (N (L 31317118629 15416273426460 31317118629 31317118629) (L 6020685853485732934 38966 6020685853485732934 6020685853485732934) (L 62773995 58548272 62773995 62773995) (L 212301 25277579306 212301 212301))) (N (N (L 52240007 99868 27960844326 52240007) (L 32392960681 11566092668958 32392960681 32392960681) (L 111315 15421642156086 111315 111315) (L 65923827 8598061774306312 65923827 65923827)) (N (L 18702447679496 99894 14320007159876 18702447679496) (L 33873296044 15414394394654 33873296044 33873296044) (L 32815645 8951424842508352 32815645 32815645) (L 66975475 8597100238495756 66975475 66975475)) (N (L 7824008685366414 33874049100 7824008685366414 7824008685366414) (L 8106588688450694 45116460 8106588688450694 8106588688450694) (L 29151847 28361955340 29151847 29151847) (L 202021 8174201649253396 202021 202021)) (N (L 61166217 24979729436 61166217 61166217) (L 8389164252630158 34140126266 8389164252630158 8389164252630158) (L 6561611630829422636 58558532 6561611630829422636 6561611630829422636) (L 210267 26356039748 210267 210267))) (N (N (L 11279883 32263430172 25545964586 11279883) (L 13388309 7259821627168798 13388309 13388309) (L 31765077 8879680902955066 31765077 31765077) (L 34021435093 5780426305054732 34021435093 34021435093)) (N (L 41758355 25007256630 32798992446 41758355) (L 34275686047 8952244912832542 34275686047 34275686047) (L 24202299619416 8739907365280840 24202299619416 24202299619416) (L 17419646130364 26343409676 17419646130364 17419646130364)) (N (L 5263725831013024772 17488084270200 5263725831013024772 5263725831013024772) (L 31327621829 15416273431596 31327621829 31327621829) (L 16270021161 16795909548046 16270021161 16270021161) (L 211253 15968190386196 211253 211253)) (N (L 6588487181 16517668303900 6588487181 6588487181) (L 15192072781 65073228 15192072781 15192072781) (L 122479 11014210853896 122479 122479) (L 209251 62472302 209251 209251))))) (N (N (N (N (L 4650039322884967428 209257 8174203796737060 4650039322884967428) (L 6588484109 25789759516 6588484109 6588484109) (L 29663817 34145369166 29663817 29663817) (L 12886153900119142 5850794512885768 12886153900119142 12886153900119142)) (N (L 40705675 42810398 31720003626 40705675) (L 41369494548 25811255326 41369494548 41369494548) (L 56994505 15418152491066 56994505 56994505) (L 8883537143515348 6695219986180108 8883537143515348 8883537143515348)) (N (L 82583 42768438 31193092176 82583) (L 34141732510 8954169058195486 34141732510 34141732510) (L 15491736383696 8883531072729160 15491736383696 15491736383696) (L 130687 31175266316 130687 130687)) (N (L 15691170269858 12803044293660 15691170269858 15691170269858) (L 31329723081 12804928074796 31329723081 31329723081) (L 6489131342348980264 58533908 6489131342348980264 6489131342348980264) (L 210231 8598063384919060 210231 210231))) (N (N (L 3412485 214393 13081976536100 3412485) (L 23801973389 28476217372 23801973389 23801973389) (L 109141 13219120837686 109141 109141) (L 15195757161 22047377416 15195757161 15195757161)) (N (L 37033092 17480961031198 26352846896 37033092) (L 11056284544029722 17063668116510 11056284544029722 11056284544029722) (L 63003 8742241948459066 63003 63003) (L 17488097961190 5992632050796556 17488097961190 17488097961190)) (N (L 41760403 16517681700922 41760403 41760403) (L 25953657505 15415736560680 25953657505 25953657505) (L 124651 8883531878035534 124651 124651) (L 199939 23659569166 199939 199939)) (N (L 14103629349 22568521756 14103629349 14103629349) (L 14651005509 8951009841290284 14651005509 14651005509) (L 32407655081 15972892200996 32407655081 32407655081) (L 222127 15964972306468 222127 222127))) (N (N (L 51718789 213375 8315216432485414 51718789) (L 8737020457 16522768597020 8737020457 8737020457) (L 45639 17344184225846 45639 45639) (L 32408720081 6697281033626632 32408720081 32408720081)) (N (L 21241357 13425307579436 49374258 21241357) (L 8809175004828826 7472302250819614 8809175004828826 8809175004828826) (L 8811378329097370 17343110486080 8811378329097370 8811378329097370) (L 33356411 8174475453420556 33356411 33356411)) (N (L 5155429569463331854 17480969944128 5155429569463331854 5155429569463331854) (L 15696547384002 16515252394024 15696547384002 15696547384002) (L 64344805 8953905186140272 64344805 64344805) (L 217373 12253580518420 217373 217373)) (N (L 61166247 48788508 61166247 61166247) (L 32132931275 65073206 32132931275 32132931275) (L 62772939 55403570 62772939 62772939) (L 215375 44646442 215375 215375))) (N (N (L 19157513 26222821404 8174891796815914 19157513) (L 32258742440 7259546749259806 32258742440 32258742440) (L 108231 16522768597046 108231 108231) (L 125557 8600947992350728 125557 125557)) (N (L 7400970914441363 52528712 54622288 7400970914441363) (L 8740695583 7473264323501086 8740695583 8740695583) (L 49759 8742242753765440 49759 49759) (L 129661 23927481356 129661 129661)) (N (L 30115185310 17070935568468 30115185310 30115185310) (L 14112033289 27693980716 14112033289 14112033289) (L 61198023 14523737072652 61198023 61198023) (L 202023 12942922768404 202023 202023)) (N (L 10492233063875594 30089964572 10492233063875594 10492233063875594) (L 15187877453 30115151936 15187877453 15187877453) (L 34019333805 64071284 34019333805 34019333805) (L 211297 16793095694398 211297 211297)))) (N (N (N (L 83589 207213 12942121653284 83589) (L 10562739784402956 16518473613340 10562739784402956 10562739784402956) (L 32405562063 33878505556 32405562063 32405562063) (L 34288819943 11291504691208 34288819943 34288819943)) (N (L 53302923 13425303909406 23936918576 53302923) (L 10915272581735462 30106239006 10915272581735462 10915272581735462) (L 65389273 7895480549809210 65389273 65389273) (L 17350255036628 11291505739788 17350255036628 17350255036628)) (N (L 76425 32263430198 31736256616 76425) (L 83919422 25008567336 83919422 83919422) (L 15491735330976 17070110579788 15491735330976 15491735330976) (L 13449173378055230 32785885196 13449173378055230 13449173378055230)) (N (L 85543 14177439071260 85543 85543) (L 7614145052117128 8738529217639468 7614145052117128 7614145052117128) (L 32407670473 28366684210 32407670473 32407670473) (L 210235 27956125716 210235 210235))) (N (N (L 9705989 221561 49367076 9705989) (L 31856089741 33855412252 31856089741 31856089741) (L 6128138514200037396 17067426214966 6128138514200037396 6128138514200037396) (L 15195230801 8174200038640648 15195230801 15195230801)) (N (L 45161092 12804414010408 8600953361059888 45161092) (L 25416263339 7049677465744414 25416263339 25416263339) (L 113355 8953897938382906 113355 113355) (L 25854794590296 6696319497816076 25854794590296 25854794590296)) (N (L 49100427 17342315427898 49100427 49100427) (L 35395 7471891276133416 35395 35395) (L 124579 8952252160589908 124579 124579) (L 206089 14318921359374 206089 206089)) (N (L 6587435529 17065010286620 6587435529 6587435529) (L 14649952781 8741140557774892 14649952781 14649952781) (L 8460291869348008 15348109172774 8460291869348008 8460291869348008) (L 206149 11704633152550 206149 206149))) (N (N (L 10228231 221567 12943195923494 10228231) (L 29647405 17074673999900 29647405 29647405) (L 61011 33317492790 61011 61011) (L 16593399697616 13494286059528 16593399697616 16593399697616)) (N (L 12851721 15416291016748 27963990066 12851721) (L 34007775931 8879677144858654 34007775931 34007775931) (L 32817757 8458431312731200 32817757 32817757) (L 33355379 6274931663331340 33355379 33355379)) (N (L 25677872783 17344202864712 25677872783 25677872783) (L 101959 8740315387177000 101959 101959) (L 62245573 15346490689544 62245573 62245573) (L 213279 16789066016788 213279 213279)) (N (L 31319216805 54041628 31319216805 31319216805) (L 32132931215 26892341306 32132931215 32132931215) (L 8812479994762410 96339 8812479994762410 8812479994762410) (L 212309 15966582919216 212309 212309))) (N (N (L 44372613 28496930844 12943196972074 44372613) (L 91699 8878027877404702 91699 91699) (L 126663 17350626701366 126663 126663) (L 16808995413 11014211902476 16808995413 16808995413)) (N (L 55913093 55674452 64059508 55913093) (L 17062196791 7895889108576286 17062196791 17062196791) (L 115423 8954173621598272 115423 115423) (L 26130208839772 16792822016012 26130208839772 26130208839772)) (N (L 26147 17072546181216 26147 26147) (L 5912387943877872648 33331146796 5912387943877872648 5912387943877872648) (L 62770855 15971275296780 62770855 62770855) (L 203051 23661142036 203051 203051)) (N (L 12804953031818 34124360732 12804953031818 12804953031818) (L 21274185 34141699136 21274185 21274185) (L 34019330733 11013942417416 34019330733 34019330733) (L 218465 51462212 218465 218465)))) (N (N (N (L 83591 209263 8174890991509540 83591) (L 31856089771 26863505436 31856089771 31856089771) (L 32271082190 33881651296 32271082190 32271082190) (L 34288291535 13078211099656 34288291535 34288291535)) (N (L 7608837 14590448019486 16243075635248 7608837) (L 65372841 34132786206 65372841 65372841) (L 127705 8458842824288314 127705 127705) (L 31780455 25274947596 31780455 31780455)) (N (L 111265 34142485558 32811051116 111265) (L 50691773 32256352296 50691773 50691773) (L 118501 17072526508108 118501 118501) (L 34291441343 12116139991054 34291441343 34291441343)) (N (L 22592439430 17063668104220 22592439430 22592439430) (L 8177645701662856 8458016311513132 8177645701662856 8177645701662856) (L 31333388969 31730778220 31333388969 31333388969) (L 203071 11429486808100 203071 203071))) (N (N (L 37032581 212349 25544391716 37032581) (L 31859235469 17070110579740 31859235469 31859235469) (L 32941386389 14182002491446 32941386389 32941386389) (L 12955629020815408 8315212405953544 12955629020815408 12955629020815408)) (N (L 27824823943 15419379335208 31990012976 27824823943) (L 25684698795 7894102402167838 25684698795 25684698795) (L 128735 8458018995867712 128735 128735) (L 33485089513 6203875723856908 33485089513 33485089513)) (N (L 19528687039508 25812572224 19528687039508 19528687039508) (L 100933 8949634914874408 100933 100933) (L 27576901 8953901428043860 27576901 27576901) (L 213265 7331837491841038 213265 213265)) (N (L 23800925861 23099627548 23800925861 23800925861) (L 5984586550283113484 48788534 5984586550283113484 5984586550283113484) (L 29153899 29979926576 29153899 29153899) (L 214345 43597862 214345 214345))) (N (N (L 52236935 26216517660 49368102 52236935) (L 29655601 17488066179100 29655601 29655601) (L 36375 17070110579766 36375 36375) (L 16593130201264 6909211901459464 16593130201264 16593130201264)) (N (L 18702438766600 27683 32795846706 18702438766600) (L 33873296058 8739489411272734 33873296058 33873296058) (L 24422941 8458843629594688 24422941 24422941) (L 66451187 7330462833860620 66451187 66451187)) (N (L 7824008820896918 30115938380 7824008820896918 7824008820896918) (L 52792967 8881877510307880 52792967 52792967) (L 60132005 15972884860936 60132005 60132005) (L 220447 7329639273875476 220447 220447)) (N (L 46486153 65073180 46486153 46486153) (L 8389164252632262 32261070906 8389164252632262 8389164252632262) (L 15195216429 55409726 15195216429 15195216429) (L 221525 13080633310258 221525 221525))) (N (N (L 71179 30115938332 49370154 71179) (L 32527697042 6767240414255134 32527697042 32527697042) (L 111193 7472306008916026 111193 111193) (L 32827989 7328126371634188 32827989 32827989)) (N (L 77459 66143868 31188373566 77459) (L 25954186911 8951420279105566 25954186911 25954186911) (L 115297 17069305272392 115297 115297) (L 34021431997 25538100236 34021431997 34021431997)) (N (L 91811 17349571573872 91811 91811) (L 31327621831 23105399852 31327621831 31327621831) (L 119401 55384076 119401 119401) (L 198961 23929578516 198961 198961)) (N (L 16105366963338 14181197181980 16105366963338 16105366963338) (L 13040392777 55617612 13040392777 13040392777) (L 17349582640300 6694669693491208 17349582640300 17349582640300) (L 200035 60899432 200035 200035)))) (N (N (N (L 99979 219505 6697284791723044 99979) (L 25412589197 17069305270300 25412589197 25412589197) (L 109267 34154282096 109267 109267) (L 17487022118094 5851894024521736 17487022118094 17487022118094)) (N (L 20208141 17068644167710 8175854674803760 20208141) (L 95803 21226351646 95803 95803) (L 42571 8459667458015290 42571 42571) (L 66974455 15964430192652 66974455 66974455)) (N (L 8141339 26221254714 8141339 8141339) (L 50691745 12804386483240 50691745 50691745) (L 117411 17486992433228 117411 117411) (L 17557083503806 42015758 17557083503806 17557083503806)) (N (L 30913938566 22562754588 30913938566 30913938566) (L 61710027 17065547175980 61710027 61710027) (L 33481411241 15346766466084 33481411241 33481411241) (L 215361 25276006436 215361 215361))) (N (N (L 39131781 219517 31181557796 39131781) (L 8316454742348940 16521157978140 8316454742348940 8316454742348940) (L 8600134121530516 17343110479926 8600134121530516 8600134121530516) (L 32409246385 8174887233413128 32409246385 32409246385)) (N (L 27690344074 51206188 14318930796594 27690344074) (L 33737762475 8949633572697118 33737762475 33737762475) (L 108187 14182002497600 108187 108187) (L 65399513 6204150601765900 65399513 65399513)) (N (L 10069194215795726 16518897262656 10069194215795726 10069194215795726) (L 5840189336935760900 8879678487035944 5840189336935760900 5840189336935760900) (L 28625445 8883534293954656 28625445 28625445) (L 220433 31981100046 220433 220433)) (N (L 46486183 16515789248540 46486183 46486183) (L 6020121941324106766 54041654 6020121941324106766 6020121941324106766) (L 65919723 14526162962482 65919723 65919723) (L 216397 13491876431914 216397 216397))) (N (N (L 43855495 42757148 32792700966 43855495) (L 32397157037 6555859302240286 32397157037 32397157037) (L 114393 16521157978166 114393 114393) (L 64349875 25537051656 64349875 64349875)) (N (L 13380115 48842298 15969274613828 13380115) (L 97855 16513910216734 97855 97855) (L 59095765 8459668263321664 59095765 59095765) (L 66975467 23659044876 66975467 66975467)) (N (L 50676383 34134096972 50676383 50676383) (L 102985 25009615916 102985 102985) (L 27577895 29972568076 27577895 27577895) (L 207141 22318959636 207141 207141)) (N (L 8174891678910600 25786608668 8174891678910600 8174891678910600) (L 8389164117101710 26893914176 8389164117101710 8389164117101710) (L 6561189211801688108 16798746208360 6561189211801688108 6561189211801688108) (L 212315 31724748908 212315 212315))) (N (N (L 37558923 33337176092 8317003675764778 37558923) (L 30696997 8737565265909790 30696997 30696997) (L 25473609 7261749530628154 25473609 25473609) (L 34022484709 5850795049756684 34022484709 34022484709)) (N (L 41758343 26221245494 27968708676 41758343) (L 25819968670 8742238190362654 25819968670 25819968670) (L 24202299619408 7895894745720904 24202299619408 24202299619408) (L 17419646122172 8317824282959884 17419646122172 17419646122172)) (N (L 23264053893 17488621141116 23264053893 23264053893) (L 28104297097 16515789253676 28104297097 28104297097) (L 15194165801 28361959444 15194165801 15194165801) (L 212277 16243068295188 212277 212277)) (N (L 14642600491 17067426214940 14642600491 14642600491) (L 25469517 66123852 25469517 25469517) (L 17075330639 6202225919532040 17075330639 17075330639) (L 199017 64045172 199017 199017))))))
set_option maxRecDepth 524288 in
private def branch1part0 : Prog := (q (q (q (q (packedGroup 6 0x94ec9e617d82ae2628e3993ae4ea3a6653736f8dba29864872118dba332636320fa3613aaceaa921862194cc9e637085fa391652f20f887d94acf469138285949c83e21d65233f88fdd947c1c2139651b93789f9945c24609b65132708dfd918cb3291862e72b18a8a8b9650f055a50b04e9de1941c89627e65030869f0593fc4e286364f334f89e633c8cfe36aa4f191bc83a91b64fb3668dd593dc4e285d64f338da4ef3058c1e29864e7275a4e593ad08a3f3647f275a47d939c9fa3f3908a91fce9a421a47d920c9ba92064c7277a4c5938e252937c61e936cfde921cfe23d14f9f9218f9d935cfce934d08a42164cf2758d361748e15925c1d692564cb2758d361798e15920c5d692064c724489be28564c3385a4bf421908a92ecf3618764b70928d9a27681ea13885da1518f2241c8e9e0a064b334d85d29236473277a47192bc6a61ca64ab41c906d929c9da171824a0a064a341d8fa2218649f3f4a2513dad0723da649b375a2ce8944fa34148fa1925c9ae924c83a23c88622c5a251923c9d6363a42a385a48b41ba48741c908d920c9d6363a42a41b90723a7908e91fc28222c8e1591ecdc234fa47727985f238e6473247a44591bc8623e890523a2826d91acac638d646737589fa8b3e2ce41b646334f89e62c68a6236f8c1638d645f20f8d062e28a61916c94e375645733c8cfe29864533d1a256913cfe23aa644b41c8e85911c9c22856443357a43f3f78fe2416643b173a27690dc61e90cce9a90bd08a3cd642b3638dd5909c23e89d826e908ce9a907d08a3a0641b07ca26d2fdc9de2fd641709482ad0bec06a0be47431d0a2b52b9c1068ce4ae32b98ae223a64138f18cbe0118a610cec2e62b98339903c07e056640b0418149901ca8a2d664032a38b598ffca8a2fa63fb2a68bf1057c11a2634157055801605763f72e183e18fcc5c653963ef2a98d118facad20e1a38d8f9c17202c88e92dac8c22318b698f8cac630d63df03e83cd8f6c9be21f63d704483e58f4e24605663cf3b58eb18f2c01205c63c70bb8cbe13b4f5f3f28f5d8f0cdee16e63bf2dc8bc18eec63a13563b71ab80498ecc65e21586798d4ceb68d484b18ebc90e23a4873023887207863ab1b98b5d8b9cc762d7433b0308339410c08e8b950074109005096c25e09680498e9cede394a32d8e8ca4e30d4e4f393800d0a9c2a605c501b2ae8c5a2c24e0b410901937ecdfa2588e091a6c6621a6639f2b18b5d8e6cac62d663972ee84b28d490158e4c2e202084620c24e4b2dc82da392638f02d83358d4d0663bc633f0cb83320098a420fb4e4b03d875e392502300a81e1404c2e28cf4e4b2ef9012392a351396ce5a4084ec74188ec58e2c0f61d7a3360f44ecf0b880922ab8315394ce523b34ffb28a8e5a3fe638719980ba1ea8ada1ae63832dc83c98dfcbe28decb7e2e0898d8ddc4b23b190623bb63730b88aaa32f831a00684ed8dbccbe3444edb3b290663b6635f0db82e28db831228b8a328d7636f00480160cd8a420f9636b2e183e58d9c6620248aae1a5636324488813b5d0623b5635f0cd80260f9635b4078e673f28e65398ce628d5d0423d663533b583cd13cccbe13c634f0b880922ab83118d2d01a3aed0423ae63472e6811e0fa63430708cbe15784f18cfcaaa32f84f200683193fcce523fc8a298cecb920f963372efa3333b590624044bf726f890a2844bef2fb8a322fd632f0b680a20c9632b39aa3274228e99060ca9e37d417f05f8026060632332f8d198c7e31e8c899ea1f499f58c8c8021fa99e18c7c80e1fd87de68656170278abe0c94aff5858afe5cc631b047898d8c5c1122e183ed8c4cd2a359a30f189a30b41390523cf4b6b2778a0a38d89821eb4b672da8a2e2d96307277883e24288e9712c3560d19c498c0c9de2478a158aec9e28ae60030b582d20b6a0018bfc10610a81491b9c7021b988e98becb9230e62f72e583e58bccb8a30c4dc73728dc629862ef8a282ba8bac252012472f1aa86ae0cf47231cb88c21c862e719888722a986992e2cb8e2e2898d2c5cfd22c4d0723e74a232c58a222c462e326b885e8b7c26a8b6cfa24148e898b5c9a209a89f68b4ce868b3d0723f45f9b1cd87657d1df460e59f998b2dd1e0e59d298b1c9e623a8e2a26362c30b293118afc91a27788168ad895e28348a722c88a638562bb1a987b98adc6a627788161ec62b33708e3d8abcdb638162ab14c852a5364c432e483ed30fcc422908c3d8a9c9da0928da60a1a2a3385a29f3aa8fe2426629b09185458a5cb9a2634587159811a0fa4583161898a16062932dc8bb98a3caba2dd8c118a2c1fa09382b98a1cc2a05e62832a38b5589fc4ae200a27b04e81b189dc9da08fa25589ccbce2f78a6189bc2560ab626b170a2671388521898c8de231a25f0398725896c4e21436257173a24d894c9ce23c899627e624f07a8281892c99a1ff8765891c102042898d890ca5628c808a0c6623f07084ed88ec2d20be623701f814d) (packedGroup 6 0x5c4a32a5c34f735af96ea3dc96e55bac5ca17097053dccda63dc46df5b094fa1b796f25c94fdf9a386151b7d61253e96c21b78fde5ba8daa23188be38d8c262fe88ee24889165ca975e5d497462c089d21a8973a1f1873619c877a3d986d53f7c92a3f7570b3f9a5163a5cf4e3a54fdf23b89225c2a6be3f7570b9a297295c0c4a21858f4240e8e765d04fdf9ae97091b7d6c253e86de5c08fde5c9d4f25b54fdf3f796dd5c7cbc62984fdf273a5923f78fe23d196be8fc861d5c0e6665b594fa5b096f35b789ce9648fde3f88f465af861e17096b953cc9c296b4f73946889293046df5b094fa58497025cc89e61b7972a5c289c2283a666091881e53c972627685c694a46df5cc89e65b094fa58497362708a0e999881e3dc89da08f86de5c7974a5cf85c68ca46df08f89da1f0974e128a4521b796f15d3c5ce5ae573758494fa5b097025b5573358494fa5b097025d397325cd970a979c9d6979668b9b297195d3d61253e96c29b382469b289de2708a0e99987c22078f7227685c69a289da5d3a5e7369a5e55d3d74e12886df05986dd9b3d71e5c894ea2c0890617584a28c466cb5d797622c0890634a8da6172a6c33599046421d08a2759086385669b277a44553ad71a99994e95c0e6c25bacdaa5b189ce23fa69a34996ea9648b029ad56eb5ba9702170a6c726889ce1878f463f88fde95c669b2798e3a38d85be309a4de23f89a2273a59227d87d65d256eb23f89ce5c7a5922c08fde3f8905a9a696e99b0e6c25cc97365c2890294666c323fa6ba9afd6e6946c9a227385ca94666bb23f89ce5c797229648b0234aa6b790f8d659accda627585de34d8e159abc9a23698246178a4e7939a6ab22588928a866a724b89e636a8d3e93c8e363618c7616a8df99a8cda6177a5819a7c13a74e46df03386dd9a6cd323594f673e18f65217c83a217669704e82719a4c23e978487721d86822fa57435cd974203381b9914e45218565e3276a5e19a3e44a3ce4e732dea5bd1b7c6de06d8f6e4148e715cbcafa2c0972d9a2d74a5cfa32b12881660a1a32a994652b128816694a86159a1cf8639a660b26da60995ac91295a4e87187a4363ce88b241ca4c23a1a6599a0c4a618954fb53ea67f99f96c191bc1d691b667f90e96b999ec1d609b6677140826d99cccce21f666f160825e8cec2ea8ce487f20f89c621f574304e974199ac1d209b624f27685e6893663b238823598ac21a7b754ff9128e6d53ee62a99994e553bc9b698e4fab3f88fa93dcd4fe53b89de584892228384a23dc84da53d815604e9dbd3dcc7c296b881e53c94fa53d80ce1b7813a3dc81ba39fcf4e39f4f874228f85999c9c2998c9de0b08922285636b0baa36998ae62a539665f34fa4f2991cd86921a46198ae64698a665b253893609b66475b596c236da65a98b961213184a2991a145996c5fa5b989a227385be1878f463f88fde27e88928948f3a41c8e8624ba4c2253826e07496d295ac83e95a665720e88fa0758cea26b8861994c13a1f481b11b7cb0224180ce1a887de1b7664f3d28629992c5d218766475ae85d25b96623273a62198ad6c25b5961227389a298aa643273a5923f78fe23d1a63f128862940dd03a40d663b04e827598dcd422c68d8598cc8ea3618b461ae662f2798d3e38e656b340a56998ac4a218a8f463f88fde27f87fe5cf66273f78fe23d18629988e4de96462bb206a2b990dc9da90d661f061827197ecd5e41be5fa41b6433187a432929661b178a2a3275a2a1985e5d635764c3275a4c1984cd8e983cce2919660b04e8269981c6f223a660333e8a61910c9028948cea910658b273899e363a58997fc1d626b8cea91b65fb41c904997dce923f8907d97ccd9a97bcce237562a38a88281968c9e696865eb258896616265e734a85ca93065e33aa8281977c79e05f65db90b8621975cb1241265d333a8d5d973cd2a92365cb092a5c9919c9ce240899e91965cb1488f131518f123c8d0723c865c720e86722164f0f4228f0d970e4d24114fb34228fb222d65bf3518d4a29865bb936862596dc94e932487f245887d96cccce35765af27788222468a0d3d2cf4e3d265ab4258f9340e8f91969e24a2528271968cdaa38e659f04e9d498a7c9da179a29d966c13a75065973388d5d899cd32899659324089a227e658f2738d3236985de962ce1693589f9961c5c21876583138a29989bc9ea17ea26d95fc9062bd8d6527cc8fe20189f195ecd8e932654b167a54995dcbc636c8df591fca960c3641f09ba41e91f656f27aa56d8a7cd8e8a7a24d95cc8fe20289f595bc5ee89b656b271887d941d08a421a4cd3a6cf363d1908a3f88e9a3f7a5060a063db20fa3d93abcf4e3ab65672628dfd958c5223c5d0523c5655f2e9a22d956cd4234e8a618a7e29e932643790d8281955d07241b8dd9954cd8e92f654f369a4bd952cdb637f65473cd8f464228fe23a68fde0a0893a27e64bf174a4be933642f90b9085950cf36186653f13f9f59)) (q (packedGroup 6 0x1d9676f9958cea985676b2518e119d9c94e27567638c9a4d296de5b6893638b242a3899d7ccce94b675b1cf8c1a1eb67572db8a6a2c38bbe3fb90019d4cd8e34a8e119d3cb12216672709582b98cec1128ce62e33a88f8e8b864cb179a726932674b369a74734a89d59d0cb8a1e987459cfc6a61ec673b98d8f7237f67371a8877d3efcb0a3ef90019ccc07a1a4672f03f81599cac91e2876727426a44e0a267232478a0d9c7cb16216671b26889fa08f8fce8c9827d9c5e4d627e4fa73df8fa59c4c99633aa6dd9c3c85e2c4a70b3f489f59c1c1fa012670334aa6ff36389d59bec2aa09586019bde65a37566f32e98c69348caa61a54d173488a3634566ef36985da8a866eb1cd877d9b9c94a1df66e329ca2399b7c9f62c588619b6c1fa07366d72b7833d9b4cb8a30e66cf058877d9b2cba237e66bf36a8e3d964ca921a5658f26ea4f995cc092951caae0c6649b8c98fce280649336a8e3591bd75e38d646b1cd8779917c08e1a564132a4868d8fdc6a61c663df01c807a21e40af02b88e98e2c9be28363831d8877a8cfcf863dd62ef33da45d8b8c9d291a487720f88758b5ca7a8e262c326ba46d8a9c99e92649cf273a5453a6c9ce3a65c4b27aa2ed585c83a8b8508b273a2d541cc9969245067240a58d418c2ee9044e4b1028e49414c5e28a9504f273a5710beca860be503b26ea42940bc9ce96450270baa33d405c2ea8fd500f0b5a3dd3fdc3527124fe30d696153d3c2da8e04e170b0a2c10a1c9da0a14a032738a010c9c2d60c943230b583210f3c2da0f343c70b683c50f4c2da0f443cb0b683c919dc65e19d467b197867919fc65e19f477f274877d218c83a218485b20e8859219c83a21949ff27389fd275c9d6385428f276828d09fc9da09f428b2768289386c9d63864e132758e11388c9d6388478b27487891e1c9d21e1477b27487791e0c9d21e04f2b3d38f293c2cf4e3c24fbb3f88fb939ecfe239e4e933f88e913efd0663ef4e4f4198e4d3d5d0663d54eb74198eb53fbd0664054f7f40e8f7d3bad03a3ba4e7740e8e7522dd05222d4feb414904d3c0d0523c04e5741c8e553ded0723de4eff41c8efd3edd08a3ed4f1f4228f1d3cccf3240b4fcb3cc900d3d8cf323d84e5f3f28e5d28ad06228a4fc7418902528acfea28a4fc33fd8a293efcfee28a49533f189513eecfc22544fb73ee8951395cfbe25448b73ed88b5003ce5600366bb34aa61b369824a98649f327389f19a9c1ea0a0c9da0a049f727389f59a2ccbe970c1c613b652b07c82ad387c9d63876257276a2555d8c9e65d8641727aa415947c2ee947641b27aa419911c9e691163d70baa3d58e3c2e68e34ae70ba8ae58c5c2ea8c563232aaa32113cc2ee13c472f0b9872d8bdc2ea8bd62b3279a2b1310c2ea310431b0b883190c5c2e20c5468f198868d332c84633245870ba8585073c84a073430f0b8830d0c4c2e20c4430b0b883090cfc2e60cf43df0ba83dd286c9de2864a172778a15284c9de2844a0f2778a0d0cdc2e60cd43330b983310cbc2e60cb488720f888521ec83e21e488320f88811d1c66a1d146931988691946c10288d469719886951ecc9e21ec4a1f2778a1d1aec6661ae43ef0ba83ed0f8c2ea0f843eb0ba83e90f9c2ea0f947b727887b51ebc9e21eb47bb27887b91efc9e21ef4e472798e4538dc9e638d4e3f2798e3d13dc2ee13d44ef0bb84ed139c2ee13944eb0bb84e988fc2ee88f42b727a82b50aac9ea0aa42af27a82ad0acc9ea0ac4e3b2798e39390c9e639064a336aa62d921cd4692163eb0b9a3e98d1c2ea8d1635f108a35d8a2c9ea8a2647f07b82350aec9ea0ae62131fe8ba6884646b09f894a1df6453249a3f32d18d858cae5c2357626f2918b595d8cd4a91a575f3428cfa93b57532f1a5bd5d3c9e21a988e95d2c6f623a572333b97215d1c9de24988222874f5b12a8c6d382ce0a3d6574326ea5155c4ccee5c4573708fa29d5ccd07e3e0cfe23e0572320e89ba5c8572b3ea907d3dac6a27e686da3da8f795c9ca962d7572337581d6928571f9758d615c4c9ba91b570307ca26d27ec9ce27e56f334c8d5d5bacd9a91954fb41b8dd553ac9de0b0a419468cd2a36389ba467cce297e8dd5466d04a355518f0b8a47d1b7c6de13296c258494fa16a918e129a131463c6de5b64f7336c8dae29846df3dc892e1b74f6f4148f6d3dcc6de5b094fa5848f7253a8b4653c8d3e3618d0216a8cce36aa62e17f919e463824636a8d3e2798e3626896ea199a6a646688f291b519f46791a29a954eb5b08f721b794fa5848daa34f89e638da62e16a94ea17f96eb07c88ea2568e0231f84a26da54eb36a8d3e2798e363098c1e19986ba00ba6a5463d18a463a6a53dcd6c253e94ea3dc9725540cbd25c754eb58494fa5b08f7253a96ea5d889de2708a0e99987c254085c65c056eb58494fa5b08f7253a85ca5ba961218284a213185aa84856eb5b094fa3dca6665b554eb5c8971a53a89d627789c2283823e175881e) (packedGroup 6 0x7f16a93022809221e6a8f2928a5230e6a8b0cf8d4a2b78e45a4bc1ea34c8902179a92ea33e8ce27e646f380a46e37f6a87160858a09783e53a8c99e27d493f3a98f923a889da05986a222d893e1df6a8324289be2856a7f2518779a9eccbea9dca9a3446a731928a15a9be2723806a6b13a8cc63308e39a99c962259858da98c0120536a5f2b8833da96c90e1ca6a5701f808621e646f36a975291b6a5307e82b60ac81fe8ba6a4f96f8e41a56c082a566a4b03f8179a91ca3613a6477370a475a90cb0ea8fcfca3b06a3b19c89967e68f7a9c26a3709582b1a8cc8ca2388725a8bccea7ff6a2b2938d19a89dfaaa88de9213e9f3d07ec24e07e82ad41cccee41c6a1f1389575a86cc2e19d66db093a6d9a85c24a3668f113c6c5da07aa9ae0928f1a913828da84c5ee0ac66cb357906e377508b13b80360f9412f23c89ae1ff813a27d908a3f4894a3de8b121dba6ca218400f04b800d3c1ccea99581d63c16a0f1e7882da82c06e0536a071cd8781a80e44a09d69ff13b85899dbc8fa9db69fb2f68e01a7dc8fa97f69bba6ba9ba9f469f336d8589a7bc9c2a20e5a236a8d4637fa88238069eb33b98419c1c1fe9c169e719c813aa1169e39a88f22423a6b13c4c4e21768f12a6b69df34c8d2a4f769db9e98a16a75c8c6232a5399e9c96625885f69e9a9d317d8e39985ccde985571f23e971e21869cf2f68df9a72cba63668dd9a71c91a2088a1da70c672337a209985e61621669af07aa9ada6fca4e2fa69bb9138f199bbcd369bb68dba36828da6dccee7c3684b2698672a1269b333896e9a6bc5da89965fb267a5f9a6acfba41f69a734c8fa9a68cbb23764f073c1a25997ecce297e699f2f68485a64e992a68a99e83169a30fd840e761699f1009da1a64e02aa64a01da66c3f6104a0e9a65c40684b69930fe9d59a63c08aa62caaa0c66987a619506178976da61c5de1799509a60c4e27eb697f24d89f9a5ee4d627d69771c386ee23a69732b38aca23a696f2658861a5acaaa3464fa7269876e3e98861a39ca8ea3969670b683f60be6963877a18e13fa05da4de9367f0695fa4189f5a56caa211a8319a55c672217572b5caa429a54c5e65e0632b3388d8e8ca89d5a53cd5ea52e43e27d694734a8d32636694300583e5a4fc672a11693b03e83c5a4de9367ea4a1b2078a19a4dc4fe7cf6933111a369a21c106a21692f24e89368a867af0f68a613eac8fa33789aa9eb4f073ea8f0597ee5fa97c656334da562424692b09189ba09c69277379bfa0679e2da48c6a62068729a47c81227f691b2409089a03c9a2a03691717381ea273861da3bc9a2a3b902da32e8ca1c669138cc83cda43c67277e690b9128271a41d0863f34b172c5a655927e44a92768df091a8dda40c862143cfae3c2850da3fc7fe04e9089a3eccde35768f72498b461c668f326ba252a3bcfd2912a80d9b2ccce9b268eb0758cea9eb4f6392a8dd5003c13a04986763d8800da39ca8a37e4a2b2ae8a29a38cd8e5c868df912826da36e77e1e168d72578a0da34c1060f968cf9d88fcda32c07a1a668c719a898da30e89a27e68bf26589f5a2ecc261eb68b718fa4a1a2cccee93e68af2bb8c6da2ac67286e68a72b1a535a28c8e60ae689f94d8e35a26c5da0928fce8c9a6a5a25cb9a04783e596dcf1a3c5a44e424a5b5a24c24a1788da6939688f0208319a22cd2a357688728c83e52cbcb2e2d08a61a20ca9a346687f2a6a87b2de8a613f0cfc23d78675a1dcdc216267c7059a7c61e0687305981ada1bc16609f686b2e9937530bcf623b04c2b30b8c2a298686794ba52637d81dea18ca9e1a5561719c81d6585685f094816a0aa624f08fa24d9efcbfe363a4d29ef8e1a05885be0ad685b08f8281a15c6ba23a685319ca2019e4c1ea9e4684f059a735a12c85a3e98771a11c9a67e68fa6216633f8cf876da10ce828c98f869f6e7da09f683f9948c561db683b2918d11a0dc67277ea8332a9868d3cac5463ca9081a0bc8fa5c4682ba03a2d227e682732e8d11a08ce7e4205e370599e35a07cdc2391681b2378729a05c6a61eb40d703581f608d66f7912a4aa9bd6813251876da03c23e09b680b94889fd5d4cbd25d468071cd8fb5a00c8c623982359ffc0861a467fb05982859fdc6a291a670f26588f21fb86729c367f302d833d93ae4ea27d67ef36aa7eb34f8e3577cc13a77c67e734da6fd9f8cb3e2985fe32ab86997dacd329105f4b7f89f6a0d39f499f7cf923f667db22b877d9f5c7ca91a67d3176824a9a967cf2ffa7cb1e1878222ba7c7252827d9f0c6a620b67bf9348f863638bfe38488aa1e167bb2de8be99edc66e333a5259ecc66e1d967af98588619eac0861a567a723982ad9cfc81a9cf67a319b81d221e679f2438d061a0a5259e6c76e9e5cf7e3a36793092a6ed9ddcd2a9dd67870558ba69e1678f17ea78b3708e399e1c13a785678338e8e3616f8bfa0a287829dfcf923a9677b22c8d5d9ddcbfe384426b26da44a3de826a9dcc94a))) (q (q (packedGroup 6 0xf9aa652bfd6125cb8afe5d9571b5c683660d39c555c6e0a20d29c915bdd6ee5be96f6422cdaa96891862998a3204b8d4638f8c4a31f84be3808dfa2a9908aa99aa6a837a1867708e4a85e56fb36a96ee461812e5be8e02055842aa999717a9aa18d5becbde055523b5bba5a248e97525be570f80ea0de1009dc15bec3f25bdc52a133523b0fc8a3204b91869688d4636a8e3e3808dfa2aa81565bd908b42292395bdea66a9a9d555bbd1869688d4636a8e3e928a5be2de8e02597cdfa596c9c6346564b592965a7618406756565b102ab01592ddda815840283a56479688d4a14a83314f4c9021fea94d4dcd1fa47fa5bd4dbcc76901410f0a4810e05c524700f8022056523baa1a53d460caa29fc8311457c06601a805e744515b23ca6dd04bd1869688d46928915a271812e28f8d1a0b884dea584f0b053847104bd186137915a97a89c22718f0a9688d4a3518daa38fa4a2460852a0cc915e12f8c7e3218c8a5848dfa3468aaa04ba7a648e96fa138971948ed23a5cf94f65c3a9ba5bb523b1ff9f49457d15a27191824579186137a5ea2708f0a9688d46928865604b8bda11da96a37e412f48e84e24dc970e5c6812e5c5523bab5936e5bb812e5bd518314a9182461a1b5460d182461915e150c54283b518b39f8fe5460d186137915a97a89c227189929688d26460918a5979186a3a518346184de456a5ea27089c6928a01a460aadd462e4a29688d4a461ab0e87451630af82ad457d186137915a97a89c227189929688d4a3518d2636a8e3e928915e195852a0af9162ac3923a462a1d148ee8ea138989a4f498ce04b98bd462d18a5978afa138964a591933e04b964d462e01a811aade08f9182138aaf66305183645812e64c516394f8c422f6803e0418dfa93b8aaa121515f46184de456a5ea2718daa38fa53e1088c4200580360788652a8841bb04e81b9456c4de461a5a22318daa38fa4a2a208e0245682ea39c866221e915e10ba66e94f515f461821a195515b1379186160a5a236a8e3e3808b7a231a4a2a208182ab28d2623489e64578e7200f866a774898e09882be195852a31f91621389222487921a456918243051639688d26928925a596916249190c6460c9a2aba515f0b8803a1379186160a5a236a8e3e3808b7a231a4a2a2081829fc8f0a34991822f6814e11c9dd212d918a1389256596915e491923a266aae9462d20e94290bd460d18213891893c2c4de461a5a223488c636a8e3e92889e60fca66e3c2a88238081822deaafa9fc9ddeab88c7e2fa6ae30fca3d2a645ddf36a8e3e4618e022de82ea0fa803e39c5dd30b2a699491d2464928e71596d24e4948e713c2c4de0fca66e4619dd20558f0a195852a086965a74284fa1409d5a777990b2aa830d596c136ac24f0b0fc815677489c22718992ab884de99b91869688d4a3518d2623788c614a8daa38fa4a2ac48c2631f8c863228dfa3338d1a2a9871a3c2ab1604f991e64087de7754f0b4fa965a64282f63c26b1704f87fe7756b13ac3a1d2597a8eb4fe993e64b991204bc1d604b565f2be96624d0965e240a8e9ac3e8e62d66b0b04f93e9774c4de0fca66e4618daa38fa53e05584e2774ab0a7615dd31509dd2ac2d38aac1c1425de6b03106a01dab8e4a25e384de0fca66eab86aff020830939cd18696888c636a8e3e928a882380818239c666f4618daa38fa66e162690ba428e9dabecb7a2a8a7f20c66af726888f2075826e9128fd227d87fa62751871929185060c9c634281829496af3091a2c1ab5c2ca5be6acf27daa038b482719c2e44a9c24f0b99581d63eb8f0a144518716785a636a8e3e94f91857cac4fe7ca600780d9d66105a081461e5a2169852a191aad68019186ab3859ea80976dabbdff61029f8dab9c5427e363478d18b92161898da80ea02150a0da80984fe104a11237ba10da80e0fa85183f60ff83fa81ba1f2a569deda52e94a359653f2e483e1801e006ab384e296888c69a6859e5ea6007ab384e2167938e801aae6ab3918696889021698646ab589a27e989fa7d68fd213e840ea806007268aae6240aace9688d267f489fa1458fd67db8fea0dca53e357518716785a646196bd5bfc35a8015187ab985a696888c69a68daa38faace13896fa240936e09189a246091863518d2614a9612aba96fe93baaba97f96f5abac9022bea6b627e6ae7928859eab3978eab8e4a213897b1ab7d3fe13893d5a87c39a0c26047a87954d806d94213898d1755e01a75584061009dc9755e0461029d55806e0e2806841a7606adb00d81e1ab5c8e6231830a01d808a08d6ad394981e1ab3c59ea9a9fb5ab2c042011a5bd5c7ccea5c76ac72a8830dab0c07e07867f3007802296f42772b7a7f1099c26624e82752b2caca3536abf24089f9aaec9c62f48d0a37d6ab71e0893227d69232d3a921aacc99a27d416b05b816a0126aaf0559d49aaac086aa9c0fe05365a73f48f7a91289a29696aa3041814daa7c826aa6ccae1e78ca1aa5c62e) (packedGroup 6 0x26fa525ad9c6622968a3a2458d129496b57039ab55ad8cc361ef6b5f0e68311ad6c98a380602f479a00f2ff91f5717c3163fdcdea80b8ff6803835e7176b57198866624a8725ad4c24aad3c5e2ad2c9d6ad1c8b20a06b4315d898da2ed18211d625f24a86621998b4e89767fb36d898d4a9c5e29fe529b1f0a8f64a987ca1fb92994a9d2a61f59295a2ac7c6a2a609319a8666a2e602f37a9c7e80b834a82468f71988666a3d6b3f265aa027bf6b3b0e7aa85acdc91221e6b3310b8be9acbc1d67a46b2b07c88e97a3c1d626ba4257a1de8e13f9e85ac9d27219c9275ac8d2c24a886724b56b1f34aa4412dfd7522f88b7e38d66f3200a6f18fdc81a8fd6b1b26f88799f8c13604e94f5377cb2a9f84dd337489363776b17248a445ac4e4d69ac6b0b6db9a9d5a0d68253085e65906b03021aaf72a7869947bd1ee47c8a61ab2c3de0f88016ab26ae30bb82ea1646933041a931ab7ccca2985aa72e78a613f8c2d63f85a9f6a79aa5ab5ca420f96acb28c8311aa9c1060f76a872a5aa430208311a8ee6268945b6f2b483316d1c60e1625ad36b49b461039b6d6dcc41a6f24e732418e716d3c392a205aaf2908be96a7da9e6ab835e6d35a9f0d89a9d6d0c71603a5aa76d09aa60d99b71392ca7a39269632dc83cd99be96299b5a9f0da9a9da88cade0cc5b5f2ff939d6cfc0b60cb5aa36a89b5e6a9834a6d05aa36a883460d49a9d6a8daa20d79b3da7bd50e05997c5a6dcb6e2ef696b17585e65dc696327989eaa5897ba1759509a58c9e627aa8eb17185ca54b68e702a8335a2fc0aa0cb688302a8ad20cd563325b8956a7e54b752d962a58e961aa4b96319e4cd369e4687317585d21729531a12d52e17397959b7c9de27a82cd99bc9e627aa58b5e6950e17897dd828c09e828650b0e080aa2b78335926c0fa0f3640727889e630f63cb2dd83cd861cc5a860caba2c3617b028a0a1837cb723ac8ed60f260a32b08325827c0a22af8325806c1123105f4b27f8a0224c888e1df5f172d188257bfc8f2a2f5ddf34d88f29625dc32c39d733f28ed1755cc4a30f5d132b7a38d73ec922285451f075a9b5146c51e22c8519724c3f6715c05688e5c532e1842e8f55c438d28bbd70fcaba29caa4268bc05e88e5a0b1bfa36567dc0f60f359e305987e69268285633c90223f9a0962fc06eaa957675d999ea1f59a195fdc7fa5fd589b1f387da67957f71f8880667857671f287ee67d57532de8be15cbc9122718d0294957172fe87bd5c3c7d2a1c56ff218a2da98256fb23da8495bdca8a2a68d853a8c8fe3a856ef23f8a01596c0b6aa251a734c8b02358477b425909a3e4a5221de888e27d5193268a4de27e5187768a02a106a12d460c3e20fb8106121517b01e8a921c286953c2cb862a8843a2fa4aff10d8082056412f9688d46928918604b8dfa3c28afe28e8daa5968e0104bc52a3c28afe198a5a223188de9288daa38f8d4a4db812e45e8a3a2948bea461803200f866a27088e6259916230e918205c87b220d87260118d4610baa6613d845208a821ea895183195822a460412f3c28afe1988022294804600f8a3a04b91869688d4623788c636a8e3e9288c7e2f68c7614a8c7a0f9815a0c4871aa64919213ba1824698b02584518305c872620d87b145ecf0a2bfa5a236a918637f8a5228e8d4a418812e461a18d3c2d17a3c291869688d4a92884b612fab0e4604f0b0ba91860b8801e00e8f0945ed17a0ba91860bb82e204b970e5a2c01e00e81594f4c21e0ef5183461812e0bb82e2454a03a46082e60bb834e82751830bba181422ca9e2a98df939cc7eea8e4deb37a83620d5836a70f4deb5bd83660d39c512bfcdaa46196ee28ca4a238fa5a23518d4a4228e7214a93d24608dea5a28dfe37ea2725d48a9e2bf569f5a7a1315bdd6fe710569f817840e7784aff461852a195a5a223788c62bf822a1c9568b36a918628c852a195a5a235288de23988c638fa4a22a68aa6380a9ee2578966458822a1c9923a30e88361ec8afe11d8486591c1068f2814d2bfd1869688d4636a8e3e92881565cb8afeaa1a53ea6453d3a39a4eeac351833528d46a5a8dfa2dea2724604deb42291869688d4a3518daa38f8dea055a27211d8e022e4810625983ee16284ee457c01a0534deb37a8e732718e7137ad186422812e9688d4a3518daa38f8e724578dea37e523b309882632b515f2dea2724574deb9288dea346848628c915f5cba1a1422d646461a5a23528d462318daa5bb8a66a39818248e96fa42296f689c84b637e8aa62aaa1d24618dfa3338daa38089c226489669688d46349a4a25c5858a88f915e4f48afa5a2834e7ac981a07593ad5a2dd724eb813a68b9a2620497654f4d1864ea93d204e97f54f4dd720d39cfa0759815457d89a5a293d20759eb2457a23a3af8f5e7bf8c5e7c79f1674688361d786be19d53d34d7934e4f493555a2d69e5a293d25a5589b4d696a65a6968e1ff976707591595c5d18604b97155cbc4ee13a8036)) (q (packedGroup 6 0x26cacfe24089fab3e8fd616f8fea3578d269e26cffb72acfab3faa82b6d68430598736a108271b54c4a24ce6cfb338acfa1878f3e225ad51b72edcab689791b72edb6aa0982db71e68e18a6dc33a58f9535acaf62418fea35a88aa95f44a71298629b6cc8fa33aadb19e6c13a9e6aba9b6fc66e1c86db7b6d8d523458ce27ff6db7b6d948690e98c5b6ecba65236db7354aa2f345aa2db6cc23e8b06daf171861db6ac4a21896da716f8625b68c902a456d9f19cad9d421c5d64216d4b1cdad49b67c8fa26988598ebc1f68eb5e4f76f9c860619e4d8c3cb028c4508734a9086225a30db66c4ae6096d670598736b596d9712896a5902c4369026d931289629b63ca9e1a3461b1238619b62cdaab61c5fe38e66cb34ca6c9b60e63a1eb69a326ca9a1b5fc606b5ee1967c484fa81b6d773388cea6966d7309285c6b5c889690d6d73171824a187a436b548f3db5bc81e8e26d6b3fd9611b4ec91a2058a0d1a5e366b4e8695b59c28a9dfad49b58cafa356630f8c38d5db57cb9a1d16d5b12b8629b55c7d27e66d1f059873626c89da09285c63668286b478e9e2288e55b54cfea9de6d4f2fea81db52c7d21df684f1fd8736a136d473cf86298f6c90a8f66d4324686a6205871d8edc6668ed6d3f12696e5b4eca9e11d6d37074ab19b4cc90aa95acb9b4bc13e78568cb20586a6246a8cab0a67b73dead2535acfea3db8d6a9ed86d5b4ac4ae60e6d27200813e2eb876d2dacc262078a1a2da8a0db47c9dab476d2393b8e35b47c73605987d2b08827e2268e563a76d1b19b8cceada6d170fda05db44ca8a2d56d0f1238629955c61e90d8f3a253a555b42c5d660c6d073528e45b40cd0a94b6cff1739785b3ec9b2b0c6cf736aa9f9b3cca3e2978d11b3bc082b1a683b28ba8393cacf2a93e6ceb28e8a5a3446ce73388cea6996ce32b88335b37ca3a2928b59b23ca2eb236cdb2928a5a353abf5b35ca3a2928b55b34e9722d56b632928666294866aad86ccf02981716c3db5a6c384fa6e45fe30249fe1b32cc7a38d66c334a8da6178a6c1b31c08a0c565b796d85e61486cc328f8a562fa6cbf0cb833202f8ae1b2ec90a8f68d22ac66cb71bfa3de1a56cb32eb849e04f9db5b2bc11e0fb63af1aba3ada6fca36a6f6cab0b882ea11c477317997851dac76a24c8771b29e9ba6366ca3b2885e217698d9b28d94a1799859b27caf68836c4f17cac4e2854c7312a8afa31c4b832e08a9e2638dca2f865931bea5912e0ca9e2e08be1b26caa20c56c972fb9ff5b24cb862f86c8f2908be1b22ca322938d11b21c1661df6c83b1eaa75b1fcaa6021869922fc8be2636c7b28d8a4e2f859ff23e890667f6c771f2aab1b1ccaa20c66c6f0f5858d9e0c7d29e06c6b2aa83158cacd2a8ca6c6718f9fc5b18cdaa3806c5f27886a68eb6c5b17ca2b19c7c9022668cea9c762cf8b3a4f9b15cbca298523b48e8ca1b14c5be04b67c31c9a7c21c86c4f231a789b12c67287f671f1fb86729c789f5b11caaa3446c4302a833da8aca32a8a6c3f33a886121dc90e21d6c3b8f7823541bd06e3566c3740d8f41a3ac5ce1719861a1ce872a3a957db0cc61e90d8f3a253a4aa97b6c2f004801605c6c2b246881692b63131759086225a311b09c4a21269611b08c736059827e9df877db07c49a18a6c1b175a436253a4c1a04cdda24da811421cd2a17586269788f362539085b05cce2b04cba63746c0f8c9a4d20a1894e9d16c0b092ac07171ab8d40fcf8240f6c0334c8d2a6206bff3388cea66d6bfb0fa8a320c66bf7199884223a6bf32eb8c6991fc916076a47dafbc3a61be8095afaddba2159d05832e0ca10583fa83f60cb852840a8326be707b81cd031c1f60316be3ab1830e2aa8df573fdcbe87b836681b5bdb73f9bda0d49d0598ec8c298e6bdf1ca871e2a48699af6c0a601b80e9af5c92a08d80e614e65d323ea5d1af4d08e3c88545af3c83a2698e55437d0de438804942fd0c242f8049356cd5a2248d69af2cd2a26c8ce29236bc72ff8e1e96aaa05af0d1164468049450d1424518049aefc1f60368235aeecd2a175a48daedcd4613b6bb317285c24f76baf2ff87ce31a6957269a955a33c9a2a336aeb34caae9a72c9b2a724f130928f11aeac9b69a564cb07aa4c99c4c9029c462a733ba2a5acccb86acc59f70fe99f55d9d7f65d9589b1f89899456c9964565c930d79c91a65c3f6a65648308fa481adec9e6ade6ba7363a4cd4dbcac64db516307c91612bfc1062bf6a1f01daa1dae8c1120f742fb0b482f98d0c2ee8d0656f07ca56dac6c90aac65dd32489dd1a76c2c6a766b9f270a721ae6cda6172a745ae5c8faae068b7a2da471a9fcbfea9f8e19a3cc1d6a3c6b9336385d69396b531518f263c8a44e423ab51ae3ceaa0a16b8b0b2aa8195bc2be95b6b873528d4694da4ee38f63af20fa3ad9d0c98e045a7418e0c7368e06b835c4894e5c86b7f09582a9adec842199892e34f88e9addc5c246e6b7333a8ce24b46b6f92aa429adac90a) (packedGroup 6 0xbb4cf868c9aed1a01c99a1ff89fd9a1c9d2266a805994e6869946f3f2718daa37d6f3320f88463476edb0b081f29beaf85b90cb529dac0e6b0a47831e1878222aa76996acd3e8c0a72a2588c8a38d4e231f9aeea3f3ae42bcf478b0a2828622b88b2252894e1e2a5aa388683f1f9af32aad8fcebb667c71cd87d205989b604e823e09fa7c63a78ea63de8e76a0f6f8707c82c20ad6f833708e35bdfcd7a2a3a83a2d84e4f1978eca3d58e4e04a8675bdec01a005855e10c83ea29384f5bddc04e29a875ebdcc6ce19d6f6f15b8c41bdac43ab1c6f6702c80ba08988e9bd8d96e65a880e66f6def2718d0295268cf174a5daae968c317381ea9a4662712ba626a47648f224a48d97ecb868f556e7240a5f95afc9025af96e2b7b8ce23f58fea5bc96b95afd36a5af890204b96e6a3396b95afef62539936a268a8c25af85f25aea92e5b968c3240a8c25ae6f6395b85f65af96ba5b9936abd7c9a241967875b296e2a7196da2fba785bd6c9a227e6c975b28ba63128dceb25659b055a599bcbc5d6bcb6f5717fa4a1bd4cb3a2c9a5359aac24a369a6aa2806f2f934a326bcb6edb0a28286225aed9bbacf868c9aee9aadcea6aad8f922238785bcfc9fe2808932bcf68eb26789fd9f2c1668c98f869b985be3908bfa9f2677f9b98fce9df6873a3aa871469c906469696f23ca96d67fc90267f695723da955aefc92aaef6caf2e6acad98ce63698c56ff26b96fda19c9c6a196b93267ab9124fc7de24f561723d96153dac7c63da62d70b6a2d5bd3cb2636162cf267a2ceb786f4b32f8d1dbd1c17e79e6b4f092a4d28c98da6ad36f1307aaf11bcac5ce17598c99dfc1661f9af2a280893a24c888e0a1a77eb216f43044adfdbcfc8969f16e4324e89fd9f1c166b908781391c1661f9af2a27f85be3f38e468c98f862fea7c5bcec5ce5e36f239d8af21bcdc3861356f331f9a6e5bcbc2860a2894e22956ef20296edbcac7e627fa6e63f36f279b98f35ad1e436187894e3d8cf623ce697f8c9a4d23868e1e253ab45273c5d63cd8f46273a4d2948a97e2296c9b11fac9a11c5d5b1059d59bc8cfce27f6f1f3638dd9792dcee0679e49bc6c84a21184eda9fce1e22aaa7dbc5c5e69b96f1334da2a1bc3cb461c86f0ba029099bc1c03200f866605c87b19b9cf868c981660a2828622ba6e5b0fc902b0f64db9368a01bc0cad635368c7210a8c5bbfc49a06c6efb2048a0165bc80a204996dbbdcada30e6ef3809a0821029d65bbbccea5bc6c3f265ac3dbb9cce233a98c5b9bc5c6b9b67db1f981663e1a32625389469f667cf059a7cd9f1eee61f9a7c5bbac1669f26bf3127abf1bb9c8ae1e16ee33348ff9bb7c7e626689f63f3a3263e1aed5bb6c93a27d6ed71cdaed3059a7d9aadcea68c98f923f3aab5975ccea995a5d6356454b152908d2c5cb168946ecfa5c8b59a0ac1d2a0a6ecb36aaaba5d7a48693b6ec72ff9411bb0cdaaaaeab85bafcccea226ebb94b8886243a365ae1eb8638e454b3c88549baddf5a0d19f6dbace4c2b9eee7a1876d1302281e18a0d762b44a28237d6eaf1069fa1baad3ca19c93c1b29eca66526ea73cc8ed1ba8c1d29456e9f175861dba6c87a348a52d9f5c6a25bb8fce3e1a7d5ba5c08a0c26e9370e9f5a0d29f6dba3c5d64ed6e8b07a85ce0a2409724a81de0256e8789493a168dc9b668d6e839799499b9fc61e34aa4c2b9ecf3a912a659b9dc5c60928e9ab6b6e733a6861db9bc5ce5db68eb175a8e9b9accce8f66e670d4a0a1b98e3269296e5f0bb82ea1606e5b4228699b95cd9a26a8f61b58ed62412ae5392aac151b6c6a21f186d9b93c902b788fd634c8fea9656e4b2a78a9a9496e4733896f1b90cf963ab827db8fe5f637667b33338881648c7369ec59073578d325dc58ff2908be51f5d8fe20187d664858ff63f87e26416e3b416a522b7b6e3733796e9b8cc0a60126e2f188a68e09c6e2b521944219c945db89c93209c6e23173ae1f07aa5e1b86e43a5e46e1726d814209c6b53092ab51b84e43a5e168fb23ea8f9b83c1e690d6e0b12b8621955c5ce07a89b22e9a5554a9c24a4a96bbb26a8cdeaee6e0704d8271b02c166b026c0712b8166b016e031739389b7fc0b605c6dfba95814d025c6868f7aa56aa48095b7dcb6a309881e25789621eb88de38d68132e989ba04e880209c8e8e3a58f7e420a8119fdc7c69fd6df31cda7961d96def240ade1b7ac5d68ca6de726aa4f9ae3c4ae059ab8db72c3a28e4630b8c2861d9a5e696b726db7184adb59a5e696b0c85ce5de6de326789f9b77c99ea53c902a536ddb33aad71993c5ce5e4505f993905db51cf4a3eb6c33338861e3cf8fea9deac3224ea4359dec8969de4d6b35a84aeb516dd71e588e9b74cd6a3cf63ef21ea3ee94b6697184a696b6dc5ae7f16d3726c8dda2518761b3fe5f609c6cfb19bad359a5ecfeb7289b2338abbab3ea46625393b624089fa3f4a44a9a56cfbb72acfab3fadb6aa0ad09b73dfa670e835e7d66cffb728ce2)))) (q (q (q (packedGroup 6 0x3a98f920598bfe1e071232468816a35a815229d08e3a78da6229a4a5c47ca8619e8c2f30b82f9c46c0b605e70fbc3ea955c45c5a6a7e71130b381f29c9710f9c188e9950c5d6ad3a5413aac5c63aaa7d1991cd3e991710b1f9af9dc41ce7e06c710308fa5e218888b23cd8f3a934a44a99689d5c3fc9c695a8d025cb8df6023a861c3ecf9a3e1a7f5b85cd3e9e257335cc8dd9a68ee16253a9a1c3dc25626370f32528fa5c3bc13ac058e6a5c370eb009814dc39c9b604ead55c38cd3e9e36b93271898d97dc23eae4503b97d9039c37cd02c2870db8c9a85940ad02a30470d71af86721fd9d3a9ff9fd5bb5c7d2bb5693f2418cdea4f6de7075a96d462d18a27f4fbb366883a3378fba41fade5a10c23e04e87d2a1070d3c058e812e3cb8e1d14e7b39e8f45b78c896b7870cf2a48d85c32ca2e2b18d1e36170c71e78c3dbb3ca96bb370c32aaacc5bdcca6ebdc70bf0958dc217e858dc09cac22ddb025403cec63b5a32e289900dc2ec3b22d770b70c99d722c266531cda6521df6d070ccaa22b4170b32f6b05dc2bc5fa92870ab26a8cde97370a7363a5da9d170a3aa0821a8f6709fbc6a23e331898dc26eb7a4a34f5b2be8f59040c1020536ef717385c66176ce700b803a05e6c970bb82ea1656bff21184f51b5c76231386d5a66d6f261a554b55c84e2552699733b8f299e1ec265b084921279679689ccee68941170458179579e67e5828cee579667f3388cea57a65d374a8186709550bb9b95061709509398ce6205140af07d80ad815e0567cd6017102a01563fca2e63f60577dc840274a602baff99d633b99b15b7ece66a28cee69856db3388cea60756d75e6950e17697712e2c8ea2e2aef55b4c1f217f56cf34aa5d15b1d6d6539d6c64da82c253982ca99f56cb175823e363a4c222ca4355b1e02a5b7a4725b896ca26c96da9ca9746207aa825b196ce4da96d219c813a23d8f6a0338536584602b5b6892228589229a696e226f96d233788fa4da96cac0fa7861f0881e5b1a9e65b356db5b69cfa270ac965b8601f807a99aa65a0c5807e02a81583fe8076717321a715c25c39e463709317c812db1bc04a096ac6da36c6a21f78166a366e6308f971299e8896b988e8199ec9ae99e708f1faaee9c22c92e34f81f227a82c273e895a258896623aa7ea8e182a9c21c2c2c0f7083268a425c1fc29e05f707b08b820e23a70370e5b035c1dc44aa87707329f841a68b6a130b1aa11c1bc1f20b0ab7d9d9c9c29d948ab3e1a4d291a88aa38457572ec8ba65d5648b922a9c9af4cda617784e2af4a6b16ebdbaeb2fa0b5c1accce40e70675bd8be99d9e766ae76eb334d85d2bac706303083359d9cdaa34facca93c8df59c5e46236ea7e93cacd9a1388f293a6c9029c5ab99273cf362738e9a93488929d9642f90ba6b19aae6aaad38fcdc17cdb61688e01c16c5d6a5fa541c15e52240b63df8f7ae99c14c9be8f7acb9c13c7caaaca6863f34fc31978fc1c12c4b23bd8e5285e63a78e9900dc11cd3e3905aa72b4a38d25dc842211897625e9aa5926cb7292670431d386ca19d4f4f3b58f4dc0fc922287703b2d98a8e9a28cbe2d6a9722438d197d5c4fa1409f55c0dc44a0c366fb03da18b2dc83d1816c33a0cd80be23a4b631c28b6180ee6fa1835ee3009801603a5ea77b89ea6816850280e5ee38629ee213f9f01862c50613ea189c0ccc56a6d702f360870e2d9702b3b48ee6c09c32600283cdc08eaaa62f871da27cc2696fa89d2d8ca922d863b724aa3b601280da1c7701f17d812dc06c2ca73e70173e1a32608faed5b7cc9b68f6ab6a074866eb7c826596dcd3696d6bc71f3abc5ab9dfd2ab99fb58efc4068ef70130d2835e826700f7a884fa7ed700b9f08835c01e05e7c184fa863700372a86ce8706fff1aa872535bca8e35b8d11bfec02a00d817988acc5a318a229bfbc016bfb6bbf004802a078abbdbfdc4e694781c608d6ff3265899a268944dbfbc112b266feb1698df95b9cd325b9694b240a949bf9e44a3f489fd649d8ae649a4b66936b0bac2acbdbf8cece0c58a961c96d63338ad61bf7cd32b77cce2b77671b240a719bf6cd32547952a5b99509462d18a06c6fd717e82569e2a2b2239a33a0ae6fd3087ae9127cc9022bd89f290f8d55bf3c2be07c8d3e94e6fcb851a0b60d583520d1a1ee72fa06ebf1c076bf0ca960c56c3b24581deb0e6fbf32f84e90a3c24a07a85da0a36fbb26c813a9c2a929980c9c6aaea60237d6fb729a8abe1b48c5e2c36fb329b8fe219d8f563b26faf04483edbeac7e6a3a68a399581d63eb8e960995d5b0058179461d18675667439d0a8a1be9c0ceaa2c7f673241ffaa2965a07f82b95afce96420a4292e5d6d65b796be53943eb2e583e9be8ef1a6e36f9fbe6a4d6ae66f9b2408a01b9ac9ba912a4aa5d0a4fa074ae69be5cc269fb6f931eb87b61ad8171acdcd1eacd8d11be3c4320c25187be391861039dd9be3c41a1049da1756e0567569185be2cdaa9446f872e583e1) (packedGroup 6 0xa5fe252a5f8fe5c6cc1f2ade4e5719892ca5cb92ed229c822a3d489b2748e56226ac85227c5ca229889e39571af059860679a71ab19892d65cb92fdc68c662c6871a73ce861d275cd2648b85ca27571a34b8972e4b1719f1988022011803e00c90de5cb9101a31cdb6a316e57a3e8cdeb959049a31c9ea095a8c5c66c9bead9719736aa2f1c64c9de247abf5bf1c3aabf1718f23d97118d2c97a25b88e92eecb6e29f8bba8d29c55ad6c966ad6718b1129909c61c9c69497183167859a2fb6c572f5ac55c5fc9c2283717b3cc8ee5c5dc91e3616f4b2aaaf49afec432157abf9c5cc3a2b1a59f72dc99f5996e582075a659c5bc812228716b3a0aba99b2c9d21cd8fb69b2716701881456f7c18a6f77163b1a8d85a98c0fea98aa49aafd3964e686724e85d5b0788f670049d591dfc0a67b881791b6c6a219c87361b68f661df6a9718faa95935cda69d1a4d6aaf646f91b86625cb715f1389fb591bc91291b6a47a918315c56c13a5be71573408dfdc54c4d276f628336aa281ad4cda6ad4714f19ca14dc3bf12ea0170d304ea8068b48265a1bc7eaa1b6a7f9348f862ff87eaa9f69ab08fa435994c7d2c3b48af05984ae9f188ae994686f17587819efc7ce2e98d8ebc78bfe22a90699b2cf761db478ba6aa9c91e0cbfe1e081661e265db9ef9069386c8fa337a6c9250e5da386493f2078a1d22dc93e22d8942a1b660b08fb0d2982693f04ea93d737c13a737714baa4a989a42c9b604e823ea42a255c51c1d6456713708fa80e9088281c4cc8f2abc450f33a850dc4be2d2aea709708fa24f893a817a058e9dbdce2961655f5f07a9f5dad7ccbe88f626b3c3a269143e656075850dabbc05abdc68db2398daabf5825617ea72638f8596309affaaed427f09f8fce22589f5a29cd3ec11a8a638e6817912aba99cec8ea8e182b98bbe2ee3614f6b19c8f699a8c08e1a465cb06e8e7a18564f708790421c9646f5cb8d02271908a9ce644f0ccaa22352a4918ffe44e9f463b30ad82b2239898aa74632f0cc9b3e0cb8a4a004aa518bcc03e0118262a3162cb206a8157fcc23e5c45fbb9a882463c98e9299e571f075971d7e2c63e04b5f83ab1990a37e571f26b971d7dfc23ea365f7726da8417dcc5c293d5f5f138a5c97d1c9c636aa46d7ccc8228e25e8b33da4ed2dacb6a3099e2f258a7e978ac55213a5dc3be4817d311c7b23115d732638daa8bc5bfb2a4a7a9014dbfa014840a0ffaaee0fc9d727cf9fbac4d9f9175cdf5a75c9d368b2a34d75ce88e8e48aae7d15d3f2af8b0e75ca32d6fec05210283feabb83f27f19bfa7d69d3e74aa3b27e75d3f0e5b0968e49d3d708cfc63045bfb7f1805210283feabb83f26fe86ce7709c228e4830a01d9bdd708c3967085dc37cd9c1e191ab5d748c9169495bfb7f1805210283feabb9bfa7489f368e49d29748dbfa7f18052770840a0fca3920c2b0760c380126f78a2e0cd9d2229dc35a29d5bfb014aaee6fe805a78a9e2e0eb9c1d78bc39678ac3fe7cd9c230e89c256fec0520ffaaee6fe8abe78a8396abb9bfa2af837e7cb5bfb01483feabb9c226fe9e2a0e59dc3abb9f59708c34270880520ffaaee8cb9dc278adf360dc9f61770c3967d65c2329e8eca7fc8ed16fec34229d805210283feabb83f26fe9c220e69d1e78a806e9cb5c230fc9f3674a9e2e01da72d6fec3f27079bde6fe80829cb4a772af86ce0168a7abec8fe22eb9dc1014f12e7df8a7aabb9f322e883f28ff9e8a0e883960e99c227e19f727e080528ef8a767d75e8b7e2830a0c3801a0228a367dd9e8929dd0027a2808229d712fabb9f32951c0920fca54529dcf5629d5f7714084ee7dd4a7701686ce19e884e078803690340530fcaaee7cc8ba27e1a3be0209f72a629f8a29d80523d7900a7d763b32a5a88d7d7c3420dc83a67d79f822af86ce3188b0d014c0520fcaaee7cc8ba27e1a3be020a98a7e28a768ec86ce0e99f81c2dc3a20fcb03701d8309ad7c3ae13140a32af80a2c2d6aef1019f8d8ffc3f26428aaaa23a3fe0e59f858ffc3968ef5ff33d58fca19d8bae2c35fdb2159fdd7efcc928ff5c372afb0b5513dfbe513b12a0fc9fdaa879c361029c217f6d44ec4a83f22a89c3a01dab5d513d44e7efdf8e1009f597dec8de3615e9b3618d3a13b544f5139fbec4a83f2c50544f7deaaeec4ab12ec4c944e2aab035513c40a7a69fe27f6944e7fc5f7b7deb12a0fc839619184c5c50c396ab16aefabb8aaac4a83f20e5830dc4fcdeeb228bf1c4ec13604f9459c4dc3968d371332a8b035abbf12a0fcb12ebae89c6068aaee2fb8c967fa712f0fc808a0e583097efdfbe1029f79749f12e74983f6747712f10383fa7cc712b7e8b1277529fa60fe9f8d513c85604d813e5135fa30fc81557e1df86105840a7dc5f877e183fa7e863bf74a9d420ff9d258ccca7e8cca3bdb89c16608f813612681b239a8e6ebb4a44ab89697f3d2a5858a8c5d6a5f48a3268824604daa0227f489f228889e8a847833ab909e)) (q (packedGroup 6 0x44f888a475890e19889c621ea52633381d297992ce4bc92e6999a6c54b3c53e87d92ce4868efe3cea5854b3c53e87da25a486513f2228fb6472866244f92ce40b89a23f4a44a94581d24b792ea243a4a54bad02e3f98f4ab5692c94b7c9a240b8fd2912a516074a4aa4778246198890e2208cce963abaa4ae52cf24090e243e890ebbe8fd23f5a4aa3fa92ce440a9ca43552cf2408662008804600f8032271a52633392b75bc90bd44fc88a47291d6008804600f803226590fe43e87e212b89fe3f98f4a42f85c218950ff265824640b8fd2912827240b8fe63d2a58604e9211222cfb64728262475913e4b790fe091888a4b387e6acf813a4ad513f09891d64728fb64bd913e4ba52f743f8246008803e53c92f64ada6ee3669ae944fd0fe09192fa0b0ac0644f52fb43f802200f92b63dbc14e967488b2228f6e4b7522326e97423a5908293e4f6f14fb19a87d94f24be92ea12b894336985ca2ff8941222c90e43f82463db92f636692b695387ca222afb93dbc66243f89a2271887a94981d2333a5163a28f0289692211b5c7e27bf8fd63db8fd23de899623f86a21cd86721b5a7d51e2cd9a27487361e266c7254ac06453608307cacd94a5e08278584028434fb74728262475a6c64a58fb642e66ef4ad92f6b47913d3eec9a61cd8fb99b3d10243f86622968a3a4388d0ea704fb79b3802200f814e474a6eec6689b61cd8246274813aaea8e823a38fb63df92d219cb0e59bbc53e87d66cf9b3a6ee97992c19bbc9b6091abaaa108e823a3a4d23dfab9ac39914eac8890ac6682c29a666cf008803e09192b64be89b6a108da644f9aeb0b09ab54a5e6c647590d209189d2008803e4a5814e1cd89b6aea813aa108e824498fb6999929d3edcd9a6ba8fb59b1d1ce47291e242eab769b166ab0599e799a1e0ee84c83fe87564eb091aba9929c9c621e6217ac6a98eada519b375a4aa46661f727989c236aa6668bc5fcb87386367fa5cdf4758a522928c4a2ff8c3220ba2154a6ea8e9fb428f3f3ac75098c53209891d60a3929a737912207cb09a49e87e62759d73bc2a6b1737d27a1f985da9df529b0988532481527700f80320af81f205e82b53a9e4eaa164e571988022011803e00c91325cb9141275c9d643b89ba26bb1a1275c99ea5f4953092824642a489b2628df50a3c2624758532008803e0a3912207c82c2433b09a0918da66ad92710a3c9de481853e274866209e824a059828e3ab889a4a1972e27090ce8bc9276362883a26b89521cd9271226d206059828e3a98f923a7824a36692721cd87d226c8899227c16673742634a6889e27589de3958262171861214f91d600f803248989c28bc817636ab1ad4a6c89e2758e56098824a14f91d627481ea75c87367f2a2569bb929a3a75fcb90e910175cd2ba07a89de092853e270a2f29bb8daa4b0529b27789c28bc8d8a36aabcec6a4f2b34fad85227ce5609891d63ca824a1718022011803e00c90be26e889eb83ab79227cd9a09289d248b889e1cd92113cace5692d8261275ce5609889d6486a43a43b4e5727591d63ca8e56c6c929a4b9921aa7890ed74dccee92c529bc6c81f2008804600f80320b0a4724a6910643e910242f88a68c0a72aae990d643489661f090961cd86a20aa8f929b3529bc6c82c291c929a74d8246008803e6ada4be4845ab7274873626dabaa04e814e3a09ab63ed5d37198802200f92f2229aa824b0814eac8813a74d529b3698d9a4bf4f2b17285c2c6c922d395cc4a27591d62948a4ac6c8c3239592e6486a6b24278f4a9a0853645b4e57c6c82c291c8022011803e00c8e5648b922642f89ba9ef9211395c2c291c853ec6c86123ca92fe4418d9a09189ba4a681d25d09d72395529b91c92fe198ab1a4a692d575ce44a3a58f3a42086223158dd93cac2c214fb1b21848bfe395c6027f24263275861214f91d6008866a210804600f8a4a00c9136277abc21708e5644e8f2a27082628bc9d7236aa1f64534f2b2758f2a42a61f71818bfe87d4f2b00c803e00880464509136af085c23ca9132091929b26aa9953cac662ada90aa333824626e8f29395c046008803200fabc219888a644a912642a89b604e824609c8e8a3a38f023dfb0e619c9132ac6ab6a0748cce89649d747589d69a1866239591465cb91328948fce934861214f8022011803e00caf56a2c914d395d1d6275a686395ae76ade81e6929a3263f3a905395c5c647589d69a1a6aaa2487e24a689963956e77171a4e2c6a6687267ae769a18022011803e00cafaa4538fce934a8b39acabc19a1eb7a0798022011803e00ca686af085c2937afa99a1c5c690c49d7c6c89d5953c7ca9a18fcea3a49d7475a54e2678d9a27a892e07cabf6bea8fce3f4a4d2912a4aa2758dd69ac8ccec6da8b24b571b71988882ba89105953e54e4bf92269ac909a948a907a41a97f2688996c67690747587e627f654f24b89ea07cabf634986625cba54e48b921636985caa41a251953e97e953b1a9) (packedGroup 6 0x9aa911d300c9ee20b803200f817647587e691e8762059913a737914d1d8c7e679e465b47a8a5a01190ee222825619685ee44d8db6167a9fd196d1ca47a914247587e627b86620088a5200f8a4a3ef972ebfc814e196882e30c876227f8fce30092b248485d2a9f4c031f990ba04ea02e7804763008803e05387e64b092f2441813a8039e01196d1ea45091f647a8fbe198972ebfc91d61f989fe3f3a4d219691ba34d85d2387465b47a8fbe198972ebfc91d61f989fe3f98f4a3f48f7a3f3a4d23128c06300916646e85d2933adaa2518d9e474865a4288761459d1ea008803e05391d61f989ee0118032459921242f813a7819f16783516747591ea198972ebfc87e627f8fe63d285d2b6a91d247a802200f814e198972e47587e627b91762d18b4a2099166b12916945dde0e04e90b93efd1ea43b91351d8cfbe29b8a6a1d8516f4bf9cde4bb5143c38888943fd2b273792c127cc1f200f803227c50ef475826243b899e1f989fe3f3a4d243f513f249872543ff0e209589ea24b81f2afd8d2607c803e00c817a0ae85be9bf91f543bc99e48f88a23f4a44a3dea4aa43190e3198813ac39abaa099894e0748dd633388568d8924142bc14e04e82be7524f5b059911127cc17aadf48a31f98662bea9efe498972e490488b09891c11e2c256a84427f268823e1f98166aadaeea09f475b074b0d1098c26247a90ba222878a475875a3d687e227b826220b89a224089f63f4a44a43b8246228ab66aea92bab8d92a9228c9ee27289162688246198826e074888242b8cce34c96ea27c929d222d1d61e28f5a1f8888a1d689ee228812e20b9fc9228d1d6222875a1e28f5a26889021f889f63f3a4d243889ee09888a246a85a643facd620c92a22bda1c543fc75a1e289ee098882e43bc92a19886661c6871e039acdd254c9e625450e3369a7753d6c75a479478b478875a22282622968a3a1e29dd2c668f5a43b478b222826247590fe774b19a43892d209189ba77492d20b29b361e292a943fc88a43f9dd244dca522968a4a28e91ed43fc84e296826228e888a7748d0e40cccde40c50ef34390330b29ffd39cea961954953c07b1951d6d032478875a4758e72254912a1769211254c7e6240895226889f63f3a6e644a4953254890267890a939cce72aa5888939cd276222475b40c91d61d6824a39c8902bb74e737dd90ed1d6ce721d6892a008803e053903222282622968a3a43f90ee44d813a27a916e2599142ad98d0e4b892c63379d4543fc75a24a802200f91d61cd888a09889d20118032240ac763f4a44a93a90aa27a90fe45b896608eabce437913ead9516f820910317d916143fcda63669106c07910139cd1d640c888a0af895242a9136240b12eb1d475b40c888a475803e00c882643f82be25481761d690aa449913604e87d2241afba39c914644f91311d6c02200f814e1cd86621f48166bb49cee79b8fce1d6813a434904e43b50ff40c8826475803e00c916e43f884e40c882645d90aa449813ac355177222803e00c81f205eaa960ad50ff40c882643f91d600f803245bc27a05d87d278d50ff4759032209916e222826244f90fd45bc02200f814e4b190e21f2a69d44fd032475866224589c621e81d245087d244f5143222826227a81f2c07acd944fc95242a913604ea91943fd0fead9891644f912645191361f48906bee90a944fc9569e9a08143fd9fe4b190e24b487cabee503322291d6008803e0b29dd2ae2a9c6053903243f90e24b482463669ab543fc88a0b2b03e1f0ab8a77489222778262475913e43fa9da820513f475826200f803209e8176227a6ce43450ff42a9126a4f914540cc88aae292aa4358f064844fbb008803e28e81520c4a992b5a4fb72f68ca13d6d2ca33792ed222c88a3ed91ca09891d63d6892a3ee9032091902e2688fd23f9a44a3d2826e96181d242b90fe48550af198887a22089c633396ea48950332408022011803e00c90be170a25e42b87e6936ada93eec92a1988022011866600f80323ee90ee42f882253cb19a34c871a44090de2bb89aa45b4fbb091913e40c89ae24a853e1988022011866600f803220894f21c68aee3eea5ae258b086b618d2645b92baa10914145bc8fa3668cde466503345b94f2208b19a485b08640c516f091913f48685c2897916e12886163cea44a4b7503390e91313eec246979a25e40c89d24b994f2c6692fe6008fba4b5503340c89a23a6a64245d5033c4291053d6c88a3ed91ca09891d644f92ce3d68246a7d4f5b43b90fa2948a3a43592b63d691022f88cde9574f5b1fa84ae14fa1f644185caa9f8bfe40c8f5a31b90ae2bbab554adc8fa213853e0088a5a011803e28e80323338d0e87d9106172aa7e41192b54b3d13e472826247592ce43890ee198ab6a43e8a5a28e8d1212b853e87d894244152cf47282464b392ca12b92aa26d813ab8b85c248552cf44f8262475802200f92cec6692da1fa882e4ab814e04e9e054b7ebaa4ab52cf3ed91ca))) (q (packedGroup 6 0x46e40470328d521e0acea01190ba098827a475803e00c817608292e20598ce27a0420b08f902e3f38902bb7a7da98392b9011ca5a1e08a3a0328d52011b19a343404742e878209891d6011888a08292ee48992ba07aa7c5222c0ca475826242e80462228cde00c827a00f81760b2816678e488b198ab6a485820a4b281ea9f192a9011c662ada826242e823e1e0888a032802229680460b288a64b492168a792d637085f2b13896622781e213b9e9e97a9fb2165852abe39f55229d0ba47580ca0988782274883a23e88a61a888ae4898d3207a8fb23e6a65522bd03203248a723e823e5c4929d1e0c88a032878222988ae472917e1678db63548a5a28e8bda597b11522bc8ae098827a03291d600f803205d8c0630c9f764ab4c3304d823e24089a21f9aacd301d0d60fc802200f8152059813e73d48af098827a222878222991d600f803205d88ae77490cd22bca0249194e604d816673d48a71e0888a09891d622988ae27c87c2280ae265394a03270b0b127cc922c5f48af53c90d643487c61a8877a08e8022011803e00cac2207a90bd229d1e209888a603248ab231a4911e0c262475878222a921e43087ea22b921122ac88a09888aa1e091e21de823a173a2568c98f3627cae0a43e49f3098a43a1e0c78209891d6433927e48181ea9f1927122ac78209880ca47288a7b6891b91e0c26203291d6229890222a87e62808fce8c98f861e048ab222b09247d41b304d81b1229ddd247847831f9a7ce479428f46ea92e47d426344489ea0328d5207c82620a38922b36428f1e091e1098d1120a3911207c878227a80ca35482622948a5a28e924a24882c2afd8d26229a4464dc90c6498b19a26e92423438faa38688fa33781d2985a80299889660aa923e62f875e78748a703281f227a8922afd8d522968a4a35348a34619611227ca5a01184eeadc8db616785891e0d11222287820a389ea0328d5207c8916b36478b271a8c51e0c28e032890247587824b592c2b1d8fd22c4a65644147830328d2a008804600f80321e0a44243747832c591dd0b1f112a8d428f17e82569e388e60ae803e00c8179082c2caa7140cb032911247a828e475820a1e0878a227928e34fae16be082c6c6485be2fe88a607990ce7df9269227c78a1e0828e47a91d691e910608f88a222788a64b088aa4a886a2b08489f1e2878247aa47a22788a307a922d227c78247aa47a1e2910647592f29f192c11e2c7821e288a22278a5a011863e19284ee97a489f008803e0538032032817647591d222790b922ac7c20b2a729228c28e1e289be22a478b1e2828e47a891e28387c222888ab475820a0598032032803e05d828e47a866222a88a649aab2679c48a308291ea0a391d622890cd22ace0e4758a52292927e30c8bfe79f48a3198ab1a074972e4a1823e26e826e3a0af16481478bc06828d1e0d1ea098820a14c92351dec9de19a8842270a7f9082c20a46e46d71fa87810b1d1ea2948a4a34f8c3abe0428708f8285082d1ea29280320cf820a47d82c642e457726a9d350b1c6622948a5a2928a3a89d8eae427aba647b972e7a391dd082c26247091d608291f242e89baa1091d1082cdb619a828e2778842270898e47aab9e91c8d3eb85a7ee4a6b19215d855a3208c8aa7e820a14d8fb9032c0ca47882c20b191ea1b5826227cb1b249946d791c826247589f249891fe431aba626e908e9128f7a92a90e248f42c71b5878a008803e0b1814e098877a48fa59e431478b09892360b089f11dec03e00c817a1e246d70328262492a56e49e465b26ca7bd0a3c0ca47841b79d891b906bc8fe9fd8f860a340cb47a8262475865a0328f5a06d8bfa06b8e2244741af2fe91d61f981ae34fa78a16fa83e44a9146a81a7debea41af2fe91d61f98e2244a91464538d8e06b41b72948a5a2928a3a47b81b61b5911e1d8914d1b5c6d647d876334faf811b5c7e64998d3e9f28fce22841b73d68d8e444a4ca46e41af26687361de88aa3848fce22489f5032c6d600c803e05d89ee4758662199876220989262d187260328f5a37387e606d912a395899a23c90aa27d813a3f98e7e06b41b7198972e37387e63919efe3018fce3f990d6bba8e7e2fe81ae06d81361228fb64654e47c67a6524aa4c0799487e67bf8fce3f9aeea39f8bfa5c381b604f848a3ed90b11d8c6621f9a8f61d8816679b86625cb91de4748c0319c91cd1d8cdce198802200f912a395912619c814e77c90a91b5d1d61f989ee198866620b8c023018dce1d8816644a913a4488e564a684ae1b59efe45391263f68bfe249871a40da8ad1d8c9ee20b803200f81761d891d5301c9ee20b803200f817647587e60988a5228e8be23018fbe34f8dc23d69e76428913a4ac899a39150a31f990a29df8e2216fad4d428d12a2e991453efca3a2948be227b882e00c803e05d91d61f990fe45ba21279e816644e4c0728e8a522f8923e498911e49481662e99e75300c9ee20b803200f817647587e60988c02) (packedGroup 0 0x4709890ba01191ca032e43a))))
set_option maxRecDepth 524288 in
private def branch1tab0 : List (Nat × Nat) := [(3,472901976391624136595974),(17,105667),(20,22859012653),(37,29583839877),(40,2165675699789123087),(43,8670640303837831),(49,13628773830791),(50,26189512221),(53,14866131789959),(64,40704644),(67,21649759878),(69,27702140550),(75,34291942078),(85,88205),(87,4511425704497862283),(90,3735817413582200452),(95,54082703),(96,17419642187989),(107,7572182309449),(108,9575653220563470),(109,55483104799),(110,9575657113664008),(115,12252775786643),(126,25543392915),(127,8989220297064090),(150,6838640511356036),(153,38125447180),(154,7514824228755220492),(157,62738063),(159,7572182285853),(160,19662099985430),(161,19662099986958),(162,19662099983374),(163,17480951317023),(169,13145724490886),(170,11016497343630),(171,13078217176214),(172,13078217176206),(173,13078217174158),(174,13078081645710),(177,7894519037902478),(190,20075359784997),(194,23129574020),(195,30646816933),(196,15691170269828),(197,30645766788),(198,30646815364),(200,20217230544935),(201,20217226874374),(203,44125830),(204,60379303),(205,30914203270),(206,52252839),(207,60378758),(241,20486200251914),(242,20492646373419),(243,20492642702858),(244,10492234943190538),(247,25009673866),(248,31455795371),(249,31452124810),(250,17273598334602),(251,31455794826),(297,42979328553),(313,48850578),(314,63534259),(315,63530642),(316,32932193938),(317,32529540754),(323,16262652957),(326,21311373730854),(327,4402208454292569117),(336,12942095185459),(338,13484006623171610),(349,8744173077047),(352,13081982624938),(353,16105769883291),(390,21998972983849),(406,8744180424269),(413,11406618723912196),(414,11406619797654020),(415,11406619798702596),(419,30657319109),(420,28506688132),(421,3609823966127281284),(422,30657317508),(430,15833181032070),(437,8742560889887),(438,813190783305485917192),(439,8914863407519773),(441,4439755275991616150),(456,15970888681608),(459,52792999),(464,15489718099083),(465,31461054090),(470,20023908893),(472,34290916539),(474,11688643994617868),(476,15410233638431),(478,17416277816986),(479,14183099866761),(481,11759150178274318),(482,17414667204255),(491,16383207118022),(492,14321487285390),(493,16383207117966),(494,16383207115918),(495,16383071587470),(501,4330717391811289658),(534,11970670340647492),(535,11969020535539732),(536,11970670340647444),(537,11970670339852308),(540,32935062162),(541,2254834587440967422636),(542,15147331848340),(543,34021157524),(544,16796599290004),(545,16797136160916),(550,17418838718619),(552,2180108711909338978344),(554,34291965145),(557,1989206343643592788557334),(559,8811240487490714),(591,16591649611424),(592,4476191176422960),(596,8989430489383610),(605,4295746193206367394),(627,5787097014953344031),(629,33479034461),(636,66437840),(637,24202299093072),(638,47270115416),(639,47270115408),(640,17418433164973),(643,30256771280),(644,15491466895520),(645,30256771232),(646,16591650660000),(647,30255718560),(648,12674635349135400),(650,3589949276530274239522),(669,3842321375579657),(690,17488097961193),(696,8142874722520726),(697,32123213453),(703,44911245),(708,213845),(709,16265816605),(715,4367733621030212258),(728,8741766837915785),(729,17074703667368),(730,17556950074063),(735,8989365271386852),(736,1192254240210519613339290),(738,595927079599154979709465750),(739,32132142730),(741,8741143390010412),(750,1145719658164695091721),(763,33885903532),(765,30254932128),(768,13770090125893),(778,4602202692574348450),(779,22343102517285),(783,34154340046),(784,32126883466),(785,2347050187581398027406),(796,12956179180331049),(818,17212950832818),(837,33888004820),(840,32935873156),(854,50497644648),(858,2033040460787598004801),(859,17350524265705),(881,8847113526539938),(884,51035564140),(887,4494115958587740834),(890,6203878968185385),(894,34021169340),(898,187205),(900,26267917806702),(901,15483508112412),(902,4406376087464503),(903,26267916753982),(904,14789418527),(909,34291182830),(910,34291182782),(911,34291178686),(912,34290130110),(914,7711229236749),(915,1394021749116984053992452),(916,203559),(918,208749),(919,207625),(920,5857356555278881796),(921,207629),(924,25953394848),(925,217873),(926,164625),(927,221969),(929,2290119859665908756),(932,219933),(933,221981),(934,4476743355236923),(936,24206058496073),(937,896327513968417192470),(938,4474699276319),(939,221983),(941,201509),(942,203557),(945,199463),(947,51728549),(949,199467),(950,153383),(954,217901),(959,213813),(960,215861),(961,8326480686621),(962,32274470565),(963,211767),(964,8400032001567),(965,215863),(966,8322989964814),(967,211771),(968,213819),(970,8989228222477470),(972,208751),(978,222017),(979,26746521409579),(981,201541),(983,207685),(984,22075761289308),(985,54075013),(986,850138490570293909512),(987,11013672966685),(988,8918925657080994),(990,213837),(991,217933),(992,219981),(993,211791),(996,217935),(999,196437),(1000,215893),(1001,548792224456107534854156),(1008,539329297475363698656260),(1009,199535),(1010,208745),(1015,38269123632),(1016,39487557129),(1018,215929),(1019,201581),(1020,7155734524663464994),(1021,8174891275718697),(1022,7335878509758284834),(1025,203625),(1027,13689750181400079),(1028,16861283309733),(1029,31858448555),(1030,6489413230045192744),(1032,28493287044),(1033,25009410215),(1034,13940722854579278),(1035,47276409373),(1037,217969),(1038,19602129348637),(1039,189261),(1040,64326293),(1043,47270115401),(1044,8743226719758),(1047,98861616),(1048,16867739158707),(1049,4476743355233847),(1051,51168733288),(1052,16802687508),(1057,4476745898287135),(1058,34017217212),(1067,6801528766634525),(1088,34276195994),(1103,8776878598490248),(1110,7984500744212),(1111,38607498),(1112,25953910426),(1118,61180553),(1120,4259644135578883748),(1121,8316454739974189),(1122,3419217034484748),(1123,31317905573),(1124,6677617474589),(1126,1155123526658521348184),(1127,4406446558591064),(1128,8744182525981),(1129,13237654550507049),(1147,8883123347114108),(1160,8605519329812),(1166,4602167302585159856),(1189,8315216172472365),(1193,19670836737567),(1243,17074570515112),(1268,8174891678910613),(1299,22858979853),(1325,8953903049686056),(1337,59070508),(1338,30248892063),(1339,38138034708),(1340,34020377289),(1342,25924051986524),(1343,146193),(1344,4566174034208326818),(1346,25005949503),(1362,8457052359779870),(1401,8883532692253214),(1413,2995972832769036),(1420,17418432641197),(1425,22992723597),(1426,8316453934667821),(1430,17557070892687),(1440,4582424186944781864),(1442,45172365),(1447,12942927009837),(1455,19602129348700),(1457,45137964),(1458,8744167816733),(1459,50499220053),(1460,25819968663),(1461,13219145482303),(1462,33878504053),(1463,8883536464505456),(1465,8606200395319),(1467,92324425),(1468,25854794051639),(1469,17144229513944),(1470,2093475991198667276),(1471,2092772303341630484),(1472,34274623647),(1474,24270338800148),(1476,8601768049178),(1477,14252095642735),(1478,4185614698131509797),(1479,8330921683485),(1480,8606332267037),(1481,8460291861991589),(1482,23450420045916),(1483,34022468292),(1484,22900395006044),(1485,8744165195293),(1488,19533124090388),(1489,17143555265184),(1490,2273154701721233337481),(1491,8670227180917398),(1492,17349583166180),(1493,4330926565714339917),(1495,2356526148985556403362),(1496,34291176167),(1497,16520375747153),(1533,14183085425233),(1574,15420035998287),(1583,37558921),(1587,8742243825402457),(1599,17349582638764),(1601,13242534315733056),(1602,32928518309),(1608,5987717959399545356),(1609,4548368329875692575),(1627,8458018991940160),(1661,20493046666765),(1666,28103232137),(1673,8740309615831628),(1675,10280714513697293),(1677,8952240609999389),(1703,8178122433302569),(1704,7858231926919209),(1705,31316856463),(1707,16524544690348),(1716,7859057902819373),(1731,29977299092),(1743,44125839),(1744,8212343651896452),(1745,2347246865332331691162),(1747,61165193),(1751,14173287538204),(1755,61165735),(1756,16247738878477),(1771,7825799556135974),(1782,1626309085565074810892),(1783,5639138527419912),(1790,31325260429),(1800,13694432249957454),(1805,2165675699789123078),(1807,1035020965675075127821),(1808,5282166917628467244),(1810,1792762621681473227908),(1812,31856088719),(1813,10280714513697289),(1815,2143935799427145467945),(1828,10280715185572361),(1854,59095200),(1855,8175853072579625),(1860,32122162831),(1864,32806906564),(1865,5992634760847917),(1871,1034912703362023575055),(1877,34154060913),(1878,14596217054351),(1884,4475093413557815),(1904,8388201361776266),(1908,66437825),(1911,4477018231307319),(1930,32530856627),(1931,34290916573),(1938,3753197116437044233),(1939,12113723592752),(1953,6274109739690516),(1954,1206504494792459477681314),(1955,5849894108701),(1958,8777707397670546),(1961,16792832002196),(1976,26887657097),(1983,47270111824),(1994,16787429935636),(1996,32405564105),(2001,4602589856089602210),(2002,12407864320630286),(2005,16789606000149),(2007,4300610630086175),(2010,16265816631),(2012,6697973866329655),(2013,10623401501),(2014,17143959761095),(2016,17411305722021),(2017,8315629299849741),(2018,34291942049),(2022,5984022775561750540),(2024,72237),(2030,8738797547037),(2031,16317984105132),(2038,13490522991125),(2040,55675557),(2044,8601768050205),(2048,22860613667),(2049,8315628489300516),(2053,1626381703966952278029),(2054,32126883471),(2055,8316454741559341),(2058,8883532701166144),(2062,8950050327702670),(2065,8738527338587678),(2069,3176526772429676589),(2070,4439649723683000487),(2084,17555867672259),(2087,20217629527567),(2088,20218434833929),(2098,4258306302629927437),(2103,20149451642923),(2142,20218434833935),(2144,6489131755068493864),(2145,6489096157701104168),(2146,10492441101620746),(2181,15490522110117),(2186,16386940523057),(2189,39131786),(2190,10280714513697284),(2191,63530645),(2192,31586339477),(2193,8811378329066123),(2194,11687887676934156),(2195,4473714045106714),(2196,92324437),(2198,21181183585812),(2200,17004902058153),(2201,10915478741216790),(2202,14539263310589462),(2203,8742455384328360),(2204,4566173758381447842),(2205,19662508932637),(2206,9575657113664014),(2207,9577924860852750),(2208,4602590340760058056),(2209,8988470416315526),(2210,25543124622),(2211,12885191691639851),(2212,6561611630827821099),(2213,4511883240118245018),(2214,11056284949046301),(2215,8744165195290),(2216,28398218412575),(2217,16809247317),(2218,13284096888862),(2219,8918445423950011),(2220,34288008379),(2221,15489718391438),(2222,16593392079502),(2223,30253355662),(2224,7983292758554),(2225,1206236493492571726492822),(2226,16593392080073),(2227,8605529321531),(2228,181021),(2229,1034984971858149922317),(2230,174877),(2231,12004196973291532),(2232,7568867561991580686),(2233,16455825723560),(2234,3500504126356786308),(2235,158127611942334946372847542027418),(2236,8811378325157022),(2237,33733826186),(2238,16524812852395),(2239,23801436804),(2240,33479309472),(2241,16935246204054),(2242,98861630),(2243,2292090944985518623),(2244,4476744287674399),(2245,31858448015),(2246,4511425704489727115),(2247,32266358865),(2248,17075369240229),(2249,211743),(2250,8744182526014),(2251,6696598025879711),(2252,10528663119353381),(2253,5390253308685359148),(2254,32123213455),(2255,6038629745811559436),(2256,16861685962389),(2257,1182800013585707065497771),(2258,17281662946454),(2259,26486067365),(2260,10316726206224424),(2261,203589),(2262,187149),(2263,23801450149),(2265,52529829),(2266,31854777994),(2267,17350658476211),(2268,32930355365),(2269,10387094950402088),(2270,8354875116201114),(2271,2328621563323759043738),(2272,1016519721563463126084),(2273,32130567823),(2274,59091664),(2275,30914203279),(2276,25411275405),(2277,586608428849825266817064),(2278,8742249091680424),(2279,8460704588861608),(2280,17487425036006),(2281,1913118077396995599),(2282,595927024403319833947885718),(2283,16934843552391),(2284,8985303285055118),(2285,1922089187256488760452),(2286,32262415016),(2287,4257602201547987468),(2288,16868131830444),(2289,64317074),(2290,20493313791498),(2291,153381),(2292,4511425704489982596),(2293,31452124815),(2294,32808217236),(2295,7755433907398793),(2296,17487022118121),(2297,2272956331817457753738),(2298,31319215759),(2299,4548370808365492884),(2300,8777846453809353),(2301,8495405637407428),(2302,17350253728940),(2303,57594899999),(2304,8742592823282856),(2305,63037151),(2306,22994557572),(2307,23124581002),(2308,31328407749),(2309,13078217174155),(2310,25550471327),(2311,1173569246525721424916),(2312,147229),(2313,3241436388276756),(2314,26130479638620),(2315,43117213239),(2316,4475102969366),(2317,4475095626774),(2318,8738586141),(2319,193377),(2320,16271327829),(2321,17557482746016),(2322,213789),(2323,34291929255),(2324,17144231355081),(2325,4566420599288202402),(2326,26130208831515),(2327,30654171797),(2328,4602449191089046690),(2329,8606340933729),(2330,11759150178277958),(2331,8918789690587298),(2332,34022474400),(2333,34290107067),(2334,34290893499),(2335,28630394504),(2336,4477020776185373),(2337,34289608370),(2338,26336366467643),(2339,4477020783292990),(2340,34291969262),(2341,15594727965),(2342,20493045356047),(2343,74760789),(2344,34291970750),(2346,213885),(2347,8177645703238280),(2348,4477020783280695),(2349,16792710687),(2350,108036670),(2351,17077666359),(2352,8743779074622),(2353,33479305888),(2354,8743762542094),(2356,211839),(2357,4476743355235387),(2359,92570174),(2360,13041435198),(2361,2292127782252592666),(2363,4602202831495201954),(2364,4602590410152707234),(2365,8636143124188309),(2367,25279624759),(2368,49365524),(2369,28398221558327),(2370,32124522121),(2371,25278061085),(2372,17419646124732),(2373,19528694905364),(2374,40708749),(2375,48850581),(2376,220001),(2377,16797136956100),(2378,25543392922),(2379,16797136956052),(2380,17556546614943),(2381,8989294401258658),(2382,8988945819975318),(2383,32126884011),(2384,8736113188895),(2385,51726893),(2386,17418834510523),(2388,17078452791),(2389,4405822163807775),(2390,8777913827689634),(2392,13484350219510806),(2393,17418834507931),(2394,34022468244),(2395,50689695),(2396,51730597),(2397,17418840037084),(2398,26267918560799),(2399,25854794588745),(2400,11056284949048861),(2401,42966742583),(2402,8950049656045631),(2403,26130208814621),(2404,31327619716),(2405,25855332248664),(2406,8315353066150429),(2408,34291969214),(2409,12426759489206796),(2410,8989158437905056),(2411,32405567689),(2412,25871438376024),(2413,8734768643606),(2414,47395929136),(2415,8989020060222626),(2416,63530647),(2417,6128983214411520585),(2418,1443865552509483528),(2419,4477021460674622),(2420,6203463430070287),(2421,16267651613),(2422,1800700239074994591932495),(2423,32132906127),(2424,2291251243922454),(2425,17077404219),(2426,15212555105970),(2427,26130210419292),(2428,26130210142267),(2429,4477018226048541),(2430,31854777999),(2431,8326890142234),(2432,1197068912964897814709410),(2433,2272956331818945424521),(2434,2820188948675092),(2435,16809259617),(2436,17078481505),(2437,2256065243977394756),(2438,8743226719766),(2439,9998687764225545),(2440,8328092875805),(2441,15192078401),(2442,23664549908),(2443,34291184318),(2444,308843015769571377831536569478),(2445,17143962128088),(2446,26751346824),(2447,83919401),(2449,2356454056204054389922),(2450,42982998583),(2451,17333968207391),(2453,45665790493),(2454,5666519343143087645),(2455,2356526289719952762018),(2456,59095199),(2457,66437791),(2458,19536353966618),(2459,29980980287),(2460,34012997749),(2461,10000414213421594),(2462,38140131866),(2463,8881051533634078),(2464,22005416229929),(2465,16243075666989),(2466,64317079),(2467,164637),(2468,2291251243923990),(2469,17338814726687),(2470,34016178336),(2472,28506688149),(2473,19662106279450),(2475,8740408147485),(2476,51304494647),(2477,24274246619224),(2478,8743629372950),(2479,34291965118),(2480,4476744293709343),(2482,577126495305366597022732),(2484,2217922837779799710874),(2485,62738054),(2486,23932512403),(2487,58556577),(2488,10281058111080964),(2489,28391902051359),(2490,11757088459230222),(2492,12956454058760752),(2493,14680488689023508),(2494,10492441101620749),(2495,26267918593086),(2496,26267918594622),(2497,6836922120737924),(2498,19598094151760),(2499,6677217972756),(2500,8328098127892),(2501,4602449121285595810),(2502,4263978980355086),(2503,8328098126409),(2504,33479309520),(2505,13081841052814),(2506,33479303328),(2507,23123008132),(2508,28506688137),(2509,11757088458445326),(2510,595922200326908146546979990),(2511,16589230019214),(2512,1182874106877835323457178),(2513,26267917808190),(2514,26267917515835),(2515,14679866991487556),(2516,26267918594670),(2517,529930807648307352983592),(2518,16592989691590),(2519,15147331823733),(2520,55465242143),(2521,4602590409611642018),(2522,15973171958441),(2523,16271321629),(2524,5984022775290934796),(2526,50497644567),(2528,1206513730467873290988558),(2529,16518489395249),(2530,34290105531),(2531,34290103967),(2532,17061146143),(2533,170781),(2534,1948797509168544282),(2535,17141943347913),(2536,15147331783189),(2538,30654171789),(2539,2236207379969595496098),(2540,14872046807157),(2541,14679660830168109),(2542,16524814698668),(2544,4331633838806894728),(2546,14548702177828383),(2548,38401764895),(2552,11840964278797),(2553,26267918564407),(2554,34291184366),(2555,34291970798),(2556,17556679805061),(2559,28506688141),(2560,33193797768),(2561,92324429),(2562,57604880464),(2563,19529358653972),(2564,8605121395226),(2565,38540687898),(2566,8706511870202504),(2567,17556546616507),(2568,195345),(2569,17351061924580),(2570,5249149601594909),(2571,8606197234202),(2572,32939020485),(2573,2263552248020003492364),(2574,33888004839),(2577,1071499419523797518348),(2578,17475986555455),(2579,22962928652831),(2580,8316995348240969),(2581,1163827537165161588665478),(2582,19662099986966),(2583,14246448278667),(2584,31862131332),(2585,8918858813516488),(2586,6060317129070620),(2587,8742560891423),(2588,17479753040447),(2589,8985096865277082),(2590,4367909821669803170),(2591,4422058708693517474),(2592,31316856457),(2593,30781036173),(2594,25855600683096),(2595,30646815373),(2597,53303467),(2598,47394352671),(2599,2356309588417957430434),(2600,16262642188),(2601,4602448570858699938),(2602,3753903957592545865),(2605,17557489042113),(2606,4259644135578884772),(2607,44125833),(2608,4474160561693),(2610,8178472619974345),(2611,8744167829040),(2612,31452124813),(2613,30255718603),(2614,4602590272162715807),(2615,28668385311252),(2616,8744173873693),(2617,30914203273),(2618,47277458000),(2619,8328083946004),(2620,13041417757),(2621,17143550808771),(2622,25855332248661),(2623,3418941748950036),(2624,4087721187632148),(2626,5300138294813),(2627,6905769084883468),(2628,25096847644170),(2629,6677617471007),(2631,47274312284),(2632,8494304916230792),(2633,6203463699599374),(2634,19533124090380),(2635,8743639346719),(2636,62215821),(2637,16792832002208),(2638,20486200251919),(2640,31452124805),(2641,17484843642464),(2642,4265431905122384),(2643,4265433515735120),(2644,14585596771871),(2645,23376050819604),(2646,62212749),(2647,1173570163732780195902),(2648,20493045356042),(2649,10278584881795109),(2650,25803128351),(2651,23380216818196),(2652,8213862748890262),(2653,4439755275993715350),(2654,26332602871888),(2656,6697284254856759),(2657,25005981247),(2658,32928516740),(2659,32928516757),(2660,6626779440683053),(2662,6780177569655330880),(2663,4566135199501731980),(2664,13389594522573341),(2665,8606197247508),(2666,4475095628310),(2667,21319293627935),(2668,16808985147),(2669,6561189349643294764),(2670,16255839775),(2671,32677943980),(2673,32405557920),(2674,26130208037435),(2675,17418840012973),(2676,17557085586079),(2677,17552642490527),(2678,34284602015),(2679,34123083292),(2680,17061146141),(2681,1071499419523797520925),(2682,17350625651285),(2683,14182023462927),(2684,8914728121099418),(2685,16262642202),(2686,8918858411899053),(2687,4512127327398605970),(2688,24270330934284),(2690,37033097),(2691,16524811281039),(2693,8606190431775),(2694,10315903189158404),(2695,23801711241),(2696,62738599),(2697,12943195455636),(2698,33350342356),(2699,8883532692779605),(2700,15969947823752),(2702,13041435184),(2703,185125),(2704,15691170269837),(2705,12805891771012),(2706,27686410886),(2707,4602061611485199522),(2708,3501489495608204420),(2709,15147331820165),(2710,8177439543233672),(2711,7825802240273542),(2712,54075021),(2713,15212555105962),(2714,34275423411),(2715,1197068930767223180581538),(2716,15491466887869),(2717,17350658483437),(2718,17350658480819),(2720,59091616),(2721,16034767653517),(2722,14311924994568),(2724,15147331832453),(2725,99007),(2726,8495682662785167),(2727,2227092237125830140047),(2728,44898948),(2729,25009673869),(2730,51715725),(2731,45170700),(2732,24202298040397),(2734,17419645340373),(2735,28506622492),(2736,28493292685),(2737,31854776485),(2738,12804953034917),(2740,4403268667925931140),(2741,31049471626),(2742,28493289092),(2743,1182864974000693092902050),(2744,17205151221402),(2745,13080635981883),(2746,4265087366884905),(2747,22279223282185),(2748,7983292773917),(2749,31865277060),(2750,8989020733659301),(2751,23129574029),(2752,31865277069),(2753,7259568653),(2754,1996037587664439939113),(2755,4566385071184509096),(2756,47412180535),(2757,34291958432),(2758,30254925972),(2759,17077420629),(2762,8670640303869087),(2763,12940775303709),(2764,16524543877803),(2765,4548265256324008084),(2766,16035439790733),(2768,2309849960702910756523),(2769,2255887531779833366),(2770,6891571704803900954),(2771,55465244191),(2772,8735710536735),(2774,34019047579),(2775,64317077),(2776,17487013709454),(2777,17350651914947),(2778,32808217284),(2779,28673100277852),(2782,34290894486),(2783,12872058743950),(2784,16800328221),(2785,4602484304986602658),(2786,59091649),(2787,3981271625121306),(2788,4566454200288515226),(2789,16808978973),(2790,26267917517371),(2791,34022474448),(2792,25009673871),(2793,26267918565943),(2794,38138034714),(2795,6633774846561786416),(2796,17463487788572),(2797,34290362002),(2798,4477021452534303),(2799,28506931335),(2801,2291988142534982670),(2802,8744182520382),(2804,17061146138),(2805,8739562704678036),(2806,13766481484425),(2807,3898583485611839620),(2808,8918855580733605),(2809,23931201683),(2810,2253678528049456635916),(2811,2152817777567926915205),(2812,12955629014522413),(2814,6662170105681028),(2815,28368791186),(2816,17480548675136),(2818,5437578305567),(2819,14539889302846990),(2820,26130208842317),(2821,26130210153037),(2822,8743228292630),(2823,83919405),(2825,23129522737),(2826,15973171958408),(2827,41492101),(2828,8606192008223),(2829,189249),(2830,15146915277957),(2831,23380887906836),(2832,60378761),(2833,17350658483365),(2835,8987506343507616),(2836,34291941951),(2837,4367980190405057186),(2838,34288009915),(2839,16933634019990),(2840,17557485631676),(2841,50691772),(2842,32927468164),(2843,605380804738976608546262148),(2844,31854774916),(2846,33886691565),(2847,32939018893),(2848,17350658482413),(2849,11757088458443807),(2850,33888004843),(2851,33885903591),(2852,17349582637227),(2853,17205419656858),(2854,3392911280600848516),(2855,8177084245778505),(2856,8952248663047711),(2857,4583551319522197535),(2858,12942929381004),(2859,53310635),(2860,8315625261013549),(2861,4115038294071675529),(2862,15490523146372),(2863,15284770001063),(2864,32274471075),(2865,30645766805),(2866,8989227832695505),(2867,21243958409),(2868,1173364702432691474763926),(2870,8953902793852566),(2872,4006810747158736006),(2873,54085263),(2875,32927468173),(2876,33888004771),(2877,8989433314506925),(2878,30254860821),(2879,26194476282892),(2880,8917412483279508),(2881,17557070893223),(2882,8952236575325727),(2883,42966735401),(2884,28497488530),(2885,12941286201899),(2886,30254885445),(2888,2356472141043391890594),(2889,11688989202617389),(2890,17349552931377),(2891,16236615342637),(2892,7931630645749901),(2893,6857161249587763780),(2894,30256766665),(2895,17477865603633),(2896,15489718126728),(2897,174913),(2898,22962928651278),(2900,22565642780),(2901,11687544348772364),(2902,83944001),(2903,27702154890),(2904,8606204598825),(2905,2784866206236182),(2907,32405564111),(2908,8330643011103),(2909,8881883415112288),(2910,13080634402878),(2911,2346201818422262179902),(2912,4294759446736873608),(2913,8989227819824286),(2914,8989433978254494),(2915,31865278661),(2916,15415736566321),(2917,4331348501553250865),(2918,16522764386865),(2919,11971017158466121),(2920,8328092872223),(2921,42999775792),(2923,42966742559),(2924,16262643229),(2925,33871708225),(2926,4331345546213104156),(2927,15970888650821),(2928,171805),(2929,74744368),(2930,25410476681),(2931,12116681625641),(2932,2964673205980358811721),(2933,2273262788112292355734),(2934,8326482261535),(2935,8606205919824),(2936,47277457943),(2937,23380216818205),(2938,4477021453320735),(2939,17419503764155),(2940,2254563516436635204108),(2941,34288812751),(2942,15147331820170),(2943,22455852682),(2944,8740683292),(2945,19528691235354),(2946,42979328574),(2948,15406064746013),(2949,34290891963),(2950,17333968191005),(2951,2291252187905562),(2952,4474160561690),(2953,2820187341733405),(2954,8881057171540508),(2955,1659615914115740684),(2956,3500503231390880388),(2958,50632913505),(2959,19601860122716),(2960,17141403062953),(2961,25855332233271),(2962,16317309628629),(2963,16808985143),(2964,28672830792269),(2965,8606205913659),(2966,17414533511300),(2967,25550747299),(2968,4403896406261277),(2969,20218437193225),(2970,14687373664482845),(2971,24981569055),(2972,3419215024897562),(2974,8461236058644),(2975,4476739052386836),(2976,4583546848714978844),(2977,47300264476),(2978,19662508932622),(2979,17463487774236),(2980,11429486858281),(2981,23129574037),(2982,7755433907398788),(2983,42982998559),(2984,19536353981981),(2985,188199),(2986,14578345077788),(2987,4257601499295926797),(2988,8736112130580),(2989,11429486813737),(2990,16797136145044),(2991,25871439950424),(2992,4602589856089603234),(2993,3717730234963623964),(2994,2356526008107134444706),(2995,1173364702221172109036182),(2996,14536653853441562),(2997,11771244671417882),(2998,17484996492942),(3000,1923158263898641611654178),(3001,17345794075190),(3003,25854786710071),(3004,8315216172440100),(3005,8738522223902239),(3006,47274312280),(3007,9575655502257164),(3008,17488097961199),(3009,14321487283870),(3011,8777498014091400),(3012,4476807367376410),(3014,108211),(3015,26130479634524),(3016,4475093413555743),(3017,22069710191647),(3018,8951410330992159),(3019,28398206598670),(3020,33887209683),(3021,16523997569703),(3022,17058553429535),(3023,17557487737045),(3024,22995090575),(3025,14321341472782),(3026,17350247147173),(3027,8777846451187913),(3028,4602520039787431074),(3029,8989434380907678),(3030,47270113309),(3031,4476743346581021),(3032,8459669358027328),(3033,8670639482543751),(3034,31854512772),(3035,16449637537418),(3036,1182763120097559780877466),(3037,11407241090701833),(3038,13012050987653),(3039,17350252662952),(3040,34290130107),(3041,33737496747),(3042,17557487731388),(3044,8388202044406922),(3045,17557489050319),(3046,47276409424),(3047,4476743352091195),(3048,108082),(3049,14311924994601),(3051,31455794831),(3052,1894190812847936004),(3053,6489025786398395913),(3055,64320691),(3056,31316855428),(3057,61164169),(3058,6697147916909609),(3059,34290893471),(3060,11429486864937),(3061,17548610459295),(3062,4547522526798179870),(3063,8606200406071),(3064,3898195765886259332),(3065,38277527632),(3066,17418838704813),(3067,3392911280325859467),(3069,14868418478216),(3070,54077071),(3071,8178677567555720),(3072,13494286078537),(3073,25279678612),(3074,4331633838808991880),(3075,23932774437),(3076,12116918815241),(3077,14536653854227997),(3078,59095233),(3079,34291942047),(3080,7614145052089997),(3081,5378642594998538279),(3082,7317582353594601511),(3083,16524004139688),(3084,6561154026617987628),(3085,23129574025),(3086,2291818253065598363304),(3087,59089056),(3088,5840507096467247620),(3089,34290916542),(3090,1035019521535271521807),(3091,2201175560589974042),(3092,7931355767842953),(3093,57611174429),(3094,8742154559519),(3095,17417760765613),(3096,30922330279),(3097,4494257108940337324),(3098,26146317859357),(3099,30248091278),(3100,20080727443981),(3101,25413634697),(3102,16934842764449),(3103,27699004047),(3104,3417358248720916),(3105,59089055),(3106,17556945866911),(3107,28396339371551),(3108,34291942075),(3109,8737722744349),(3111,7826076047586453),(3112,64078549),(3113,4477021447289904),(3114,8744182524478),(3115,17557489022623),(3117,43323949),(3118,8460291869348017),(3119,17548748608671),(3120,32927468181),(3121,17487022105231),(3122,2328784010534050443476),(3123,8777846450663621),(3124,13039319572),(3126,28389473532438),(3127,34022474453),(3128,34290890399),(3129,22825489696797),(3130,37031556),(3131,13039319578),(3132,548792224456107522533388),(3133,4511425704497870495),(3134,3876132708717076),(3135,17419647429320),(3136,2290119861948135956),(3137,29766283435020),(3139,595841864647958121852769412),(3141,8918858411901613),(3142,27692703370),(3143,1515747497146862084),(3144,32002907849),(3145,12117486934061),(3146,23666966573),(3147,47399057946),(3148,7984500733469),(3149,3417148868537364),(3150,33317476877),(3151,8742592419297964),(3152,31856089253),(3153,7984500744221),(3154,8635318493599909),(3155,6908242986046000),(3156,8457466563026956),(3157,8918859485653692),(3158,2093475991198667293),(3159,23932728887),(3160,4494256556348623492),(3161,4830537560376744458),(3162,55317903898),(3163,7778335480349),(3164,32926667396),(3165,17144231350497),(3166,188203),(3167,34016178384),(3168,16524534708923),(3169,17418833472196),(3170,16861685436581),(3171,8601362250266),(3172,17144226350742),(3174,17350653225667),(3177,109085246),(3180,34290894495)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check0 : fits4 (runProg 6 (evenMask 217) (s35438,get4 s35438 0) branch1part0).1 branch1tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after0 : Store4 := carry4 6 s35438 branch1tab0
set_option maxRecDepth 524288 in
private def branch1part1 : Prog := (q (q (q (q (packedGroup 6 0x31f8b7a30e4c3737b8c35435c06e210884a03fae3122fc8ba22f50bb2b0a17aba98c1142be12e768840a8315093424840e10583fa808509340c9d620fd9d9140cc3fe1049d4d38ae366c30a52530dca9abcc4c0328b8a3230d4b571fda1b9294c80a20499e9190e0be889835a736403300c803e05c4573c1f8b560a786420b3881e135853640c860e0a78642c1f89e21e682ce28188d224887922398a5217f881e13584d2205a5deb0b8c023528d4638a810e15c8102156802e00c9092120821a89cae9a3459ea5424c4520c08b9e96f50330a78b569778642183af8217f4edb23da5c538cc80220499e52d5ceda0a7b07e27886420b38b562488a0e257896238c8e361eab07938cc8de38c87ad1e8c9e223387a22634fdb04481713dbc7f67304edb0a786421834ea365d867266d4e13a6c998d355c02a00d8171300e2c61e48a0d2d5c97a234895a190829e0b3892238da5de2834a5b5d38b55294c57a17f4a4b034880a1fd880e68a4a3b27097510f3cb768288eda0f3457b15eab411a3ebea76a429b749a0550a3c256a1d41b71a3a832c3340cb30aa7ed008ca3a00891f206d91ea0a691e224087c226789f63f58feab9191b9008c28e0328046474802219a866600f90ba053813a29291f6309a6be1ef829e7524a4b01180ca28e91d220691ce0a691e206d91ea29291ca0a387c2be791c21e2a71e4774a4b0a391d2008803e42b90b90a3c1b647a829a4788046032866a199803e00c911205c87be309828d06dc1b614c91c906dc04603281b6be591f628e881a47391d2198972e47786720a691e25bb9fde3f3a4d2292911246e8046198866a1998d36174a1e2387829e5c541b7032804619a866600f803206d91f630987bec6c817106dd1f20a691e201180ca28e91d220691ce23f87c2aac8fce29491ca29681b64444a5b032829a478804628e881a47388fe1f091d2aac8fce9348fd9294c29a47880ca0118a3a20691ce23f87c24749092aac4a4b011866a199803e00c827a8a881725c54a3b28e829a3db91e128ec0ca43591f60a691e235591ca011866619a87ae2fe87b20588a522968a4a28e8ea247b91d22668c0247a890234a89f63f3a4d2bcbab9a3849112470894e1e290ba47781d6a3f4c030328a5a28e8a522928ea247b91d2198972ea3d91de300a1fd3a8c0ca43591f60a691e235591ca011866619a87ae2fe903247aa8f64738ea2424cfce934aba646e50332678902a5ea751355c29a4788d563dbc7fe4744d577fa82be40c429b032829a4748046207a72226f91dea3d91ce19c8662275c7f687f429b01180ca20789f20a649532488a0d0a6c046032adf647d91ea34a866619a881e1eb8bfa28e91f29d4908e4248b123fa829a4778cde23e8d564748aee080a8ca473429b011ad6e0324203337ad9d032d1d203291764558f6e275866234fb1920a691ce25491de080ab190a6c046198866a00fa2b6b50829ab33495347980ca47c8ba628e8a522f88662a1440cb45589d62708f6e42e89520b091ca0329111455cf6e275ab16455917747a91e647c8ba628e8a522f889d6011802200f8a4a42e9176205814e4738b5604e8af6782515747991f22e98a3a2948be22758046198802200faa829ca91de20590ba05391ce04e867277d4f6f27591d200c803e43e817200882c23db90b93f6e56e46ea6b247041b312781b1275d1d647989d612a852a45549d747891e6204921647a8fda05890ba275921e4624fdb47891d647990fa474a8063f38fda8c9903648491fe47c521747591e24798812be68fce3f98fda8c98e7e40d90ba486921247c921647f521f04e91d1486d0fa485c16289e91d1484f092c0791c2444a7d246e51ff011866a19987be2fea6f247451d747991e247290ba46ac9a298951973f98f4ab56517fb69a4a145dd1e6011866619a87ae28e975247490ba008803e053880204e9dfd45bc6ce19e516b03f879ec465167322aa0d273c5d6273514f54296d5451c05abec50c303fafed3eac9aa430406b01a8fa9450c432ab24953c24895144ec5f68ec513701ab11d44ac90ac14512729eb041428c40a428467f2a1867d448c3fe926511fbdeabf9441cd3ec5d4d6f32d8d6d286c9c2286503319a903143fcdce9a550fbad8804543bc076c5c50e3113ab39437c11eb5750d78248045434e38e290a3d5433c04698c400f197800d431c3baafb50c323ea61542fc916a1950b3200abf142ac1ea96d50a32dca2d5427c8fabbb5033bc180453efc9c2a7e4fbb26fad3119fc06a19f4ea708a83bd376c9a23a9494726d8dda2528946b8faba9376c9b604e876e9e68f7e253907a3764fb708fae053ecc1eac4d4fab2a1aa1a0be4f5baa58601395c086ac0aa5aa184e4729fa239343c56207284f1314c4121059d1d30cc4fa140a085301df2a7ac488bae88889274cce268948af7f9875e7f548a729f9c55227c92a0388235222c2b209483dd1e0dffa7fa8c527fd426328da26d082c75e870417798398c1) (packedGroup 6 0x49ccba666f524b1998dc236e84ea36a85ae93f51ff3628dc236a8dba05d827e19985ae47f84ea93f9876983987947fcdaa37085ae498827e199824626e817636e896299891fe0ac81d209b8e96420a5f2566a4b661e51ff80a9249199cdc205d86665e647bf2449271199c666258b01a49f466709f853247f8dc25ec4033199804600c8c261ef527f37097a949ccf123418d85498d26249c527bb8e96f149dd6e64eb526349e927609fa4b649893d6a6c93cd498c532498527b2629262440927609f9326a6c85324cb527749e926149ccdc24e35267192a1b5498c1764e451ff3388d8a919515b4f284e24fc427f36a93b2262827e440927109fcdaa09f81765f68daa258b01a60b427f36a827e54a4f132a48a8e949427f09f915a47fb04636a8dc23c48e82912a3263f4af5a2258902a16995a17698dd3c4f04636e8daa3708d8a2588f1147fcdba36a8dc2362896216f91fe14c8f1308fa80e99e81d20ac9a6a64d8f1263151ff08f8e828c9a6a65e4515b36a81763628dc263e987e389c5da47fa58109fce2614c8e2e389898a458929a36e8daa3708d8a258915a268827e55498de08f890297f98c6a0a82b109fcdc236a97b6370929a389827e36e84eac57515b65195f669f8f12635427f36a982e38b898a4588daa499827e075981d09fcdc236a89a22fe827e49f915aa0395e9456cdaa2688dc22fe827e49f92764a0aaf2456992a30992614a0e80e579527f49d8e8a9128fa23f489f6204927eb0f9a8a3099a4d49fda463099a6549dc90223c9a6909fc9a21f9827e55e960a09189029c2826d389d29a3898e2e2fe817636e8daa370898a25e896227998fa6718246268927e56781f20ae81624a099d6240a5fe66d89160ac927623a81d2669869e09b87e6b7087854a0cdaa4a192823898dba36f897a25889e624b88ea2b6a3861ea8a62bd4a79e6698d8666d87e6333b14549fc17636a8dc216b8e2e36e927d4a6ce2e05d8dba36a8dc2258927a16ba662567927f63e84ea61f84e2176a17549ec962c065277262897ab17a73949cc17636a97d9498c812654521700680e9413c9a2413511b8df8aa211c417736a8dc218485ae48581760868dc236e84ea4468daa2588536491b00547dd64e1389661446c92e34f8dba36f897a2798d86083ab7a3cc417747d8daa370861216b81762138cee4924177446921605d91f636a8dc236e8d8a258821a18782b23cd8f3a64c94823c7a44a92a824615189ba494e676963511b485817647d8daa36e8d8a258ac32338861e3cea4aa97b89aa26e821a08ba3ee446524b345a1dd446d32252082c291994790acc9168fb417716f91f636a8dc218485ae36e898a362896213a924a0ac9f72446817694a930a5538ce2919ab96488954655081d2248a3ed05dd11a36a8dc218485ae47d8dba13a85be0ac9f723629252499926249a8176075922105dc17662e526b3388cee630526736a8dba258891649952533709251446d11a36a8dc218485ae36e84ea16f82b27dc97820ac8d8a47d8daa370861216b8dba13a85be7dc926a8a99785498d3ce8a993c9446c5be2628962244911a94b926207c821a0ab511b36a8dc218485ae36e84ea49282b216f9f7246c9272c6c911949ccd062448d3e16fa53649881f28d28adac11526b37089628c092530b09509390c1f20b082ad0acc5be26292620ac88cb07c82b90acd2523708dba13a8daa18485ae0ac851686347df02daa5d0acd25223287de49882b216f8daa370861216b8dba2588e42499c21a8fb4e4334f92650accdc236e84ea16f8daa18485ae26282ae0ac88e639082767ea85167d9526337095091f7d24a47d8dc236292624c3956a1f7a2a655b47df33b89ba3708d8a2588f6255cadf696b9566557956223d87dea79526316f898a94a91f63708d8a0b092628a997a93d8cf62b56526337097a5232c5be26288ca498822e0ab5267390827682b526337091f6492891623b8d8a4c3972255a5253370976d492cdc2b9b52473b38aaaacd4f3335ea9727a982e23cc5243022afc1486df7662c51f7370861247d85fe486523fa378f3948ddfaa7a485027f04543150a18d48bcf3a18851f74858daa47d82c260b51f747d89a23708daa485921a16f92360a78dba13a861216b8d8a5ed8246138a5827948f2608a8e929879c89486cdc236e84ea36a861216b921a36a922d48dcdaa5e4522f7dc9791489cece21e521f2448d3e26289622798ada8bb521b36a8dc25ed52173708daab6d52133c78f3547fe3fe3c951f736a93b147ce0aa84883460d58352813a1b2bf19c9947bc84aaff51eb1109015479c6fe9cc51e347883620d79aa9478da9a0da9b49477c35682751d700583ed3ccca9629848432118842a1f4ee70dda8e50c8cac20c84c0f2dda3ca3168aba3b98f3230351d33ac8ed60f151cf20f884ab4451cb01eaaf5470ca720d38abe2c351bb320aa0d455cac645551471b3914545dc84620f8a8e35e8d19455c8462108a8aa1e5113)) (q (packedGroup 6 0x2608dfd3edc9ba3ed8ce25af612308f98228a79781199c666ae160ebbe1a7e9835c8b24145f532409f51834e89abbe60c706989fd82ac9a2a475f2f04d849ab8b5d737cba91d698dfc25b69819630e6ae66e513b07c82be17d910244ea53a07e898a35184f638fa01aab9506726898c24199781630d8c2698881275c609f1699fc5824d8c69f495e9820c246b81605709fa7e9813c49e462603390f96f180be6265e26023a36a78d805d5ee550a55257a600f17497817f9e80a3d15fd75e0981aa4b98217f4e43a5e05fcb0b39fc57ead69ea4c9d597e1f092607ae4e6065f7f95b95197dec9a208fa9529398d8e6075f733f4af597d9c1360995f537cbaef94b9cdc209589ea17ea78e4b9a2b1464c5c2464a586225889289a8f357cbc4ae96e5f2b1218472b92ac917c5d0de15e5ea715a9e931598e2b437898d30bea9238aac6abae47a324882c207c8235045c0ba233898e1e8811519fcc2e19f5e7f27a84ee139af1a331b0f579dc4ee7a95e73020afc179bc2ee0b89ea5794cff6807961178edcaa81783668745e370d3a0ad781c14aab05e0336da54a259859177fe172821835e7365df32459ddb20faa568f44d4f32d8d4d768dffe1419ea1765cbd25cba55a023a452a185d8778485027725d7f7fd9d4a7e390a27f75d6336d8591741e132741a0ed756e0eeb45a131753cdb6be15d4374d87ad74ec8c27de5d378cea8961ec55a7a50831106bcbfa56981ae5734edb2698ed93d6cf5a1955d2b310a8ba005ac69749c9c636b8cfa37f5d1f461aaa68075d171f2946d741c3fa77850af42b9d0674583fa7765d1783a9d0710583fe7615cef20fab91078eeb67e9404300780420785cdf00a80120785cc307589ae8b7a6554bfc916722476b1fc86721da4c534bf8c527d4840e75052ff7cdaeae74a509342492fd726c11a0aa5c8b271a572c52b185221c9c62215b537b084167405b4b8359d96105a1096cddb360fe840a7b65b3774183fe7455aef40b98596baf14a9495ab70fd840e7665a9b6a6a0356abcb7a31da3e14bfd2fe6aadaaa106a0156aadd521019d7d052c03600681496a6e0da1009dbd6a2e16a69fc41a76f5a6bad38e81691c016ab65a27759a0360fea02567fcb1a91559eb2aaa88d255c95625b8df5679c136a2859e312281aa0649e4966dc48a80184121039e1564ddff6193a16964ce47a17c8b5a8e68d4aa07592b90faf9922ac8aa9a65163029817e05e825245858fb36d845e10a8dfaad685928f1915f00d915d5faca468e8575324096f15a3c8121ff968d5d0ca360c5573307e84e6ab95723a99a5ea8be84ee88f881600a801a03aa8015c5c9c68ab570f4588966998570b34f827e38e56ef1919fc55bae48a9ac56d714c9665484c5c29609212187566309f8f29597cdc2ae155f7bfe9d59481c8022e99205542e4f24b654ef1ff9efe0758fd291294ed53ecfd2a01537337085954bfd09280ca0d21009db54bec9aa3638d2a33794faa3e4f8304e8e923e0a772aea4e0b29e92b23828bc14bdc9a25c2a25118cc63204b52f30f9a8960f8825e26352ef7e1a3bd145df2e7d085167ce4b432d0a2614bae24690352e7234a7414b8c5c298852df271ad014b6c92634fa3f14b5c9ba9bd52d3adaa45e8f652cf207a7294b2c1d699e92c78b6a9554b0c64a7e9428f17e828d4aec0a61e792a94adcc4ea6d52b329e806219d52af313a7554aac11205e52a33218c8a1ca529f5fa85d6544529b29c836688e528728b9aad4a0c0f60d284020f3527f6d99aee10284026d4526733c8cc9498ef3236152535f3924b54798125e19e8e4e952470baaf6eab7523724488e90a9c8ea02c82a5294c7fe29448af22b9d39487c9a2bf98265481c94a25397321db520362f9ca947fc246a04506f4999fd1389c24626eacfe9634d8b1949fc5150c54286d466736e8dbe93baa4d0a0ce82225b0d909fd06e2628176440926209f866636282825b985325494283362898a44085320a04d8b3628e2698385325e3506f05d906e14c8962c06898a44095f25518962c06898a4408daa370afd941bc27e199a4b605d8962c0697852b3d06e9634283a6c954d05dc28247f892e34f8daa37085ae498827e199824605d8dba36f897a25889e6492920213a9876481927e61c87be2988ace8d28536c1e820648d8f22a894acf34f8ace1aa8d866198cce23fa2cd3c8f0c2491428347f8daa37085ae498827e19981763c882813cce4b65e24f2305d827e19991fe24b896228387c28c0a66234f8daa37085ae498824636e8dbe25e89e616fb04613a8f224809536481b07a086820e3cc8796487986e61ca7ca3c9ce8299e4f23258a66292d950d0a0cdba3708f223a782823c98f1e3a4906a5d0928213aa18d0a0c92e2588a0e1f0a6620918d8a96092024948e8234f897a25889e648195360a0a6e6079889661b88ea5c486b261c87be94d5283140a58d494cd8a9608246aea98693c8c24626e8d8a9128f2292a92528a6527f23c9711) (packedGroup 6 0x108a5e28f861205da7ea3058c265c285be14d892e27989ae2728d1e5a28c7e726855a37c85a212286121b786163cea44a49f8122042527f0ba82e200e874649f898d726eb5aab8568b0ba82e2007803a5a2990f2f68dee056a9921b7568b0ba9072168991d41cc2ea0b89071272c2ea0b8861205da7ea34f8d8631d8c862728dfa16890735a290921b749cb18481769fa8d3e3618c8631d8a5e0ba82e228f8c1e643823e0f8847a04882723a0a32689d91b10f8c5ba79b410345f861205da7ea5c28536309804630785be24b8d3e279884e41cad865b49f623618cce93c81021228c7e32284c61859d2a19b83e2b1a8aaa43b8012bcc8722a1543e316f83e2048861216b89ca1209b97310a01a72649cb18485ae16f884e0a5829e0f88122120acae272898e6e5818e6bd5d2b3ce8b1226b81d621943e31858f3a912810b0758265040c61216b96d2a888c263078c1605d89e60f88842b3288ea8fe89ca040ac6a3b390ee00487221ae4103042898e09482960fb8472040a51a01ba639042ecae1d1810a11c43e30f89d2a64743e30f8990a7945f63011892e34f89e62d18d7a918a6462119a52139507341c917e24b8d3e14d9a723618cce5c285be64b48a316e88a141cd17e24b8d3e14d9a729e3970a41c848a24b8d8633385be1858f3a2c4ade6547507345f853634fa78e18481769fa8c26011892e69c8d8693c9072a889f867d89f7a11982ce7df5f7b45f861224b8d3e14d9a723619f622aa90eeb318ece9e39f7aa8c82ce08d5f6345f853634fa78e18481769fa8c26011892e69c8d8693c9072a888ff608a84a27e79f360d39f617e1d07218485ba6428ff608a9f7f1289f917ded17e24b853669c9239794de5278bc22a7f15a7318481769fa970aa888c260118b3235e8c76321a646154856e69a830e8079612817a1320d1a0ad69ac47679c847d694c02a07ba855647c476b3b847d643cd3e1d8a78e3058032640d10e29858c73238c7678ba72119ad902647b0fa643403319a803145fd17e631978a7a3884e1bc952164bc23e64b58175bd9815631c4ae631592f99e82828b058172708cfe37d570f291970d1bcc92e34f89e607cb08a0b0b0869988816256896623a82aa1bc95f61e8517f64b9a5245f98165e25a6794da7e945fda6669aa4a25e285be45f8f363ce8f463c7a44a9489efe1ffa65a644517f6999a6a45f9a6f128853658b5a6b23c89ae27e8fd291281d63f7a5166545a6723c89aec2b89fa3f98f4a18aab82b4a5a5b17097ad694da5264b5a573f79791694c9ae989592fb6698c718485361359fa6075a62962ec53613547db09185c21f658177a395213bec4e2896a9023be8896224a269601c9660aa5253184884e49457570758cee18a92d63ce57235518fde554507353494de3f7c1d641c47db3f7a6791f5c7d664f87d664087d61f6991d5c3ca4e30e56eb9988966390416fa17816e01256a328094e54b8d81639fd81a31c902239f92e25a8951abb68162608a00eb828f4239da27e5fb56a34088e7e4b8892254682c25c0a4465e996a260752e312ba8c25e045c708f85c6b8b4e7f408981231c92e240b8fe639f8f4a3f3a3265fb978289d951ab82a27e16f81620b152e35e092e25e956e309182715a8ed5a3cea4aa26ea5f147fc5fa0b150b39a3826540fd0b240fad2544ec11623a502331c97c91cfc73e2e74c734e88c724089f7d41ed822c259781408d02231c907ac2485327f5507b31ca56e5468c72408907a7de982141ee47a7e19781408d13a60482cac0f881e5fb8c7295b907901cc07240880e944ed1fe14c913a31ca56e8485697aa88475577cbae5b8513b5fb913a14a969631cac4e14a8dc217c8e3ab168d46352b03e5c897ee31c859ac6095dd5a5da526969a56b589695577d4e65d5a59944ec2ca6044ddb426a522a014c735e98dda31c97ee04e82be752a09e0554ddb14c8dda31c913a577a9e25e055df69c98ca5b99a6d376cc72578981131cd7a631c9dd285e97ee26d8dda57787fec4b89fd376d7ee26d8dda1ff89fe3f3a3269f49781376d1fe31cd7a631c97ee37682cac0f881e41ed51a419df766014ddb60497ee04ea8063f38fd28c9a44aa4aa09131cd8165e98dda5fb8c7214c907a7749066604507bc079dd204e824626d9a5ea80a0a931cd7ee3768c7241e95e3aa5970d41ec5325fb906669696ea62e4c7331ca9da69c853269b852ab5896a131cc24631cb12e82a4c732009a5e696afce2e9a9ca695907a40d852a31c969547fddd26044ddb5fb8dda47f992e57898c6774a25d631d92e04e9a6669aa92947fd7a65468dda47f9dd289551ff5fb8dda47fa792631625f9ab9a51895e6ae6044ddb605951a608a2565fb812e16f9dd260497821fe81ea376890214c9819895d7a660597ee47f981d848d81e8489519884c012c3a61f72058a1d5d5d7562eb9a6586ceb4ec5a4b7f34f96f62df617b08f824655a61770559de1251cba6200894584be4aa912a9a15afc95e))) (q (q (packedGroup 6 0x99ea2c25948e8a3a3a44a3338fa23ba8fd245f885e27d98a65c1874e1d482f6123841d219dc9a62489ae58395ca0758cee04e82664b18e8a56d8fa25d188222d1886608aadbd624dbda6248fde58358936248fde6f658937a398e553fc23e59498a662494feaea58fb17485d655145c700385c614d9d0a74aa2523f98f4a63ea4e174add0a53b9801742c5369999d0ab64877e07586163cea44a099813a5fc5d0b999983169cc13a4b158af62b97951f6c4a21f658fb174a63e586477f1749785171c12621385c607c82c299889660aab086207a9c657d87a214d877d53fc4a253f98f9433c022012402f011a6363618b323238df625e8f7200b90cd63ec7f603381b9631ccee04e903a09952c74b18265172cb46249a3f5129cd7a37e412763185ca129800e69c9d0a37398fa0495d0b54b9c9b7a3979569cc5ca99984a712998c7003983e49f978958ee9e25e144a7003963a631a2523f98f4a49f84a614d9619631d27e5e1563b60ca2523f98f4a129853658e58b718485d2a5a950519ad4e6631849a9128f3a1748615144d4e6999ab9e26b98b619a81d66318e8a3c09c9a3339a721445c9b99989c237d8ba253981366318e8e3ba9d0a10758b71f0955608fae2662d88167265d0b9099a730bd8536538412712b8612181a872742a14686d83f2115844a116842677ba06e87c812683e58fb99984ae74285a284c98fa778813a49f9a7254f5d0b12b81d6b7198c5726d8a64b29891049c13a049a332a585c1319ca1c16f6d5fa7a398d9695c5d6938575749f9545426c5d6c4045cb172983a003909a172983e69597ad172d09a00389ae5d5ad2a5ed824661285cab8b813a5ff5a5717294c5426d09a0039a5569cc5d6075b101695d84a49f9791426d09a003975660f9a565b29521695d4ea16f94c52b8c8ea2b8b061643c5d253986227cb8f36253a505631df665394d1f0758d1d62bc5c25ee509b003909a60e98ae003909a60b98c626b9d71631c5d25e458af003909a0039849426d8ae631978aae9a8ce426a522894ad99631c4aea338fde5e158af60f975712b97555a2e42e9a054cfac4a251531c9ae33ba48ea38527f075aeb148fe43a5e545c700381d6171aeb269581d6bac98d615d9785171d8323f798490f8c5d2777400f0f894c6248b17e1f0800e48f927e08fa67a3a09e8ebbd985e9b998ae171989d531d27e48f800e610ae625ec527f00383e249fa666549527f075800e48f884e49f923e213800e345861216b83e20b0a9ea7f0527f579960a488957548fc00e48f9e8e5e3523f00383e2218952545fc5a2a734eff1a887c63e1a6e90f8c1d600383e2c3497f9347ccee4b54b6b48f8621297dfe28704a3f309a2b9171c5c6b7d9789171c13a26b84ae17148a390e9525218c2c25c0466b173823e7cb43e30039829090c0a64aa4177168a895042e4922f3a5bd040c5fa8ac409b9e385fa239a725010c5fa0958595003c6122138d3e45f853604086f205da7ea0038a3e2978042b61809a4418d1eae78c8a5a2409b007803a05382ea0b881769fa98c63218c8211eab9e35e83e1003d17e184810221386f205da7ea3078c162fe970a16f8b6a011853634f89e626ba7660429106b61aa22333800e2e88a9a4448842b328bf2418a72a9c8822a086b07a259869e02684663fd88a21c8992e19b94ce53287d28e0409b164a9320759ef674281a67b3400f45f8536184810221386f205da7ea042aa2234fad864418b6a011a76630789e619a848a96a8c8a131822a086a7222568966c1e800ebd2844a1088591003ccce5c285be26b927e15586168008f3a9128efe2c481d699e8512099886221982422a188f6b6f86ba026800d49fc17e0759ef67888196704466b21381021bc861245f817634f810ab61853e4418cce14da7eaa888b6a011a7662fe970a16f892e3128cae20881b619a855616e88a249facee2aaacc643b81d66f684a27b09eda4289ed549fc47a3fd89cb01b9ee205348a3075992e53394cac3e94c519ac10245f810a32b882214d861205da7ea34f91062da80469d98c1e279866ab1a8aaab318012bcc86bac1eab2d19ac10245f810a32b88224418536184884e1bc81769faaa2234fad862da80469d98c1e305892e279866a73e895a2599a528f185922288486ab0aa25228c1560f988a27b88ff519ac92e34f884e45f810206d853618486f205da7eaa888b6a05f8c4a08a821a3fd81d67bc9efa7ad9e2229b80a1042c61205da7ea3078b6a7d8892e14d9a71040d17e14d892e34f89e6184884e05d970a9fa85be2fe8c26305810228f803a00782e20ba8a5e010810a5b489ca3338d7a347927e1228c7e322990e7268df21858f3a74aa44a2c4866e1d1866a1c688ce263823a99e466b26b81d6945a96e19a5c9b0538481643c612131527f297884e28f8d1e0ba82e2007803a184990e297884e28f8d1e0ba82e2007803a18490720538479272c2ea00b8d864338c76321895a37d85ae69a83e1042c84e) (packedGroup 6 0x34f827eb4847975fb86f2383907a54646f35fb951aa429f76632adf662a461b5b2981d079c1ae18686821bc81e65e2a2768c98f361739a6e18541e790e81e61e584ae3a185d608f909a18881d23cea56a912abaa6284e87c3798e51e5c6e65e441e790e81e65b29795079c23e34f970a09f8e368e285be12bab8e9a481e68c187965df46f354886f2c3795291bcc6f226e89132da95c91bcc6e654ab0a2333a38a34f89be09f8e365c285be1ef891e18489bac69a44a92a92d637581d2253ab1a09c8122977acb612b98ba793461b0039fd2186466334f891e5bd8a39186c682003951906bc6821bc990206ba56a074861a24486e63a7b08248a8661244e56a07486e6198914abac9115198d72e34085363b38662244a636271a57695a8612765821a9808956260898a36db09e181a87244c461b95a81d21b9861ab428e8644b51337f39f4213f9fad44be56a07498da68da425186c6e6340853695a81d2244861255194d257e98fa086821e186aff6181a98255b41af1bc99021a0800e49289a206b912ebca989249281ae538912f24b861234fa4a29fbaf9614dad8a3058c1e01191da915a65e5428d86154a2e637e41af5fb954206b95ee17490b106bd12e44ca7eebe5950a06b4e9f17595cd3a1c23e3a146e75cba56a340891220f89e634fa7eebcf8d8614d82061b9a2e51bcc68200386f264047cb34fa05662c92d91bcd60e1bc87ca3a7ae1a97d9795583ee121bcd51e1bc89a224b97ba583955255594c654f560f26897ba643960e17490b2571590f26897ba954952d5eee0565c28c1630785be00c97b9640c682640990e2688e9e80b590f1a099025e1ad9aa30590354798c7268a62654858b32cc9e893a7c9a208fa2763a7a44a09ca3263f3a0c6a304ddb376aba5629f0ee5fb4b332448d062cc8d85624c9ce187588f1f1a735622d506174952d5eec61e3d1a52227e88fe54492da33d8d06640575754a95cb572a55254f5723139a4855c1ee1254755cfa03b13691288967dc54e390e98c91f2c23e268970a16fae711bcd7ee268a016815970a30985be1f295cd1a0c682999868200382c2931981e1bc94e260855bbb56978956deffa8a2557f60794e395497814b2c2c2931527f0b0aa81494e44a92aa45aaea520f19bad55219e9e2651485f26ea4b11a0c6820038866217920e5cb866e5e1927e5de520f5e0885f21785d249448671a0800e219920e4b2979224494c64b29779531e80649fb0d23f4866e074a4aac1a88814b2e55217490b25ff52c749f97fd483d20e5e152bf12bad95483e55260b486760497825fba8063f3a4d2ae9981d1a0c00e219920e4af86824b192ca5cb866e49f98a54b2d72e19b927e46499194b1d2c64af5213170ae7a48452c71a098314afd2be5fb9a5e64e8246c3b52bf92885be494d81242c97ed483c86648392524af92c6091b0ee62952c7219920e5ee52bf219920e49491925ee52a7a01b0d2c3b927e3f481d2253866e92aa7b2375527f04ea5a6a0152532199832483d20e5c285be18485aeb6d829e79889a21878f4608aa52272a819627f520f5e18536b64970a16f86163cd8f1e60b97aa366a581482cc269fa50b3937a805219c00e21990b2482a56a27a883e36d8256271898e1cc972e19b81d2483813a892a796099520f1e2b0ae4af85c5482f0ae60c520702e87aa4aa50b3003886648190b21ff813a26db0e2244a806c348fd2074a44a3dea4aaaea894a253876619b88823338dd66125207c38980142cf0e260c4eeb2b688e91a1c6862204b6b04e9206a044867c389821217e56a074aeb11f2c7ca18747db20fae4a8df45c795a8d02271883e27a825636d85c637f8df6168a37a76588751f2c7ca7f946df076abe51b6c0921c8468336a8d3e27a883e2448d0295a972e0608d8691781f21b9466b1a08881171cdb6c3f45136018a1100bc8f61f186d9003c00e49f802e5e3448f539849a643441f259a5650f8c5d6549412708f824655d400f00b800e611402f04985c624b841e0f889de123823e17581d67a3992e99e94c63338e8298da3263e1a85a0a181e6058851253cab9e270881e011802e34e866a1b792cabb598891b7d8524a9989519ac9c253c8db62808df65399502ac1920a4b1920d144c23e99e8e823e1a3267a398a2bb592ca62ca2be623448f12394f20758512280866a0919fba54f92ca54e466b5589a725574513075866a9f8953e4b19539123c48e07585d215d95c604e82669128f3a14d861612894dd123c1d655498c654f43e3107800e04985c60f89252695841d0f8c3e2a1ca4e255b9fba55143e314483e212387da494461b0d0861245f86de56e861a05090b11f6c342184a2523f98f4ab4386de45f8cce925451314d927e52e448f49f95510f8cdce5c883e25d5441f1718126003841e26ba87214d85121239e8e59481d61288b69144d57e55587da538448f7a39861107c86636d85361079bda280ac26144441f14d886654b823e23c89ae0759e8e)) (q (packedGroup 6 0x14685ae24481d633a9f020869fc1244c61214685ae096800e5fb813a244956a99f8e2657a491309681ae34582c2698451b003851a26ba656a7da8a23e8894e04e9076600a5ee21895c5146c25a546825a21898210bcc9c228092e656f425b0bc891200382f25df825a24289be979851a3418e9e5e84d0753c89be9989571146c00e0bca5e65df851a35a979d146c00e0bca5e65df825a24289be146ad6e283a66655987c2558955e26d813a241adf2333a88a4128d06416451b00382f2979977e5eb42f33a289beb4e890a14682f25df84ae3a7a43a09e8e86b0298953a2c2f226f890a146a43a3a78d6a621451b0bc851a5df800e3a2978aa6ea90a6444e8b096977e09e861226f890a9118a0e2778daa8bc85fe36aaec238f82e600e82e20ba8c7a3208c8a3a9adfa11e9071146d80226d82f25df851a4429955146c2f27ddad6e603450b9618f363cf8f0e3fa85090bcc90a26f82f23a7927e545450b00385c2484a266074a75e9de42f326f82f2b4e95210bcc00e5df825a24289be06b9522b5b927e56f95aa55c960626d813a36aa4468a096e242f8e823a2a44a5e2954a3338f0e3c08fea3ce85c2146850a46986160c782f2535848a3a9552349f80465df825a26f861254885fe443d10e54b552399895215dfd81a5df84aea30890a26f8e9e5de581b24289be49f977e3a795155eed922ac6510f443aec15dfc25a5df94f25e2a43a096977e53c97b95dfd77e5e2a43a5df97bb49f95215dfc25a36d890a26f883e277ad6e28090be5399c8a77c81365ddcdb67789d6637b9e161019e9276657579eb858d35ac80e35a56cb1f4a60953fc5da53f4ac32b08c114adca6a4ad52c319192c140cdaaa105903145bca6e45b56930d6afb55a2c7d2c05404337080414a6c0564a652b31d792b1499cd3a499560f114b141449c05a44955f3b6c800d57be622003541731c9415572c086964554740b800d06bcd5206b553b3078c16309804629855339fb8c16307af96011a455393c04e39355136ec9bad386c9aa386550b089a4f553fcd9a7d754e335eb039537c342bf253730b9a32d4b7ca9ac4f52af2ae92ad4b5e8ee003522ba49a5d20649bdd476c9be242848611d8106b7e425baa0825a24491da0b09529476c25a0b0800e34a8d8e62da4c144bccbe0ac509b891adf9096c25a0b0909a5e5448f174800e34a848e24da4c1426e43a54b4f83aa484713d8c18a7024e8754c98567dd9851096c25a7cc800eb7d8d5208689be24289de20fa3da0acae9aa0e8d4600486bac1e4913175800eb9f861e44ba9a9096c25a5e2a43a0b09521096c2c209689123a189be2428f62b4e8f82a1b8e9e6884f630b0825a2448e868e287c208f84ae0038f62175909a188a5e244bc1d23cf88968f68feabaf4f6335a9a113a1c9be2428e9e571491326e825a2da89123a19801244c9ba0b0825a2444d6b00389be2428d69096c2c209684ae54aa8c25e4425b096ae6a3cead59096c25a26e8b6a5e8425b26e800e2da84ae3548dc20b0b19a26f89de20f8ce218a8f623ce8f3e25392d63fa81d29dea3da0acacf23518cbe44b80968eb825aaf9898e012811e4dc85be978951544bc00e33884ae003862a3cf8fea3568af65dda43a54451173c4acd1442c00eb6bad723ce8cce912aea28f64f8326f890a228ce9e60043e395ca215003c00e0f888a13a7c13a20089b6b568f3a3d18d079128d053a1c9ba08f85d69208d8e333a3da074a41d341cf829e882650f8d27e0f84c1ba7898d10f8cd060f88e851cfcc1a0f6873d387ea56aa484790f8c1ae3a78e1e44b978e06b83e290e90b25704e1f06b978e3a78e0e003891627a81ae07cacda095883e445861234d85d234189a244289c636daeb2187a4be0748f363d1894e4b7a52e3c3a4d29488cfa38789fe27e8bfa1f0889614884de7cb91da2f685a2ab885920f68a62a5c8ca612e8539442c5d206ba55242c9a413a7ce9e48a81ae442522b44b8e9f3a7800e2459116341922a49281ae26892a6610524b0958dc217eac961e2aec148ac1ae5fe521b1cd988d476e8065cf400f06b800e606514b12ba5413a1c1ae3a191925e348a306b978e06b88a1442c9a2442512f06b95f290e98d1445c1ae445983505dcdc201081760a3511746a8d05442d10a08faf3ab9c510b06b952541ecd0a8ab4e9f06b98453a1c1ae5ec4d0706b9829217cd0295a89c695d8db67658df51e5cd3e2cc8cf63a14683b46ac11079c31612041bb174968906bc00e1a081ae0798796c288d02333a38a2078d0606ea48214d85d608f885e8939219217d8a25a484a2b8741bb3418e0ec288d02333a38a1f089be96b975614d81ba174885e56c94de03384a297241bb26d953a55494ba033a42a128a82206e4d07277853620fb0a2341a38a20789be96baa8235c821ac1eacba00486ba2b6a05653fa90a6004d078e2881e01189be96baa8220f891e277853630bb0a2b2f8cf6341952e34f827e9faad223228c8208a8ff64424e87) (packedGroup 6 0x86d503b245912e94b4f832808d593cbc5021484a030968f2e7748a013c9cf82b264e9b179af11280ca025394e8b20f9099280cd1e280a472270823e0038e9ac378e8a6139872ad38f253a6c00e36d85a237f8d024438e829d898720758e99280ca023a1c9229a64a033478e8641c92e2280903941cc23e003a9f699e91aa61e4e8708f800e3a18e8a61aa1b26134e8b08f800e3a2503b08f800e341910a3a2e9e289398e93a1c83e24889c2277800e2808db6168903a41c8e86469986a619910a04e88022058e89469c23e003a24e5f0507308f800e61ea24e6624e872708e8540ec23e003978a89399853cbc25a41c91a614c825aae294e60b28c7208f903a7f1859aa7d8f2d46ae7623a0503b08f9039469c25a41c853209690720b2825a08fab8a31c8d160758e42a7d9fc26a5976a1669222657510f08f910d464d98a445df76668510faeaa67a5fb510b003986a7dd986d41ccd1e419c00e41997d940eccee40ea679419c23e003a29e5dc505f5f48bfe5f14fe737197553cbd8dea7899593a7c00e5f24e7f00397d9096c25a39f8e9e3c0951d306da8230699413c0d83258ea56e5ea4e9f0968e7e3564e9b168a5013a2d09a7754e8720f892227786be2bda1d2083911539fddd2003a6665434e7700397d1096c25a5b14e4333b8cea6a5450b00397d5096c25a39097861429831390ce42096a56e5474e430968d5b00397cd096c25a35695e254b8e7639085325534e43578952e39da9860b2a9e2390957939de9862da9552a788b6a55e4e43a7889ba390a7e631c908e33bab6d390e4c65ec4d97ae28c712dacce22da4d5b0038d5a35ad536556a9e25684d5b180800e390823a5f79772af4979934befc672a4b6b26ea5cd096c94e096800e2da950d347c00e5f74b6b53a85be0b0800e5dc97da5f797d69f9908e347a4c65f2425b096894f16688670b29fc5096c25a1dfc00e543425b00394ea16f825a61a987e62089b63388d8e1dfa745096d4ea16f800e5f097da5f789b633882591dfd252423425b494908e9f941776e5aae5003c25a5518fe63d2877eba7825a551877e3f3a32689d800e5e291aa096400f003877e09692d607495463f3a32689d817657b95f248f85be5e0a6be00c91b25d7887d003c25a551877e3f58fea003890257b923e16fa64e09fa5963498e391dfc25a5518fe63d2817618798b61df825a5518fe63d2800e05d861e3f48b12995886605d98c6096486754b85be00c910e546477f0038176096952ab939505174e11e13ea035096c176096970506bc916b2f417705d81ae17495463f98f4a00389a23a6a64a5db45d35518fe63d2ac1e00395463f58fea240a88a33389a234a95ee17496ba9db91a2989a00e5e48d6a5e246f31688bda8ab45eb21998d5142e9e25ea41af05d825a1df800e34aa4c2253861e3cea44aaea825a5fc4177142817606b85ea091b0ee464977917ad5463f48b12268800e17a80225db91be57ba65616f97a6bb0a62669645eb003976eb9397b506bc17614298ae57b417714286f217a8b6a184825a47f95463f58fea3f48b12003890206b817699592e105dcdc209581f227a883e24589c6045898e23a81763498d46357a23e9d74b6b5c095463f98f4a2da95b917ac5fa17aa0229af85a2309a78e0a395b6aed45eb5c0853e5518fd63fa8fd292a800e268890209e8b6a46d979246ba5ee57ba5963388d9636485ea34b8d5a3748f2e29a8ff12dad5463f58fea00389025bc8cce5b68916086888219bae4e4b146f31428b6a5518fe63d286f218a4b6b00395463f98f4a18a8b6a3f58fea240ad3e1688bda5e58d325bca44233397166084b6b5518fd63fa800e2409796b9198492d6df5a13f9fb5228cf122d6450b228825a5e18b6a0038d32096a76e5ea981224589c61424b6b096982e5ea8e9e96148a309697860968e86b66862a3d08e763cf8fea003861234c88a247f8162609a27e5fc48a3096800e69ea57e681892a0969a7a06b800e9db8e7e2da9a8627188a12dac9ba2da98013a1cf02096978607c861e16fa726058800e096905e34c9832096800e9db9812492982e26e8ce23a28e864124e8b0038ce2096a76e6048916965888e24197e2039a9223a2980a3e2ad4a5fc505fb6486293c0c25a5e1825a0038d3260c8e9e60b924a9db98113a7cf3a096800e3388e8b26e8e8749497f135ac5a22f6971526bc9ae26d97ed341c81e27c47a39cca6a21e84913168b05eb97a2711bcc4ae60f461b0988ac9146dc167c281a274342f34178d5d096c25a06b82f257c92e2248851a2708a0e5fb881e419451b09682f257c861a09681ae0bc95f24b8827a1bc448f601a6610bcc00e09681ae0bc8e7eb56ad4699542f3003825a06b82f234aa5e69db92e2146a66655a8a021239541146c2f2096800e34aa76e55f42f3003851a0bc891223e8ceaa28aaf204ea666558491324485190bcc51a0038912a28813604e94e60bc9801244c25a9999519146c00e09681ae1848d16)))) (q (q (q (packedGroup 6 0x49c437f83ba1d60fc9de212080f68628ede8d592b28709fe2682a38903ee0ee87583f204880f6120a18a8d98ee28708e661d7b165017c05e21984d503bd34e033942d017c3f2464853e0d080ee10b845e114a0ee778a05e03d805e30f89c226fac8e0399caa03eaaf62a7801228ea1da4a0833e82b40fb870ad420be91123aca1da3b58b760f4405f83b8342464853e6e89ba641f80fa72a805e870a862b638012aa0818626f9e6215c810e1638db62e0405f01780f60be8eb23af8ed639983d206181462dd9e621d4a1da1e7a1cd03ee0ee03d83420eda1d229c91d268b40ef464853e0df8a260e58e5e72aa0ee87583420fca05e12088a63ac8ed686280ee03e814e7988012021ad42a924c3f464ad3a49c92e630f93a9289c37e1afa1d60d083f2108842a8179de2c1c8ebe3b08f5e3f292b28708a2672a91a61af9192b4e92724b98c3e4b24a271af83b60e086fe874a0ae8738c5e470437f875919214f907e0df8a2626f912e12090ba9ff945650e9c1251f512f26f837e81783420fc842a778805ec1c8ebe3b08e663d78e5a44b9caa469c1a28738a067f1512f0eda732874a1c21d792b21b181464ada1ce03ca1da4ae9e61289e1d60df907e464853e28990ba4ea437f113a366778a1c20df875e50b50bb3979caa83ba1d612d83420fca05e12088a64698eb23afa1da3b58f5e86280ee03e814e79880861e7a1c2449a1cd397e1d683b8b720d083f20ed839a0e0a1d2120a0ae62f8abe8e99e61289c3420fc919210883d610aa05e778805ec1c8eb23af8ec6399a6622489cfa2838a2672a8186798a5deb7fa1da828a0ad289c216b33a3de798a73203c8e5e87043c7873874e870400b3b18ed6a4e83c60f29e620028a262dd83268769d1282b4e5f1d78145292e0ae2db90b90dfc39a0e794d5034d8b6a1240570d083ae0e583b20df9caa817a1d282b809e015929a3af8e5e0348a4a1af912d559d1de82b503b8739de21d5875240e555f7149e61554cd36b064ae31e7a2f9238c8e22378ae282b554f066819255352bf4af99be12a9675553e1ce72a80e620d554b4e695474e787c64e55543208951f3e0a1cd464d19254793a554deec650a55234e4938e1709389547c2c27f1551b4e494ebaec938d535f002874537f12b93914dec91a87d4c3f30fa1da4b5db5e4ed448f07c848d469c3f2135844e1178342817a1d62298c4e3aca1d23b18ed6bcd91a51fcd89a67c87f268552cb0d083b20eb83960dfa1d272aa05e82b8a72715aa3e470510f20ba1ce4439a2a1f49a49443c82e873880244352c7950947549fc7d29b9a4b93e0c1a606681aa3e0527349c930534bc3560d183528748d2e817527305f9e62494c1664e7523f4c6931619c9321488c5da41c521351886725115203b19812d46dcb86b2b815f05783ed46bc16650451ab4de9452055813e778519346488664e94e873a199c5469f02682b519317f914e86d512f20da1cd443c82e68587ea873510b2fb8baa875509b56c867257a507f8c7882a8735067503942650794165028ba619c903b875ad8e8704fb726caf1d3e0de624809de12eacbaa4df94562ec94a12eacbaa5398bae5174bab2eaa86924cc93269d95de68c4f03525adba5144e8749c9981375cc6229a9c3524cc9325d68ba65ce4d5b003813a561440f1039f3d306c3f213449332ea8bb268a47730d4a0110f8c9be242aa71096c93214c8e8635689320f8877209681363a48c1ab288d2a375985aad3a6baad490463a0889609985023574e9304d8e6f0fc859e85d4d5b39b83e260b825a0f887723568e870f8951e24c83e23c04e6f14c8931390c916389e5726ba4d5b3ed982924ccd5a0f8c25a24c83e126ecbae78549330b289310f8c77209689ba08f90660f8b0de26b813609c8e829d88e6e39081360fc81563894e6fae7881e4424e4337597890f8d0660f883f204d815639d8e27127b1510f8c3e23418e2608f800ea7d9191389c00e5fb8a037dd99950f8c3f20f8815604d9de228085a9375c23e9d88e9a3a08936b8149bb1dc825a0fc800e26e8dd6389a4720b0958e04d81d60998e8e3df9036390959612781565619dbe2eb876aaeb84da560ae425624e4300394f25609a725614e270fc85ba0fc815604d9de1375c00e4b2950d26ec25a1dc8dd626e8e8600382c256699e65634dd726e83f200385ba80a8d167f0800e0b0959a567ab9656349bbaa083f20b0813626ea17600395860fc8922722813616a815628095962dacbae7858deec2849bb003959a26f85ba56789ba3638b6a3388e2637585be556907e3a4826609c81d208e903a0aca3da32e8589280c90a36d818220f89c227794f2b5b97764b44773096983234785321dc49330fc8136aab4773774ab8a3458c720b281d639083f204d9e9e7819d4506cc23e05981b239a8e6ebb4a44a24cae0517acd8a84c425b3e085325b18f82280825a1dcaca24268c1ab28aca62da85e9426c5a641c47733e0825a2809832166877241cec66) (packedGroup 6 0x1a2391d5c19272a473b31ea7b91c4ca720d78ec23f281928619e621d5a1d9043e05e29c9caa84c835e20d8c7a8768242870b00286190023ad82fa06483f2756a5fa798406b817a1322a28c8e01a83f2043406b572a1c22a189ee32388361af87c20d78ba20489c5644d806a3ac89967bf8ed63f481923de9e621db87561cea1da8f2a93283b467b0d0806e6e89ba6902a0ee19ea1d20d5a0ae02a821203a8712b38467b2dc87162ed8836209abda02a8c4a3208776798a0ae8769122c5e8ac1085e1d684c89ee054a1ce319806e902a0ee9a18b7208586be19ea1d232b8a6a2c1968e0dda0ad19ee1ce875917a0eaa1c21d39625085c9ee054a1ce2948cae08583aa2029685054e13201ba1d6682a1c229ea40a83ba68619e86be1c581528749e62318912274f8ede82b90062c38ab63b9467b01ba40a83ba1328758836209877619e9e6229291228748ca23b78c223948ee65594a4b31283aa2ed8c8202a8a4a8764bb701b9b412e0c74e01a4153875a1d229aa132318808203f815210da0ee2dc8b0682b916a8768ca28618aba20b8ffe1dd9c212c1cabe2c38fcac0a4af3aa78835297e05e72a9ba26e9834278e834a326a0aec0bacbd28ecc4e86047033128c9a322a1d287686ce86043c78179caa6e89ba628ea1c20f1834278e834a6fe8702b2fa0ad0f1c08629f9caa2298ec239687fe204a2fe0f18bbd28ee05e72a86ca1d3806a0d09e3a0d29b6e82b4a278179caa100a0ee7148a0b0619e611e4dcaa1e488e3067a1311e4e05e1069caa1af805627b879287386fa8749e3a0619e62459a1da3139c3d1e4c1a272a47531af80fa29e92b21058f5e0698676062901e87380f6798875283b475731eaa0d19dc06239886751d4c7164aea1d24ada1d90edc0f201589ee0eda1d24a68eb23b581867989166714a1da8f2a0ed0edcc9601589ee2a2ab3283b818620b9e621e7a3ea0ed458f8179caa1d7841a16380691bfe13201589ee209867a1a5c18a798467b01d80a6aa683aa03a45932b183aa5c943c72dca0ed013cc4a72a805627b81a28738c9a322a1da0138776209404f2dba1d22ae9caa015804e870a3668179e3a10688a67088eb1013cb6e2ae8a6a013875e1b3af764a48f523d78fc23f1901e4028c0a2ed8b0634a899e334a94d03cc0f603c955e83b432327b88360df4217873a1d632b874e08542432a7a7a9085dbfa870410f2fa8b8675640574e9810e0559de2015a1323e0a1ce7f18a06085881e9989271085d4e6127813e515410f090805684c91923e0a1ce0438822207832277898be01b9e62053b06e0f59fc61a582168708fba48f8166512946619c94310c8c05684c8f82873810e20788220fc8242048818a7f19e6228180a64aaa0ee11f84720b680f63238c7a01d9a0a874a1da03aa1c229b8b768f28aba303a66208583420dd865e3b78ff244aa0ae3948d9e48fa4ca0c8410f015a1323e0a1ce164805684c8f8287382424649ba26e9810e778806e05383d67f1869628182160b2a1c28918fba36d906612b945650e867251f410f015a1323e0a1ce41f818a798879209080a67f18a0604891926e89ba6043898e36d82c2b3383d6446847d090dcaa015a1320909de20f1954272a824277883c6015a1323e0a1ce164dfc62818c3d0f1c05684c951e0649fc67988a0a28180feaaaadfaaafa1c1090c05684c805f0679ca9015de2e72a805e0559de201582428758c960dfc1a2873424372a805e0559de246a805646481a2873881e49c8256090a0ee10296c5090e8966e89ba60619fc67988a068f58dca263405f01793a503ec7561d7a1ce1bfa1c1017c05612e83f23129ba26e9805e03e86be246a5ae20889be0908c7e324845e11491ca876a1d21c69de28179c3e0d388e1090c05603e8822873805e875837e10a9de2082c7564e640fb017805612e919214f89ca778820a03e8c9603b420b017805646480ee2079272090b06d03bc22ac0f405f015919272a805e96ba9c6208a1ce03b81330689de103bdcaa10aaa6615c8196798405f72a805612e80ee0178c96117a38a40e405f01584ba72a80ee875805e778844e04a9e3a3269bfa0f1412b12e9339017dcaa01584ba464853e03e81a2108a1ce3269e3a4ce4057464853e6e8805e52390e651490ea46a910e20083f287388361af80564d5820a1bf87161c4a1c28748a6e2bc8afa524859210b845e114a0ee778a05e04a81320d3a0ae942a1da2dd83d23b7a3563fc867a336a1de35c82125d345935239356514a1d63c0875e3138dfa778a1dab3ba50a78da05d082d356514948e200a1ce72a820a1178452778a05e163de3a061834a798a3ea82b420b4d594524649ba26e9a1d63c08db637eab5ac1789c608285921639de211394e278e458f87581221d78a5e120420b108842a78e9de21be8209015c05e46a83f2015405f464805e44281562708db637f9de25398e022a6ab3283b8402583a05d0ede1da4a0a0ad0dfc6be464853e0df98be8afb06e)) (q (packedGroup 6 0x1058312a219de1000e1320d5a1d6318804e003a05e1049612121800212c86be3bdabda39491de798406b84c83562af9caa1a5871601a8356584809e8758c6245c8a6a2af82d60208436b1aa0ee37ea1de2dcb02a5acaee270d471784ca1d60fca686105870b778a886a904697875a1323188f5104ac37e82b80a284ca1d634b869672a870a58b8c66315a1ce04aa1d91c2c69672aa1d684c8f8234b961281784861c2a1ce1c589c91c2cf822d886be1c28b828704697028a1321a59e7201a4697875a1323e08d2e1a596112bccc561c3469784ca1d681784762298eb23b1ae66064a1da06a9e622b18ae287340a384ca1d631286963548af28748cae3288abe29a83560288b0a7988ffe3b18ed63f08c2e4ae815283b99f67784fc33f89ca92bce132875804e0038b463e08d2e5848af272a900a3208fc2bf184853f0e1ce84c8b63af6819a7984af334b8fc11a5cc4a84ca1d62d8a1d232b8ca20d58af230b81527788416584847e4ae869530be1320d5a1d6013800e817841258484764ae9e628dd91dd2bccc4a2d8a1d22afa1320d58f5272a806a84ca1d20d5a1d629a8abe32b8c4a2bc86be2c38afe3f2a0ee9a18c2d2bce1320648af27984f5372aa1d629aa13281784124a696123b084860648fca7988b0eaaab0012d8e132875804e0038f523f09caa4028c82873819a798a1d684c8f82320a1ce2b18b62870afc6584a1d681784862e086beaf6500b875a1323e09612312804e0038caa8768716c129e6204cabda01d84853f0cf82312870e8768c823eec1aa8734f830fc84161049de2aa1a05d3d4cd2e84c4ee701dac693b8e3763f84e6335d8d82084974a02b44db03399750dfc452136837e778804e39884be04d9611398c04e00396210dfc37e3984e6719484d50dfc4da82b8216778835a8748c9a0df4e6336284d528cc30e0c28a32a504d9f2098c9d136cd9e136842a1334e4759e800e4d644db367a1d683b83c682b804e048848a13683f2113a05e391834a0854e47003967a59d89a2204918a487900e0198eb23914e3310a815537fc63aa7f4d9f367844eabf4d9f362804e82ba05e00396225f3834e8748c9a87387fe5f04cdb5f38cd300393a5311ca968e74c3f292a3e5203c80e38c4c2f2dcb0291b4cc2e86f86d27274c2f1b186ca7294c132af8a722c2aa3e68b4c0f0cb8332009aad51d8c76283a4c0b20f92352fac90a30b4bbf0659e452edea2a4754ac34df93a9057d0de7c5815d2abc4a25094a87b549391297c3d69c14a272918ad6c324493b09849258840932498a260248926bff80762894a4b27ab10d289ec6a98d4a0b8068b92b2b8c45164c592728819a70047031c09e3115fc57e33184f5238d2524c14793234897a38d448f0b0848d1dddfe21bea3891d4ddd6872875e86e40af03a892e02b47133b5b0251c3e376b9947030649c291bfca7e71088a5164c1aa0649e5d051cbbe8d68145163cc8a9778ae2c318ad69e3445f451a1c1051c0f61028145114c4d60f1c6525bb43b72e48209085de2e72a420b10aa8d104cc0a603a412b1c58591015c0aa0e48bb5013de2e04a804e015810e778813e4e6412b015812a01384524da412b72a812a8738132015810e013412b72aa05e015804e0439de228983b5043c45e055405772aa13201a8056a56804d015dcaa84c805601ac19e778405784c9caa013805605583f204386be547a05e84c89ee01aa1d21c49299043e13201380565479caa27b806a043a1d1013c2168759de20829e2e0859de272a8a0a72a86fe874804e0d0835a6cfa0ad013c3c601589ee459a1da1bfa1d28758a6a01386be16382167788a3a4008f564aca1c22ab809204a83f20e5831104ac04e1afa1d61bfa1d229a83c601589ee459a1da28e8ffe3f18aba3138b6e04a882e1dd8c1104ad36a04a83c5013c3c60859de2875805627b804e20d46ff1639caa0f1821677880566e89ba60e78c9a0c886ee1c39fc6c1e820e35daecd163c2167789caa0f1a1d6015858e0138321163c3c60859de287586be1e4858e870420b082a1cd164cc8216443c784c951e0f19caa84c8216778a1d601589ee1c08486682a1c21d486fe20d47030f19caa0859de2875a132105805627b9376062875e03e9e628708836209917aaa643c708588e27784217085a1d60159e2e0c9c156113a05e10aa0ee0fc89ee72a83c68738a5e2298eb23b583269269e610c9c1560fc844e81788a63b08fca3ac8ed63b18a7e10aa0eeaaa9166870a1da1c0b02620da0ae1afa3ea28ea1d1085c32601ba132875805627b8156053810611d821619e951d0c9e13272a8326020814e03f876d0c9dcaa875a13281784120d788a63b08fca3af8f5e01589ee0558476041814e021a1c2449a1ce0c9a1da292a1d2318b002470819282b916a7984a4b46e876f0649e610c9dcaa104835e2298ec23f28eb23b18a7eb99819282b9e620c9a1d2c008a390c9c38e6a9400329c8abe4708ffe4008ec63ad8326000a239001e3ca) (packedGroup 6 0x1543136cf839103ce13272a8fba0e4a13272a80f20679de2aaa883624aa7c103cc05672a8ad20c49e620e3a38d015dcaa000a0ae01583b631f8c961308c92876a1ce87481967989c5283b80f20df9de10edc056312a0ae72a804e003a1320d483b6876870e0fc819e85d43b772a805684c800231e8fb903cc35a013800203c92820f3a05e0fc81428d3845d015cd8a015437f0438001015c52a82b9caa013800e000a1320d483b6876ae6606a8eca3b4a1ce3ad8fca0dfa1d2316870e0158a662a7b002861437f84c83520df40570fc815601580010edc39272aa132a838fb90e4dcaa1dba1310e1c3f24a1405774180565a743830fca7b90dfc00220d86fa870819e778a932055a0ee11aa966817437b006807e79d410b1b481090dde272055405b016916d0c9c84636e821638e4323673800e52742db5d99a0268a87c669242172798e2e0b541c70baaa5280e8a5e180415307184e5042e1c672886ce86e40fb5fd87f102ac01a139405710e8b86569400b2f78109000c0020158372000aa220008056002a35e84ca1d68768c5602a962e000800a015a35e84c80fa7989aa68e3a1d228b836a72a80760c540fb000800a015a35e84c80fa10d818a77840fb8d7a1324349e62062870902ae35e84c8ca26a99b4e0854057015852a03ea13200081529b5827602a8215054c0fa013800e875a1328768c565f4a1d603ea1328768c5601583428178412013800e0008ca20e49caa8d488a5015e05e87580fa84c841200081525848486015a132a88a1da315962d015e132a888055054c15281740573288caa6a98056085c756798415384c835e0d8815103ee05e03e800a08583b677880020e082da72a42170008386874a1d68768b6e313832208584b60c943230008386874a1d68768c4e0e09caa0d0800a013800e0dd99be38c9de21069c3e1af83210ddc04e00384ba055812a5b040fb36280f90c9c15604ac41a77840fb013800e58880026dba8be78e400b875800200280fa04aa132318a1d20de9b6d04ac0fa0028c4a0008d8a0db84d503ec00a83ba1d6000a05e10180fa84c8476318a1d20e396120d79b4e72a40fb002a1d600080fa0e183828749caa313a1da04a84b60559de20b6c1860b6412b817800203e838283ba1d6101804e00396c212083265f340fb3628129002c0020028372002834203ea1d683b8b72013800e000a05e1018a7e085a1320018376876400712c8ef63bb8eba3b580050ddc38a72a83120b6c27679842170d0804e0e084b672aa50e1bf400b83b804e003a1d6000837684ca6860029d1279891220f98ed68748eee12c836a085400b0dda1d683ba1329a1837e2dc82da013800e6e7a1da0f9a1d229a8aba15e96a645ca39612c8ef63bb8ef24018ff23f1800a3fb8b0e364a28e091b03223fb04d15ee1326e99ba2000836a72a80aa0848232b3843e76db80010dfc3769a1a1320f9a0ee013800e8758002163847e15e837d163e1d68d3a1c2392a1750f9e1d683b800281784060dda13211d96120d7836272a9b4e874437736280fb013800e00080fa0f9836e0de837684ca68672a96c20c4847e798858e45a8fb9163cca201a43e703ea1d683b804e003800281784065b0848211d838212e832666f40fb83b804e003a1d600080fa04aa1329a196c211f83e615edd1279891223b58eee12c81920669caa19ea1cd0f9c04e003812a9a196c20df967a84c9fc608a9caa0da9a6a874437f69a8ca1054e1d2a209ca904ac0fa0009b3e798812a7788186085412b11384c503ec002013800e83ba1d681784065b08482884832d028cad2ac3406f164815271d405f0fc83e5000c05e14a8001017c04e003a1d6000806e84c80a277884165b084860e8805d028de2e03ea1d201ba0ae000834272a83be2bfa1d684c8c62013800e9a18ee101bc0020eb800272a839601b9de203ea1d2013800e82ba1d60008342817841ac1c96c23b084823968fca0619692798a1ce04aa1da04e92b501bc0fa013800e8758002028839a01ba2fe817a0ee1018e5e5b040a3028844e05540a372aa1d282b8342817837e3138c5e876a1ce0ed916683b80a2798437f01a84ba0554313064a13103ec31284ca1d600080fa3128c56319a1da87383a62b1a132013800e875800281784125b084762b8954e79840fb0e9a1d682ba1320df9e62013800e0d0a05e10496c211d80fa0ee9ca903ec412013800e2bca1da06aa1ce32080f90dfc3420dfa05e0ea87550dfc04e003841229f84b23bd8eba71582fa72a917a87043130ec8001028c40602842d7263857a0468c41054cbbe84a41331c09f9104ac58e80640fb2b18ae1028d00e3ac88a501ace764ea40030dfa1d682ba132028812a874835601a800201d82d65848152778847e0c4818a79892ba04ca1da1af80fa4ab431384c9de2069a1cd054e132874835658480a28758c6201a800229a815210da1ce83b8b622dc86be2c142d70dfa0ae028812a874806a84ca1d600080760fca686))) (q (q (packedGroup 6 0x1a788b2b594da304393b2c21882224785ae5ba848e07ca6620b0855226f95f6954b00e1e882364f29f5a43b8cd5216cf626fd443700397c10f8c67223d8cee5ca8859043c10e0f889ee0968435335dea27f69ffd10dc4364eb4c5f04e9f7608f961669388166834b6b77494a9241c246730489704ea8a1130d5e6426a846576443704382ca31c9dd2a8b410f04397d604383110f3c6a2a13ad663e488b2425a6fd043c10e0f389ee38b43cf04384360f384c1111c13a3a08f76099acfac3943cf248a69a2708d2a27b825a38583ce4f8a61a414889646ba6c2b4e8d065028af650743cf27b825a5038922c5f89c22778db61689dda06096c204f83ce5078bae7858dee9ee90be1119e190f3d40e16896c204f892272289de2708db6776a69a385b17e1f094f2b5b940a42f941246b8deea1399b60f344c310d810e13046fba288bdd1b5d7eeb6c9585130c9229a689c234a89ee096940e5058e1633a84c216893e2414ab4e46b8f9ab4e8eda50244c3505940e5b0815604f9e1e37b9e162eb941e53ca836502443704384368e2aa8234a89ee096940e5098e1636389b2338a42a41a8f86934a752111940a241a84e46694122bd881e5074447208881638a443704389ee09694264be94150f3f1063e5410f0ed8436aa0a38a1f089be00389220f384460438cd617586d634184c212b914a188add24f946d7175800e979861ebc993ed043ea820b089be20f89222778db616890be7769c8a5398cce37b849a1b5813e7599e161018bae766810e159ad6e1be46d700390864c64447aa082c226fa38a24889de20888163e086d636d85a277694e604f8b6a04343cf10d83ceaa082c209d8c5e26c8446175abc9111c00e1119315317c00e50b931a241ade90f3ea820b0a38a2088816250800e31785d60f384aec294c5f003870e4ca49430038eee397470b317932910dc00e1c28436600948a51192122508da2501800e9999336b769489368c7f623e85a24e1813e33a96faa118bae51d8d065294943600800e511948a23e94b233782022c4904a5bc93dd10dc00e10da6662508f52248a69a3b88cd5250c00e168815653993a21268d2a250813e3688cea7874da323e8cce0bc49430038ee24c644373bd870a10d8942003948650d89b2111c906111494309d98b6c2a44375ba85be00384364ec470b003870a4ed4717059af451c2c00e1c289c299994f2b4e86d63688ef22f746d799984c212b894217586d61c54da33e089a600385a2539810e3688ee24c7410f003810e4ca4f83003931a515a86e512470b00393a23e087093d2cbaa3d2470b003870a4ec4f833bd8822c218d163ed8f821f48cea8864fb7208b086a7189228af86a6b0b822aaf74f830038eb6aee931d3bdc00e3bd945d3dad41e36894113d4e5e64fc4f4b2fbad2d3bdd2fa5fb49db09293e122dc6a224189da07a8d3222da2e10f3d4a60f394a13bcd466a1b947d3bbd472a1b8e753b8c5d68c296cd3b2d4aa00399d53add47200399a539dd9d200394a1397d59e0039331394e8729624e33c3885ad38bc25a50a4e2b54d941d26ac9ee09643e726a83e536ed9929ac9869368c7362ff903d364c00e4e34d2f16894e51c5c4ae1c54ce7134acb1335c00e0b0930e97993351c5c00e4b193ed1c3c00e4ed870e1c586824234c5f003931a196931d1a0c8021a046ff12b86fe1884c5b12b800e51294762008682175922d250c00e4cd930e250931d30bd3129e493bd2f7d58e00393212efd58200393151fcd38205587f2c4e9db52e0c23e5564b6f7d59fb21419f392d8d05e5f74b0706781aa7794af37099f9e0d99f352b8df9674c819e70b454b3698549297d59e179987d1fcc49e4e047c7173ac311dbc00e516932e95593d51d5ed5ab948f391c2c00e1848ac2003a8ce4e2468392a86821c246d3003906a420a4d23d2aba61b493091c5c00eae993891c3c00e51884aea3393c11c2c00e1a5ac1233b94891bfc00eba346832e9a4aa1a086fd1c0c66e1bfcf7a92aad351bec56a38a46d317586211a5cba63ed467b00394e9043c5d600390f643c949e34a849ab0790868c4a4c2c168f363358ce63688aba0438ff20599029164c1ea55444c300394a6130949d163c00e4e6457b600a5e64fa44c397993f912dc00e4ea44b3179a32911ac9a63da445f84e9da60689c79111cd8e34a919d10df0aa4e843e726c97ed0f3c5d6b0c43b700393b50e4c19a0699bd50dfc1a273a431300393ad09dc00e4ec410f175ac0d03cc00e4e240570039339013c00e4e540030158002001804e003810e778813a5f04057015a1320019caa013800e03ca1d20da962103cc0566db9caa84ca0ae0d48006013800e588805784c9caa01380020d0839206781aa778a1ce03faaaa20d8156053a1c21af83f211a807e8179f060759135001cd8a0018312015400703c8c4a84c9caa013800e00083420e48276876819e06a9de2873aaaa0558c8e87083f2111846a8748a6e83b800681742770e48276) (packedGroup 6 0x16e843605086a234f970aae7a7ee9d98536b3285560558c8a0b8849240c9db51a8c46a00397d611a810e0fc85aa16e89c24b98436050870a08f94f209fadf600389de730892205586a2a7b817e20f90be7228dee7389cf21019ea6739470b27092e610d94f2b7d800e562959a560a9ee48686fa3e184451bfdf7669346d300391151b0cbde1a8c00e280465ba769515185c43611a44b79fb94e69d98c8a0b886a1127de2679584fa790446b043846a12784b61858576a76862252a932e4ffa4b64f5462318b9709185c59a91e938112dc10e12784b611a8d2e99996624eb44b7043849e16b886209f84b64e686225c2a7ea16f8bfa2b093921858f4240d93b29bc93a9188d42252a876e52744b7127938a043827eb7d939a188925207a93ae4e78d3e12d462304385ae218930512dc7369e0449f11a849e12d857716994e512dc10e127a9da12d8576188938a34c865a1b094fe4ec46c34ccae56365465b4fe94022e98e1a3654623043849eb7d862219686c24948f191b0e9da4c1465b12d938d188e9dab7d817e35493da4c28ce2494ab8a3459e8115dd45e4fa931aa8593c112dc49e11a859a539449f12784b616b455b99985ad12de6664c1938ea6e9389127c46a34b849e4e6939212d87564ec449f043adf64e6849e4c19392b80927eb0c8eb5127c862043446b0fc849e11a86fe043846a12785760fcb092c60a47a2ea949e1fc864e7fd446b0fc85ba04385aa27089f212785764e6815609f89de04f86222b084d2196941e508891e34f970a1568469196c13e6b2810e0fc85aa1f085ba270827e277ae021969da615685521de898e76786c2b2c8dee4a1a9beb30a37a76e8a622a884fe75446c30c8946a1e3a7e9188c9c24b983f205593124cb932a126891e34fa7ea2eb9816134a7ba76d449f0fc849e1b0849e15d939a0fc815604383f2c248f49127c3f216e85764e6815604f8622507849e134acb237bb0a276e8cea50546234e6813e0fc8576055862115dc3f215d86d216a86ff16d8dce270864a8c08b691b4c57604386d291e93ad1b4c10e15dadf6011939a0fc85ba27092e627c87c21b486fe1969422432a765196ee0219646ffb7d804651b90da9d946d3b7d8046429a7664cb45770fc857616a86c377485b515dc10e15da476231adf6a76817eb16b09217c8d5201183f2055827e192aa822858a1e34589663208c8a31eac9648a965e479852ac0d8ab115dd392043adf64e683f218485ba16a89c24b989f21f09306126ae0249485751a8cc7a94f909115dc61639e85751a5cd9a9b2427b3bf8f75043c27a14c810d09ec9aa09e4593904ad8e32b446b1278c4a04facb26b2a37ac1943e323d846909ec10e09e939a0f8859250a94a612ba666c37933652289a64f7ae8e1a58eaa501469712b85a2539ae22185894a9ed8f39164c5920f8810e09eab9e4e6a666c3786961688c2e4f8469750589a65078156539813e2eb8f6a7858816b63a90e50245930f8827a4e686969998592369a4be4c2914a5e245934c385924ee46971688156539813e188c49ac5443e3043827aae7939a207862250a947699983e24cd4623043827aae7881e53ca4724e68622385940a504b0dea1394163e28f8e2c48f164ef8edaa558d3617981ea3cb465b059a6e639a8575188c10e09e939ac37a666196ab9e20794f2188939e1a886964c893f21758166835ad651a5c67262d8606878a6a2a0c9fe21a0df1287e850681b4623999ab9e20794f21f089c236d85a205594e604f849a76f8c963268df67859e0e340a83262d9dfa188923e19c874a1b08f365198f86b21465b53c939515dc13ebbf43e30598da224797462088b4608a93deba3872a07a869eb59427b0f8939a09e857650a94b252984ae19693361a08f3a1bf465b52c94a62e9b086998881626f944652287a219ca202853845a2fb457709e83e24e693b215d93924ea84ae1b4869515dc9b2043891e277b0865ba848e07ca66216f879a25689be23a8d269bf908e92a869690a8cee51f427b4ed83e24e688b209e85765078e2a50493121a5b08e41a457709e939a0f888b2363870a15d865a059a4ca5e24577316946909ed39a0f888b209e8576507941238581f2200a5da1a545774e683e222ca66226f870e51f85765e248b350994a251c89425ba848e16f8162af18d364f643e34e4939a04383e2207a38a38b948a22c944648487f687f9fe2904a73214da07a8839cca0d9936538bc10e0f8881e8e2939a4ec871622c8e2e17593961fd860e87a48b320792ce2478b4608aa4ad1c5c81ec2143e34e693b226c83e251d87d21cd88b24cd81661c58822368d446a138f963abae8a4f7471751d87164cd48b3c21848e998882205889be511a7365228f8a48488f633ba74d0f8d39a4ec89b20438d8e36888b2551930617583e2c288cce90a906a9b9939d0f8c5d64e583ce51989b20f84e2f4c58bde48f87f633ba1fea0ca21922cc91e5d188222d1822a92f98b61ca930a4f1a4c2)) (q (packedGroup 5 0x111978a7fc8f0655c4493124890655e449308f9cc1111ccde2e99e1e11ba22d050c1b2099846aae282ca0598bee05584925398142345acb25b79d4506cc2660b2892228787c2043846aae28c72a7681661309a42570989e111a4b6205991616681b1130c10e09982ca11aab8a31ca9da34584c2b6c95c5130c9d27ff449319182650a1d60a575869655d41b35709a3a68781b25cf42670438286130966204381660998286247827e34f9816ae7a7ea5c289c234b85a21558156134873a4248536af8428709989c211a810e09f8166277892213084923a2861618d850a156a282196800e04e8286a6e97990a1c286783465b099846a043827e05984c22708922124855a42f8dee18589de3a28d2e01a813626e455b09989c2b4e846a18d855a1854637248846a2778266270810e09f8166130b17e1248e8a003959a5658d5a18d958a205a2822ef8af6783463711a800e130810e0598266248b17eac58492356861626d87c2b7c8dee18d955a091abaa3a3821a3df920eac64637130846a00382662708166565861624889de043827e1248e8a34b85a233944934b8849208fa9f61424493003959a35686f90a1d78a6198af661e426711a816610d8e7e2518069059c46a043adf61248166a768576099ab8a0b28c72a718286549844608f813a7dd961667e444708f9a42c6399ed0a1c16611aab8a31cadb2059846aae28c72225816611aab8a31c810ea76849253d953e1668f0655842670598622043416711a810e09f8492b7d800e27796c224884c2059861609986c220fa38a26f9f323a284461b48d3e5c2a05614dacca3058c8a2fa815e11e4267b7d800e1df86d25c285bea7b823e99ea4220a14167130810e11aadf609981661b08446b7d855b0039f765f144477ccadf6003958a2ef84463e1a9ee4864167b7d800e65f958615681668e29f321f0996622d9869099c4c211a81d69958fae3a5adb23568265156c00e1b544c30438862156449304383f212484c2247970a91e86369a685b5130c4920fc810eb7d846a19686a216dac5a130870a0b2b03e1bf8c7a2eca5991c2c23e050ab8a7308c71130c49204383f211a865a1a885b6b168bfaa76adf613095d6ae282ca31ca9c6075b0fa56b46a37748491130c46a19681420438492a7683f2b7d85b6b16ab8a0b28c7234595e6a71b03e05588fa1f08c7a1308bb2784465b19697fa11a8492ae28c7208f8136730465b043865a124c46a043827e0fcadf601185aa) (packedGroup 3 0x111e12e53e42872438685099c0527fd41b30fea10d049c90e19a410f099810e1888125059c8f67fc414334ca76d049c10e09989de04989c236a859e169864a18c857628588aa22ea346c4a41270438266059846aae289220b289ae28781b211181421668c72a76828604995fe3cc994d049e9da31c82862e981250a1cc5e582412704ea9da04987c231c883a12495e60a196fa20595ad124c13aa7681267dd82726498e8e2058f7e1da97e5111c1b2099ab8a3458c72050826616688fa043a9da059846a04e8492)))))
set_option maxRecDepth 524288 in
private def branch1tab1 : List (Nat × Nat) := [(0,32271071368),(1,30115461256),(2,4602589653152389794),(3,33309),(8,195),(11,2996110820121608),(12,34288797342),(16,17548612031647),(19,52465729),(21,44073512),(22,22279225379337),(23,31451845677),(26,63012976),(27,14318930304136),(28,14595416730249),(36,4494080636510097573),(38,34274623118),(40,4566385071173488807),(42,48850565),(43,2301059004598753235588),(50,2356526289790286267554),(52,34132755007),(59,59089033),(60,33334),(62,15420864127569),(64,34288006815),(66,8177094331797577),(67,115389),(69,8811378326189199),(73,16798344123028),(74,12938080705061),(76,12942925962376),(80,16262655517),(81,271315101021862525731346948),(82,45164173),(84,48850583),(87,2310066204542041161387),(89,8601362251293),(91,979322120102171023842948),(93,2207815209071884971067),(107,15284367347879),(108,8315208632392205),(109,8777842688102597),(110,4476189295799849),(113,1201273885687222449806468),(120,12116951121961),(121,2180829710131172284548),(128,11971292707461705),(130,31453435533),(133,4602095831370792619),(144,31862131341),(150,66633757),(152,17075108172456),(153,31720030253),(157,66123841),(158,22894209176078),(159,130811),(160,19597012516381),(161,16796193466501),(163,17548748612767),(166,6204153852401709),(169,2272956331817466404490),(172,8883536735087252),(181,2310156276534587522731),(182,8459670165446737),(188,4265433513361968),(196,65073217),(200,17074692878448),(201,4602343706420417707),(221,4566173758381442189),(222,8601642179041925),(223,3175539950116412425),(224,16524814698541),(225,32274501165),(228,5005819838226952),(237,66649153),(241,98993),(243,2292232096407911455),(248,2996110820120584),(249,55638621),(259,6625953434589709),(263,34021144731),(269,50370589),(273,8602973919773),(276,63005352),(279,3753692034123201584),(291,59063950),(295,12254117436430),(297,17419509813948),(300,4477021453315615),(301,617749227692664989141260428),(310,4546678509606556169),(322,33336389661),(324,4060853804172389518),(325,3429009964520205860),(326,3753690109977852948),(336,13081980261435),(338,13484350220555290),(348,25682068111),(350,8949628593537564),(351,33735661202),(355,38977),(356,8494030172293808),(369,4566418394884949151),(370,17143550546628),(372,12255732195349),(378,50690096),(390,8953906155606696),(400,8600952024131625),(408,4602449053382722269),(409,8988606929140898),(413,923708835994545429002),(414,34140095039),(415,2960719208271909),(416,16793096759358),(419,2254039801739206746124),(438,8177094996856965),(439,28635116691),(441,34291970773),(444,8918446095038125),(448,14685437703528525),(452,7017952859361398823),(453,32405560991),(463,4512095310435940013),(468,4258729891919339597),(472,17556949260459),(476,5851882348365833),(477,16041889860261),(480,16386965454961),(484,66968787),(485,4602449397242234018),(488,15490388953759),(495,17144227412181),(497,8606192004639),(498,4602449118603084962),(501,4331351124728128058),(502,2328621562911172700826),(503,7825802240273551),(515,30117257809),(528,8636626986706594),(534,9776991855112),(535,4566420321582282402),(536,34284598943),(537,59081404),(545,17418832677012),(546,6697835649908895),(551,13834129057925),(552,2291727934576021056168),(553,10281332988987913),(555,4258729888161243213),(559,17209454072986),(562,25543128206),(568,27690285071),(580,2337880717313506375341),(588,8882984550718048),(593,16806877725),(595,30249678509),(596,59095248),(597,34021169375),(618,66699805),(619,55622173),(626,26887658121),(627,11302923857330719),(629,14319978058308),(630,6768189861804059),(642,4584082119786591403),(646,17418433175200),(649,8883605054795988),(652,23130362021),(654,6489096433257451560),(655,17555867406990),(658,1163698193149439382459524),(660,32264733265),(662,600791126498393803899641494),(663,4546394698586030143),(673,25813869084),(683,8879672561783324),(688,32262611484),(691,4406377164338717),(696,6697146836389950),(700,4185544195192152105),(705,7331424901816841),(716,17144230562517),(720,17004499404969),(725,7331843665072708),(726,23933829237),(728,8953350884220480),(731,16791486152725),(735,8989365674040024),(736,3465319673311541787),(749,8742589052835461),(751,13769706606622),(759,14594340333598),(762,7931630645760165),(768,34154340069),(769,16789602854420),(770,8777843493670038),(771,23130362023),(772,1108825954443740334605),(774,32262677037),(780,32792143381),(781,32945579709),(783,595841864647958121848575108),(785,8460704581505189),(788,8315628494592045),(796,55673428),(820,58769473),(821,16793901017173),(822,58818656),(833,34020377295),(835,32932980379),(839,34141699101),(851,17488097962726),(853,41494159),(858,4582425423895346205),(859,33887742697),(866,50690225),(868,48792122),(871,4349860170336148680),(878,13457910674784315),(885,2165570139827752454),(886,4477018229211703),(895,2310209297181208556690),(898,1145665436783329171469),(900,4546392151926276155),(903,2180686582855100617861),(905,15147331836069),(908,8989365661432479),(912,29583825061),(913,16518488317992),(915,1394021749116984053993990),(916,17480565734463),(917,4277589541349825160),(919,17343119423518),(920,4493798471511380612),(921,32258740385),(923,17411980679692),(925,17349570787440),(927,33873262621),(929,4548088092651995200),(930,8811378330675853),(932,17411980679709),(934,8743762542106),(935,28504533021),(936,2328115855856634202688),(937,8174891678910625),(941,17345007384654),(946,17350644529272),(953,32927468169),(954,4439967002313991318),(958,2092913039227252244),(960,8882984534196252),(964,16042431721685),(968,8883330576634021),(969,1040916718284944943173772),(982,8950118651355296),(987,3753900383104436232),(1002,8606205913668),(1004,3417152090290708),(1007,8918858413209773),(1014,22992723590),(1015,16802687517),(1017,586208347414856227787981978),(1032,55617600),(1043,47270105629),(1051,50691134),(1052,50690110),(1054,4565962101055912123),(1060,8315629300946989),(1063,50497628727),(1064,3948149373163021),(1066,17060095007),(1067,8316454741547053),(1068,13039338046),(1072,6626779844386443),(1073,4204722221812357253),(1075,11152187264132),(1077,14521590422153),(1080,31319214733),(1083,64309897),(1086,34154317454),(1087,11011925246495),(1089,17556950864097),(1095,13012050987658),(1096,20493046666767),(1100,8598067424084030),(1101,2960444330364965),(1102,1182864577190380175961231),(1104,13012990513317),(1105,7225763712521),(1107,25818643519),(1109,16455825729186),(1110,14593515611676),(1111,75405),(1112,14182166109833),(1113,16454074589839),(1117,64344787),(1119,17418840012461),(1125,92594753),(1133,4511953608862430379),(1134,16455286497935),(1138,31865277065),(1139,55397013),(1142,4259329194485439140),(1144,8177296181584425),(1146,31859242155),(1147,55407795),(1148,6697973624372265),(1149,7894103744341544),(1151,8987433864347278),(1152,34291942076),(1153,32130291343),(1154,17557086397135),(1156,8950591339661852),(1157,13766482530950),(1160,13288107437599),(1161,7755433899018900),(1162,12116140038280),(1168,31316855445),(1169,310080955790626680631388362378),(1170,8989433312671391),(1176,4548406269229248723),(1177,17419647444658),(1178,17070917216822),(1181,8734327247236636),(1182,4406377162518583),(1184,3908425483557385),(1190,20080191621641),(1191,8950595631219263),(1192,4349893976151122568),(1193,3898612952280898077),(1194,27693751942),(1199,8459668278001713),(1200,50690608),(1203,17143555268256),(1204,16798213057224),(1205,17482425622044),(1206,17556950868681),(1207,17075375798956),(1208,17074698102813),(1210,4511425704489986701),(1211,8315629299898413),(1212,4511848055746156715),(1213,6677213231636),(1215,34013010085),(1244,13079293018271),(1246,30253355680),(1285,28476211228),(1329,3898613093479258653),(1331,8740414977591),(1333,15969274630217),(1335,13080366447657),(1336,4421987925613962920),(1339,13041441309),(1346,16867463105685),(1348,14868952415270),(1350,17480565685788),(1352,25818594844),(1356,8989434394829474),(1358,8988677405264034),(1362,27701322268),(1364,8736112131606),(1385,8248834239844517),(1389,27698740883),(1395,6674118883860),(1442,28391767293469),(1445,4258024828081085060),(1448,17418433164844),(1455,34021152444),(1458,5439181568532),(1461,6803388215882792),(1467,50684576),(1474,66974398),(1475,32677945038),(1480,17556279489682),(1484,6697835378589243),(1488,32659032708),(1492,25854794056247),(1518,1569904773301517074340364),(1530,34155127023),(1570,17475970563614),(1577,14581570222618),(1581,21239726655),(1582,33483227313),(1584,1201439903703882051370525),(1607,4421844089565435048),(1610,50631852624),(1612,4602131911509636776),(1613,16243750131760),(1645,16239844942381),(1656,14312746803721),(1658,32928516749),(1663,2338007347317143078050),(1673,6204153847110180),(1681,55650955),(1684,2273100658525706227859),(1689,4602448914733434018),(1690,4259608949863830696),(1695,6202084856715813),(1698,8315625243957797),(1702,6204153847111725),(1707,34154076905),(1709,11701114395173),(1723,6348962372763806749),(1741,4257600687010240020),(1746,2254760379191422638634),(1748,1626381143155489920020),(1765,8421869745159830),(1847,55650951),(1851,8918855859934362),(1857,12942928582701),(1861,4474827070379432476),(1863,4258025515680614445),(1865,34020895420),(1869,8423386415454379),(1870,33484296391),(1872,7332601490135211),(1875,34022971563),(1878,12942928594989),(1880,8914590545564826),(1887,4258305888989798458),(1889,4403828999012231692),(1896,32791144485),(1919,8597103464998953),(1920,4566241097829672106),(1921,28499323533),(1931,96393),(1948,31316855437),(1951,15145443868306),(1994,610434014082127219186288780),(2004,8330248749630),(2008,2356453950103064507554),(2009,38129646100),(2026,16311795140653),(2034,30115199134),(2056,8989433305847967),(2060,24274246086711),(2067,2039046248605162508),(2069,66974446),(2080,19528694913565),(2090,47274312221),(2100,3982511661936159),(2180,72327)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check1 : fits4 (runProg 6 (evenMask 217) (branch1after0,get4 branch1after0 0) branch1part1).1 branch1tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after1 : Store4 := carry4 6 branch1after0 branch1tab1
set_option maxRecDepth 524288 in
private def branch1part2 : Prog := (q (q (q (q (packedGroup 6 0x153998511ac00e204a0aa3f38f861e199a6251997d10dc27220f8252095892e05d804627a800e0a189c636d898e1cc846a66442730ad8252011b0ae09c42b70ad817709a817624a825209589ea17d8db673b873210d846b27189a2a0187fe04e8fd23de876619b875a21e4437011843509ac04600397ca011800e53b97c105dce0e05d800e011846a1ca88fe26889fe3f58fea3f4804600397c2142813a09a8cce34099065f5472b268800e011846a27f8fd63fa8fd2659850a04e826a3338d0265c89025bc986505dc176011800e5f297c2075a70d1a8e6565f545f7383850909ac91621fb186074866e09a450b0118d1e011800e5f6850a9848239142c046003850a5f7454f26892a5142c046003850a15397da011892e00394c65f0454f0118e9d142c04621382710adc0463474287011806a011800e5f689465f0427300397ca3f797d9094c00e011804a5e6424f24b953234faf961da8d85060e9723fd404b0948182240804a0918046268800e40b8fce3f48fd6934a44a3faa0825b0850a2f68286bcf8ccec3ba999060c246011800e0938252060804a091804607c800ec3b998a09cab7a1f24273003986aa789991060c246011800e060824fc3b926d060c04a01189a2003824e240902e3f48fd69128fea82096c20ad891609c827e14289c62f6818237d8cce33e953a9248d26357450b091800ec3b8e1109cc2b60038046268824e40b8fd29128fd63fa8902b00a9b29458272074a5b221f42b7093902e3f48b12091a656629424f091804600386a227a81f2011804a094891614f824e8158d3eade8b323078c2654e87961d59721093c24e4138fce93482870038246c3b8db9093c00e093986509cc00e61faf5e677424fa78997908ec046142404b012804601a404b01289020918046268800e08e881227d8fd23f5a44a92a8fea97cb0ee945986a66381d299c96f108ec04a35488b64b841e71fe87e265f417700380465ef404b011800e5f5824601181f2268800e05d8d3e08e824e07981d2012826eb17a44a3f489fe82a87e6667424f09186e60ad41e708e8d3e091853e01181f226889ee00385aec3b88b6629ac5e20b998e61a998636684e2c5ba0aa20496c23f38fd285f8f1e91284eabef854e09c8a36b1e85360a183c204881e508ec24601189a2003996e27f8fd2912823a99a824d08ec0461b9800e268996e08e424f011892e091b0ee268800e65b89fe3f4a44a09b853e16ba4aa27b824e17da58e66345f7333888220da366141a051093c9a208ec9fe3f4a44a091824e09b41770918046268800e08e825295a81d205d826d0adc8b66294253091804a093c1d6629423b14f804627b85ae78b800105dce82912a4d23f4a80636e416f5a58485012c9a209ba49e6294047222804a440898a17d8e3e3098046a748d260afa9d607c82b65968176094824e259b01e95b816eb39817a14a8666029823626e9cdeb928f1208eae9259a423b27badde00187c21918cad05be56ebf397b1012c176222b01e95b89a208e8a0231c804a49391fa4978812bf7404b0af81f24408966b0eafcec07ab6624585f60ad8252093897e95b89ea27b816e012852a45880ba23a8d2635288a21caaddea5299522be96691cac7c21ca87d5280c1d6050a712204978908ec1760af81f222285f6440824e08e8966bf3b01e95b89a26569256496994e82a8fd29128fde09b8c720748916b0e8a0208d41770af81f222285f6440824e2628986259a56e79f817638f4a174b085e9222e56e0af852a2228a1628e890240b8fd23f58b123faa65631c8a6a5bca88a6184a6b2718916333887e94781da26e8b5928ec53295b97b1285c88a95b8a1628e890246897b5285e56e22285325ec488b285a56e0af9fc618b85a62229731285c246285a9b2c3b97fd285c532285984528ed862b939961287d84ab939795285e9e25e34a030ad816e45849f37a584fa7d049d30af9371273e95ab3b8df926cc1f226c49bbc308ece022aad126cc2aa031a2e9252c02205b49432318d468fb490f0088fe51e2c78a271a27241e8a61241c30229843d32dca3360f448f7240902e333a03122dc1d64bd48b324091a1201c8062bda94922ac4aa17a489f3128b610b6c34e30440fb03e82d9225c9be2fa483b29a8a391ddc7768d9473f372873d1fccc722f7477f0438fbd1decdae499476f043af891dacb1a7d847632e492451d5c84a694474b372af71171c78a171411723581151cec59e780470f1d78e091c2c10e84c46ff6579862aba966d1bec8e65b48e391b5d4ae52094ce4f5463318a8f46948ae85175c5d618c46d361d800e4f346c34cd800e56846a3c3b99891a5e00666d9a7e64d468766d9a8a801466b6a69ab668945b30fc85b1106dd9a106a025196d592003932518dc10e33646333cd89ce8c9a4d224e8936ad246237b6a14a215a165185c2ee0ba804248c457794f8761156c02237744d3008a535130c10e334449307ca6da227816d11ac80a1ff9965) (packedGroup 6 0x8294183b19865608a8005028c01205d80a218b938a0cb970a060906d0cbc1764e2938e49d93b1028c532aa5801202881764e281820d084b227491f1028c01205d80a2195834209f822e08a821a0afad0638f8e3a00c8bfa3098d263518eceb118616220869d060d38e17793b5028c0120cb80a206092c1028c17602892c10dac18284c43470289fa50cbc0120cb433bb5d98290cbc32e06085e90cbc17602885e90c1e0ba0d6a20d084caf20c19c1e0da9f4d06bc7fa518418312a9825028c4aa4ea40330d18732c048771004c3c600c8db614a859a0048bdac45917e03e801a8f1a5ea17b8532166852a00c80122f6917e03eac2e02840fbb1a816d028c03236d8012c45859a2f6917e27180a297a863e14a991e0f580fa48a89ce88daa2503eea0a3b9a99d028e3c68c8801a05b401314c852a0048032c24a56e02840b31aa86b220a40a377494b5004e56e166852a00490c200c870214cac2e6cfacce02e80b205f89e2c249dd2028863e06b8b6603e818106bc92aaefa3aebf89d262b28ff5060ecceb0b8b6620d8ff6770ac6a5af40a3774b092028850903ecc0271740a320f891617d88ea1868ff5004c53200c818218fb09243e8db614a859a004a406a8897ea300af028e680a2346883e24589c63a2b05eb2aa2722b688ea08482064898ff5028c52a00cb092300a39a5faaf02a88a40636d859a1078dfaab8a2722b6858a1e28739004c03214a818218f859a004878607889ceb26807648a401377480a20cca8be0cb833a28b8a4600483166a780fa20f81ad03ec01231cabbe7378d1a1a6883603e873d1e2c43a078478700c852a060863e1668786273843a37e8ee648a4787060863e078418314c8181162ef1a13b801a07b831623a82323fd418314a8032c2490fa36d859a1e2a5ea162897e25c878624585f6b2f8656749820e08a818224447d7240a88a1f2f056416478b00c852a774b092166af1a17c865608a821a14285f621f9aa25388ff51e1c032774b092142cc721428786a77a4424e9478709ca9469db4767a4b97891d6c91aaf7403325380311d5c3326dbacbe28b8d42498474f8519cbe0679ded1cfdcda731885670643471cc9c4e0d19c611ccdc86c04a0351cae5be9e2470343081711a8ca3613b468b330a23d17cc3320cb8a4600a84ed00ce56e00c426b07a85e6958a57900cc032049803214c84b209a952e54a826a22c952509ac26a17c823e363a29e983978d12cd3064ed93b24eb938a24084b117cd792a4b984109aca1e6114263a2fab09049c25a4e9403395b812617ca78a3518d4a166ae5e91e852a09a84be00c8656b15826109ac59a14a85f29e281262318d8a17d8dc200f826919bd49e1fe9459049c12691e8509185d32e388946d142c6a260a403f00f850917dc91619b85f5142c0260058036142426b1a2826a18546a309c93ad049e56e04943072bc83620d79c31049c12631c88fa14a83061a894d24d59ff25ab46a309c933eb9393610c1c5f2370859a9e28d2623788c614aad060498c72b9786a212f8032199865608a869e1c08b0237a8306bf897e11c0d71e4e946a317ca78a91e8d1631c88fa1a8ad761c0a2262be98251c0c5f29e28d263708e3e2fead0691e8aee64c8a962a4936e358905640da0be821a20a88b98260d18c6e1d397f11a8cd261a7e44231c412795b859a17cae5e91e852a04984be00c8666195a78a2f58263086894297aabb600686a205b4127166852a24581261a7978a5868afa12a9fee194a161049e47a17c8262049993288fa5ea3c4469f14a859a1a788aa60eae4e60946a3b1a85f51a7d62ab9396351a2edfa7ca426b97aaa668f183d6006814e05b8a9a09a466f3b3b0c2b1a887a006a3c697a4617245a5ea1858882077a23eb1e816d185c6161a2808609a4617053816e2a7826917dc9163b39d22220a5ea077974288f41272d9993228b8125142ee5eb1b40fb1ee80fa883836a855412764ca402049426b11c84860f68be105dc17609a850a05d85f6a6e979117dc50a091817614c9a42637a8169f4450b5ed8177142a9b205d850a14ca9b292d978d142c27224585325ec854eb93985111ac7fa2e9a8ea3f4a44a92aa80e3748cce0748702220417714c817510dc02a485427309ca8f231c428714c95fd09cc53231c81165418142549426b045952905dd526045c116011800e09a82520ad924a05d97d908eec561cf890505dc26a24580460038176153ae4e61a417705d8239045c27224580460ad89ee09491fe05881f2012800e1858176268828604596c204d8436673890240b8fd23f5a44a3fa9f66074887e33396f25e24437204a04d045cdc209589ea73b89c620f85a2045b0be23a8b9a3528d461e2427305d804600392e209c8b166734273003804620481764b888f226889f63f48b121a8417705d8046003825209cb0e24a3928a142885e66e94ee6644273094892e07c804627a89ee003827210db0ae34f91fe94c8c0a0588bfa1a787aa11a99d2)) (q (packedGroup 6 0x292c0222924a630089a65217c02221747970088795002c0220024a5700899fd294c02295647630088761199c02219940cb00880c928ec022b154a1f0089501280c022a2949f70089f45274c02299149cf008a71526ec0229d9499b008a3b5262c022a27497f008af51253c022bb24947008aa51250c0222cb49370088c2924cc0223dc492b008a455244c02296f49070088dc523cc02271248b7008a271106c02229844074a5aef2101841922ad43ec2a94410a6c0120a648a349aaee6637488b004969e178487b0049d1e178485b2938a360049d262fc482f561800e4c6480f24c8f02004800e3a148078a2a3c50cec10e0ce4697821a0722159eb1193c64e0048402178429b0a685e10afd29e5ef41fb07e85529b6415700898fe2f98a562de9a65014c696192801205585e20148afe0af468f1a39b4a1d988566d4468f0ff840a1a342bf00485e219182be7e947e76fd841672147e38469dca0fea0e11f5db367b146971f5864a7fd4157004815619186961f5c012c60901600485e2191852aab1866a1f2c012055478b1f2878a1f487e668a47cb1fa88022049a151e2da4a1ff9a191e1c10e9444773822841675a47678329d891cfe0968529146856473b34f86011cccbda17847070b6a0a518bc04216b44037e39f5a1009d49160df5a7ed84fe7ff4543465aef9145c2e600390b50b9c2e6471447730c8c050bbc47680785e10b9c52a46c854200485e20b882e60bb858245482f61928515160c62e150c54200485e20ba82e218e9d59150c5420ba82ee16091bd150c2ea0bb85410a2cf363d1a326948ade20a24703ab1830a020847d1bfc01274185e11bacf9e0804697004869617846d709f920911fd0ae11f85e1120c48259285e11a7c5cead1461b2408547170a5861388f363d18f1e948854627e4617240927917dcdaac5545d7175ae9d17af00e7d645e34da800e5b085324da85ea4da94e60038b965b0454b178854a9d2454724e893615145ef363a2a517ac1165b145a73cd8f463e1a5227d2459b1ba870623a41e71f881e61fe800e512458b63d800e4ff450f0baa7ad142d4c2003930112fc43ea3444b30159621107c11633642f324082f10f1cdee086887d0dadb5a6dc9af10cbe4d29c093ad0c1c112a25a2f626342bf1059d490a0c40a836425300484cd04ae1d604aa05d060cf72a9b417723e8cea07596fd04bc9363a640fb0c19cc902aca522039a021fd9a29028de4e21681920679cf5012c742a8240472f3a272956af4d00ecd32201401f02aaa45004c52a012961a14a801e774804600789aa14c801ea7680460048246043804a0b2ab8a5bb865631c85be3c196b600ea2a9004c04600789ee012801259a825a0128012011801ea7694be08f96d6ae2a82e31c404714a804a4ce401f0128012007804602885a678b8005028c176028404714a964d007c0fa1698252060852a04b85a612f801e01285a609c89c6b3d8bda37ea46e0118cce004832e0af82810cbd6661f5832d094c12e03e804a094852a4d542531698bda37e8cce004852a4d085324d7890234c8d5e4118f0e934a9ae9ac9302c07936504bc52a04b4183480825904bc01201280fa06085a604b964e58f825252ea6ae41cac52594412f004804a03e818204b96d60da85325aa436b169801209485320a0d222536412f03e804a004836a47d850e31c825a04b863a0a0436b58782520afc246a6eb0ee532418314a93424d5935a4cf8532204935e2408d328349302c0793661778da6a57899a4d340fb004804a028817614a9629028c53214a935e4d093624d596e64cf404b14c804a12280a216985e9012c0a2774818202880fa0af85a6004836a0f18bda37eafbe107825a863a6ae012a045107e4fe63843c7004995e650804655d985ec2599150dac36a17a84aa5e2a9e26a3436b657985e65399422048252268af2255d434704582590afc0a2169801203e818277482be1698bda37e8cce0d187d6096434709685a62f68dfa33389a224089fa3f58fea5bc97950cbd94a61889021f296f10afc32e0af8e710cbc3460da8d2a096af5e0cb97890dac36a55595fa5818d320cb436ba6e88aa5e243470d0834634a836a55b832e55c436b0da8afa1d9993d0dac36a34a8d6624082590dad046416a7629489aed0d1d95665289a21bf432f2408afa9adaef9060c0fa02885a60049dd2060822e08682be0d0832e2719d2621e84ea3b3b0050cbc32e31c83464c993ce9e494990d1c32e1b5a9de910432f50193fe4fd93baa4b930d060c0a203e85a60048f5903ec532028812e18e9f8a1698342004ab160a0818209c80fa0da428336a89e6169883e27189163a2ac6246d8f25060c0120289f8a04b863a0d085a60d180fb2f6afea6478bb603e40a30288182194810e7f1403b5c4828299e401f00e801e053aca9060c0a204382ca39c40a30f18012028818218b93a60cb970a096432f18b93a60d092c2096827ea9aad0660b97aa5e1982a33884e22b38356) (packedGroup 6 0x2458d1536ccdb21198da211d8dee00484b214dac8136cc01236c8dee2a6a36e14d84b136cc01204382ce36c4dbb80d9ede141a17136ccda211988ed19bc10ebd880f219b86592dbcb6e7a19e9d36bc03212c421308484b1369d30203c9345368c21a087846e1169d4a7e9819e70e4d9b1198581358cd62be84d9780da17213fa11d363cd8e36584fe8399dce72592828294d978449e1e82f92827364d8f86a84fe88c496b00c875625a8261358db5613f9bcd215c8565fb4d5b087803119fdb5a19f9bb9352c9e2b7545636e49b5a13f9bd1072c56207284e534bc2ce34b45d31749edd34dce52b5f4d2f70e819e7524d2b11d87eb086858111dc47681287ea86b4d1f394860687ea06e13fa19528fca3e81a850280f4a3f14184fa864499f7b99eaa13f9f0d23bdda27d647c71f1a07681085027ab47c71f1a19a13e9f19224c25616b485f81e9f1e13ea19d204e07a88685067c747eb1419eed1f1c4fe1419ee91a7c97abc6859519bc81220295a9175c812175461f04394d203c9675175c7ea04395d203c9999173d1ee6c49afe13e9b1d148c0f262241af0679d0d03cc1ae03c44c3168949506bc4c206b85d60ed44c306b81ea003810e55494990a2c1da43341af06b800e04384c20a294921f1a9ba52585a24fd428b13081ae07a85ce003ada20a285a290c93fd0a2eda213085ce00386123b2899e187a9163d1828a23fa522058943e27f866e5168a3e74544c313085ce07a861e3d1a5223cd8f0e90d893a27f869e145a91623b85ce07a889214884de347800e4ea87fa163469f17381ea1878f363c3a916224852213788ee3d1a52290d893a27fa4e206ba432217800e14594861a78cce27493aa1fe97ed217c00e04385a21b993f693893f106bc5ce00386121308d2e06b85aa1b9a4e24e841af13085d634a8d2e07a85ce003861214585aa90d861e938893a3d1948a948885e27f81ae09c4d2f130ada20c44d2b18483d5347c7962744d0b00484b133ec91238e4c0b6789e4a0619dad2f2d8f200393f523dcbcac2f474b1d28c0922cdb4a859840a76e47e383087e21029d9d1a3c3aa32b45e7525949a95493cd176c00e04599c5153c1165f344477739d1a1409e1d0addede847850285c4287212affa1e68a4909cd3aa01a868e0ad978a0a19606a78957209c801224581361118e6e580444715395bd0a1c06a1a382725e282861119a92245854e68f444708f89a217680110a1c06a1a3978a08f8286268801211185db9d88e82b81444701a868e09ca56a5e29a8e23d887d0a1c06a1a382725e281d20a18446573a80e17685e691299563f4adee40b9a8d111c28601a868e5e282b60049606a788e9255c428701a868e07482b6111960658088b20a1444701a868e5e28446004470395a81d23ec43f30fc9d4d055c3f205545e30fc87010c1c3f20c1450f14385e133ac3f2389423b08e85e105bc16e178403f00f85e1004c01217845770fc857512dc3f212d4a330fc8a31303c3f230341c707185e1339c3f23904cdf0fcaafd243c90e17846f31bc85e1334d1da1784cc338785e1002c00a1784c6f0fca369317c3f25694c5b69a85e1314d91e1784c3f0fc9e0530cc3f274d4c2f0fc9d4130ac3f24ba4c130fc99e9302c3f24bc414b0fc8149301c3f2aa94c030fca78528eca3a1784bf30fcae952fbc3f24634beb0fca0212f9c3f27ef4be30fca3c12f7c3f24b74bdb0fc99092f5c3f2a234bcfc1785e12f2c3f2bf543eb0fc83e92edc3f2a254bb30fca9891dfc77e1784baf0fcac712eac3f24054b9b0fca9bd2e5c3f2b304b6b58c85e12d9c3f24bf4b630fcaaf92d6c3f29cb4b330fcaa1d2cbc3f2ab14b170fca98d2bce99e1784ae70fc8ae52b3c3f24044acb0fca37122dc8b61784ab30fca241119c46617842ff0bf85e10c6c3f20c6445b11685e1112c44a178446f11b85e1118c46217845a316885e110fc43e178444f11385e1115c45617845870fc8585110c442178443b10e85e110cc432178442310885e110bc42e178442b10a85e10f6c3da178442710985e10c3c3f20c3430b0fc8309131c3f213144cb0fc84c9133c3f213343df0fc83dd2a7cbca17844bb12e85e121dc3f22fb47870fc8bf1056c3f2056448712185e111ec47a17843030c085e116ecbd6178447311c85e116dc3f216d45ab0fc85b90f5c3f216a408f0f585e1011c9be242810e95a8d025cb9d26221878637e808e36ca8620118875008c0221784887043908a342ab691c4d47e00399ad1a3c25a4ea444707ab1361799a921119a3d138d3f613893cd188c0127e0829b1f286461678012178829a8d3aac60c3830aba5990aab2888628d801a31c84f61a386221f887d676185020fe9b490a6c59e192829a00485e247a8c510a6c64a0a6454b3b18711092c24a15241832e48419008c022060450f008850d011c022011423b008823905ac02205a472b008872926cc02226c4493008849112dc02212d4377008837529ac02230f41c700881c5))) (q (q (packedGroup 6 0xe98de637c81be06c9dbe102a0da3048bb200580762f6844211683720e98de637c81be06c9b7a6dd8bb626341b306c911e0b787e673442df95181b215582de0679e150b7c2de0f78749161ca7675e43df1059ade6b58a766b042df1059ac66b68a766b841bf2ec80162b383de1168c1206c9dbe1f88282116a5463049dbe83282de2f683a60dc8bb201d8b161f59c82825a15a06f86ce0278a6e3938fe106cc54a10581b1152dd9a0ff9e1513fc64a304845a11bdd4a7fd84167e943936788391116cbda2f7852e2f84443259844237b8bda339853634544431168bb20058442304864a4bb44670ff87721d99d8e29d9be1116c4662598ce6304aa2a161845a04382ce4bb446714d8bd9116c2560f5444315983dd060cac606042c70b18c290fad87604593bd0d8c78e2e3435f15987490b4c56a0fa42c72718c3d078c0125f5ae4e5dc41a724b8536333801216b8d0235e85fe9288e5207882ae0699cfe11294dd0abc31e54441e300485ae17fa4a2394822a08785363b9afbe27c9fad069cda6187800e595b13259c40d75f7977254397365f6405b0ab873201680d6a9e853607840d714582ae16e81a61cc801219982c607880d6016846611b845a14d82d288f8a4608680be087833e02d92290b4c68214897de54397da5dc97364e442c707881a6035805a0ab8732119845a00482d204385ae27aaf1a3a981f20b1822e1f7432b04385e50b4c0120ab873216b81a690642bf4d9a5524cf41e301685f20358466116801212c8ff608a845a119805a17c801207884b1098e06e098a1ed088c92e36141a701685521f140d7016801203581a61548601069c45a0ab801211b84661cc805a03585160b48a3a323822206981ca32f84b214d8b4e0ca82be148939209688fe5f697de46897d50cac10e94a834608688124e68cda0bec7ee4e541a7851a1ea0699ded088c34232f833200c821e08842d300482ae2c88b1a14e422308a88ed035c2ae31d805a16e8a9e14589121998e363319e29016c05a08680d5016c4660169f5902fd3d214e409705f9229016c0d60868d9a0ca80be0ab80d6410809629c82d21cc844211b845a01682223ac8ec23f282faa9d8cb20d7a0da853a16e2dd865e28a435f0ab873229c845a11b90420888ec23f282fa345884e31e835e44da14d0d7e14e1b1a1550bec2ae3128d522c28ab60d7405b0ab805a02f80d6410809629c844211b82fa8818c7a77e81a687f42fb8409dfa03d9a2e8f3a3c9016c32a02f82ae0258a720b48732110865e0be8ec23f2805a2ae901a8618d521b3a83aa9d8cb23fe8b76b109c71016c0be0be8ebe3d7832a0ab80961cc854a354a83a345884e0cc913601683621b184fd152c0be0be8ec23f2832a0ab809629c8c4a2c28a222ad86ce1b183320d884ff31e838a73243630e29cd50d7c5360cc432b03584660258aee11693d202f8d09098e0b60b69ded089c01216b42230be9a2e76a40bf0ab80d630d8096119845a0d8834e82683421cc886a098409703582ae1cc84421168012152809602f83420888c36252886ab2f42230d0822213f9b866e08225088c3426efa15e6f0835eb2f822273340bf152809602f832a13fa2250cac54a025a1a102fcc36152809603582ae1cc84421458012342894a25b80c202f832a28e8cb623a886b35f886a345496f1528d0a0ab87320cf8536a0e494b27a89e625b8972183859699b9ba9158e15276c81a271f40970ab85162b48a3a21180d61198096158838e089c226b2f40970ab87322b48c8e03585164108d7a0e38d16bdf821aa39833621b809691f8026266454b03582ae110846e2528c76152899e0ab873235b8c3600480d616e846e35ea826345886e21a8c0a0ee810e081821a34b85ae27aab7e0959139302cd7a2dbc01214e499f0878d8d152c0d6119845a35682ae31d80d61108466116a0da826a16e365854a4108eb20bea14d252c0d60869fed035c2ae035894a1cc801238c899d1c1c7067469f220b69ebd1c1c4fa7738706868494b035899e119845a004834617485362a147c700482ae1cc85ad035c99e1f18c360ab85ba1cc844211b845a004a83aa9da8263458cb6035889216b85960a7822a02840d79b689ea16b853a07c8916035823623a81f2145ab7e14eabd6037894a1ae418f066818e6f9437f0658c0906ade4a06a837d267c46604380122674a3f3fd84b1267c2ce17a496b17f914e19b48370b38b6d1f1c46611d466f28f899d107c83602a87c50abcdc619b8da2119845a04380120ab822a08b896a3728dba1078ac1372cdee2a6a36ec38afbd25ac3462b08dba37b8a9a8db853625a9339371c66e3688442119845a0048dc616b80420d18ac21744dc737b847536ce07e7c885068894d0f8098d0e7b242af19b8da211982ae23b4d0f141a1110abe68a32f8d0e78a82ad19bc466116810e0048db208a8dc612c80e619b88367fa4dc70d0822aa2f81e136ccda2119845a36c834200c85f211d9b0e37b8c36b2f8d7e) (packedGroup 6 0x13f8b721c345132a5831a4318bed13fdab26b985026b344df6c19bc61409b89136dbb66c085026df440f3208b1e25d43076ae9b2e6c9875e0c1425323388ba09490e21138b321c942531f288ce22e840e1c98a962f58251103c3a210344b7380af31103efc60209fa21188afe6d982e243586be0c58a2e6daa8e6a568462b3b9b9a0208316299897a2568e0613684b6312840e6bd44b7020883e23488bac5884b5136dbc6318840e6be44b780a84ae5b7440f6d89b9a0d59d3d0c1c83e6c99b322159afd0bad2be0458ac1094c4626e84053014864a09487ca1bf805219282ea2e180122a884da1e142eb01486521f28889094c652014c4b62e1801201487862a68aa209485b609ec55e160425312d8b8600480521e18aa21f28d8a103405314a84b609e80523c287ca0ba825219542eb18e888909ec4b62e18306047811a13f852a0058bd2137803609e85120ba857ea4d451309e84b62e183060058c72abd9a46335427b12d8b860c1811a13f80162f484de00d87ca004969e378801218e8baaa7c8cbe09e42eb0ba87ca004885a73b8a1e23688d66b48c7e3248c0e2ba44ff14a82990bec2fa202942d137c31a00444b700487ca12d44db14a862112dd44e7524153360815223a4493360ab29049c10e0494487004852a2f6445f2e1830510ec30a0c3801a1a843e30f89d5910bcc6e005af69106c5ca2d1881a249a4ae01ea46eb9643e39a1a95a74143b70d58dd50e4c0d24e4437b0208379024cb26024437f46082ed060c2ea060432f27185f50c9d09211e430701780110b5cdaa145894eaae8cbe54e424f36aa62e54c89d29fa8d3e3618c7637e8552093427b1918dfd071c0120714277145876909ac4b6ae7423b3518325080c3ba39841abb97890d064d2d609c402f1f4867200b819e064827a7e6418b741847100bc02e06283e105cd18612141670d39c5901fc716015c05601f9392b7d89a901fc07e207810e0048bb630b88c21ad893ec5f8fda1ed8b921949fa232b87862a8969d01fc81e01f80122ed8c2e23086b6c5f8fda1ed8b9232181aa2a5852a317407f207807e321845a25481122579dc101fcd06207adf6043817206a807e044ac2e05b9aae13f407f2078512341817206a810e080816e121807e3348056207adf60ba88c223786b20ed8b9228389620598b362d28239059c05605c810e34181aa0808cd254397ca01586a65ef805605c810e34181aa0808cd21a9881e05b8016121aa0a021826a059939109ad9766638ea259f84da3db423b2bb841a345860e33284de09a827608e90aa61f42774c4959a97587f109ad9da50aa5d666e423b09aa96a4ef851e61c4203207adf66ab845906ac5e6187417305cafc62bf881e063c1aa732839206341730e9ac2ebf040572078952015842e080881e09d811205c80ba9d6805eb0bacce0c1adf60348612043895ebe48c8605b8776b50860e0df405710b82022078276044817202ea75abebac2e355acce0c1adf6034861204389de0baac2a015895a258896626f869208e891e29a8d3a13b9b4508ec9beb0a8d06003881eb7d823a0cb945a0b5943d0cbc00e184832e1b0933220b93222ef86ea9c0432f00390fe510945e0b5c7f622b423b207aa9a15c85b9015c2020448276b33ac2a10b881e05c80ba9d6afae0178d06b0b8306b7d80d204389de0baa7220cb816e3298c221e980560c0823a24188460b5837f003845e2c19396aa29399015c0d200386122258a8615880560df8b02be994590cbc81e9c882020448276b33ac2a05c80ba9d6805e341adf612e832d0dfc00e0df94350cbc48a034832d10bc202044881e09d817202ea75a017af42b33842e10e849213fc4fe77044930038612207adf66abac2a0ef8ff68e285922a1934e4d2b14e4d4430708082765914203003adf608093b5063c18e6ff42030c1adf609d80d212486c61a9800e20793964eb93b29c0908e2c4a38a4e882024e6449320786c61a988de230a38a12443b720784590cbc3b6184865e00386260cb8f351b1c81e144c7b213fc95e2544307207adf6c5f845a2308c222828c325a842772078276c5f8a1a22e88c29d683061ec89822ed877d0c1c9c227782920c196a2beb427709d82c24b3449306d800e4e69396aaf89d509dc00e207adf6043827624882c207c85122848bf6a17895e259a52a16f83121249b968c5a2ca13f87a21b1b0aa60094464848b551b1c00e5fb94361fd8751124c5be0b0800e0ba856e4e8800ea77b0aa4f7a9a63ea81d21249211197c00e3978eca52c93622aba30e510437f22a944506ac37e06a440f7e4840e74b461f0439fa246145e72e18a8a1e145bb87a9cbe0689ded13fc81e2488a1262fa236257ad81116c7ba1ed88c2a35444304593450e4c3926789cc90f7d42204599c106cc4fe06c85a90b7cfe23b48fca2af8a6e1b39146b2c8b0d06fc13e1cf41b31168c122ec801601d8bda11083720e98de637c81be06ca16a304845a2ec801601d8bda1108372)) (q (packedGroup 6 0x244423b9248182b2b8239077c1de0a241c30708552aed8e3913dca928ea40bb02ea9761e686b9092d42a50893e20929311137c68aa0044d304394161349429046e2460468479136c00e043854d134eb1e50644cf09184ce563a2528b4a679133e8f263044b7566a6ae6764467043800e03c932e1968e5e1859309110c10e67081e23b24373520800e66c403b4ef942200e94090c6e28a0b3430b12299b6105854a7859de206ca5460c2844277e831a2a59e0ec2d83721619bf5105c416c2d819e734444302284410c2c30a2fc8443bde84450ffc01212e85390b2c7d20b243536cd9ec10b7e54606c84421199b360ff9d8677db0b66fc84a275d83520b79e0a0e98bed128c37210e446706c84429519d926d29d021409d82c2d843a0e9837211944430fe8416110448719285a911cc15604c444384284727b18bf2951a0fec2d844271b4473951a0fe140a0e2c2d9c6e10e84430d083a60dc839684182de82343f32fa8c19046c11a8c643e737b8685050c10e00392e20f781420fa438304383624cf93464d093522658ef90dfdbca6de84126d6409f7e99ff67fb9f6e0279c390dec2da7db436359d800e4d5435f30183f2155855e0d7434b2e4850e2948ee90cbc7362ff87ce8cfa469083e0f271a86ce83d4167059820d0c1cb7a24442cb26d813a5b2968a0748f765ee422716d82250a9c0761b64217085818d09aca5e677421700393624cfa8ce4d94167059a0b20d29cb1059c366059420f819a00a0d69c45080c00e51c947695493c506dc2ce063c44259d417381fa0120d69c4d055c446102a22e86985027c941338399eca140a111044c516294822102cc92ebfd84e613aafbe10d8d3a914402f4008f5604faaed008c02e00880b2004852e13340b300b98ba008c0b2258a7ea98b89be2568022011813200b8d3e247810e2798a2605590ee14d8bdab3b8c528be81120638a0648a41131ea81120a9415700880b2258a7ea98b810e05c82ee041a236bdbb00502cc022247810e28380b205581720bb810606d8362085ae1608041b7008810e05582ee05c810634faf829fa8dbe0fb4157815891e34f80b2283a302055820e352415f279827e3a2415704c8022011802e5c3837d02cc022011813202c8a8ebcc40b3008813204383066dd879202c8536a8840b309a832e0ef91e212c404704381b5008c2ca057891e00b837a283882a2df8daa0438156145813233c8d3e5bd80225d880b2011ac7e1c9832f08aa3010b2c91e34f96f604c851600b8b7e33c80c9057c2ca247837a055802e043832e11c8b862798b7e36a815e928432f0cb837b00b8962198a7e90cbc132043837a0cb8cf60dfc5363c8437b2478a0e04c8156145802e2df90ee35ea7ee33c88b67f8882a2b687250b2c91e34f96f6145802e25688461e48a0e24d82ca09488290b2c79204c85162108ade4558536256a30209a822a28f41572478d3e5bd802e05583829fb426b00b8d3e2478012a2d826a5bd815509ae47a04c810e1218879080c2ca0df41b7270ac6104cd1061db851600b8d3e247810e06d81320e98b2a2cf8a021348a620b2855a09aa48613980361d882010b2cb922de82ed09ac51644181322cf8a020e981b61db802e247810e156a48615b82032df82ed04cc1b604c910600b810e09fa7ea8e7a2e63118a3605c82ee2b9837a05b41b7441802e0ec81b62588e668c041b78eea62d04cd106145802e2ce8b52280a3ba34f802e4418b3a2c9851625f8a02298826a247876e2df810e27982ee11f808209481b6080937aa98813109ae2fa1d881121d041b700b9106145897e2d48b3a280863e1358b26298891e1db8b7e34f810e06d84f60bb41b7041876100bc2ca003861234f84de24784b606dadf604383e6128826a5108eb65179486b8aa8aa269802e136426b36a877e7e88269128c3e60b2800e34f84de24784b606dadf6043b0e2238817e796ae2a14589b90f9c2ca0038d3e137891e12d81b6b7d810e0f9b0e2238817eaaf9e590f9c4de12d83e60b284a20038d3e24781b6b7d810e4fb93f24f993ea00ba8aa19c84db136a1250b2c4dec22adf60b2a9ee05f810e79844f7b3b9e7244142cb043801291e805215d9fa211f82ca96a44df4b6a5ae258a7ea3078c165d18b46208810e14d821a08a87223b38aa6418b005128c53e18484a2208a5ae258a62ec2185fd128edf634f891e04384b61288d3e24784b606d800eb7d810e13684de552a1b9137c4b6aaf44db322a05512dcd3e26f87be4b485161e544a300383e606daabe4e6939e4e593a200ba125103c0a643343b72e48ca10c1c97a2568aaa12d409f02783b5094c25220f9fe10b8c2e212884aa66b42e359c84ae5a642530b8b0b609482e210390ee473822a0168305103c2e208a9b210b8dba222e88ce1c98a961c791ce09486be0b8883e043851201684326d9840e45d84f6168af1a13684de13f8a7a1d78b7220380f65fb870e3f7867513dc05a004884621285ae13d8dce13684de) (packedGroup 6 0xb3821a054845614db0e20d181572a185d1054dfa2007853614c84c60f98151025c9ea2788095054c53216a40af98180ad04cd71a13e9eba0d99c0d044c10e0d881160e0408b00783d6069401f14c8112007808a1fa4113007808a11d40b30438835007c08a007822614d892e154ae1602c82227a68d4200a833604c868a043843613782ce0d1811206d82be15d41130448db104cc53602c8222350892e7a6802a0cd868a2399d3a0078226154ae16157808a16a805a089810e36c8132906a72608a8726aaa847a1228216044c17219085060d99c1902cc01e0898552b85af1a16a805a14d892e02c8272044a23e28d8a462938d3a2d7821a081974e30e87826cea975044c08a007822615480b235dae16bc6853624b813227a81f2a5c84f6220811102ccb4600780b20548226154ae16326808a04c88120d193920be8329054c53617c808a15f413304382ce23b40b30078226157808a2d1853617c85aa016847a2728dad022c01e089808a154ae16bc685aa10c844a14d8ece8e4853e016892e02cafc6490afc2028874e220801a13b8a4634e81323128b4602789ea07c849202ea38632a413309c811203cc10e0b380f25a084aa7e940b300782260228552b8585aa11285363b3892e04382221a2888202c81120b39fa633582e1044c34618d855a4e440b314d8ece24b808a088868a22088e60078226154ae1616a8432112a39214f805a3128cae1f0809e0d1a7264e48162aa6832a080854e169a63d027c10e0b39d7d022c01e16a844a14da3920168d520229242088821a0878d4248aa38e027408b022801e16a843211285363b3a39224b810e220813211182b602c82e212a84ae06d8cd502cc22614f85aa0168e761c48cee88b90a2882408b00785aa10c844a14d8ece8e4822614f805a312808a490813211182b6067811208a9c967368502706408b00785aa0169d3a14d892e31284323b3a392089853e022813211180b208a81137f790a27fd40b300785aa112853674e8ece0168cae8e4810e44f8826aa680a1022c5aa112805a8e4808a086821ebf88cae0438826aa69229007c536044801e168843a28c8155007c0b2054a4a209c85360448ece5cb829a04391420078156016844a25581ae06381ba1028e5106ee1fa86585027c4418f14d892e074821a08191ce737a52ab388e5206e94de1339345054c536044829a0638152490873a088415314d81120639142007815611282b614d80b20a6810e05441578e48155063e392168855215581572cb8bf211c411302c85360a6811236d85a235881560bd9b5a0638552155847613282c619a418f04485a205582f602c85360a6970a09c8496131a03503cc0f262d86c1055c11202c85360a6810e0d881565c2818e369850a003a8f25a096421c09671063d70a14d829a0438362168851617183460639352300aa39055c55234a41530ba85fd044c5360a683d635880b224b810e016895605481e60cc81f211d815613a8a362938d3a044b0ba5d3a9761e288110ccc21a9478581079c5360a6af56146415724b8a2e290a972044415334a805a2558d6202c85360a6892e04384ea9478a362918a4e34e8112054a05a2d786a61bd86ee00c88120d881e639140b314d829a24b851609380b2055851624ba63616883322f18bd228781121de8be61579fa219a43331689fa2168815624ba63614d829a101855e11d833215fc4b2086afd1055c5368e4857e1688b2e10e8bf20558a3204c457f14d851624b824e0a680b30f5860202c451b1818e52347a51e1a0440f043800e04583ea6728bca7ee99a902cc10e14d829a145892e09385a215f840a01681ae94a821a02c440b546800e04583ea67285de2f241af259889902cc536168892e15f81ae07c805a255a63619b84ea07291ee13980b228d8a4e34e82ba00d801a08a811223a814e02e851a102840e1419dea068a1e5103dd5e068a061102dc461419cb906bc1f2145a392007844a161a6da06b822a01da416103894506bc1ae16485b6067840916ddcba1409c8d164ddea1409dc506bdc1606b9ed1161c21a0878ae115fc51624b824e14d829a168810e0b38e5218180b27f391327eba39211285022b8821e7a5457b0a780a115dd36204596ad15cc11a0fb42db6c69b2a6c582da6af43570d584b1158c10e47f8225156ca8618c454f4d8935217b9365152c0f2003930e4cda5e64cb452f003857a51641bb00380f24c393364c281ba14d8da5133c25a0d18e525738d69128c10e50598ee66a8346133440b85085028454353003810e0dc93ca51e861a4fc42df043852d06fe5460d482dec2d84a206f840a76c9daa6f98a7675b440b102a0ca822a0ce719875e45141bf76d81be720452f505941a7da93bd134c4d250843530b788b21f885020d44513144805d147c3ae13145132d99a45097c29a089412fbc8893a04b411f097a246263811e10144ff5f381164e4424713f82462e044ff27693110a2cde637c8a8e145823a234a296)))) (q (q (q (packedGroup 6 0x13a922a014843203080b602f85a2004821a25a40c301480b602f805a06b801e10c85a2017a01a2e48012145810e07c853a0aa821a3108036139a48606089422cd841d02fc05e2e480b601485a21458df22a3891208e405f02d8daa0078052004853a01783ba1688e3635184ea38f89e610c85fe02f8476a0082960a240bf01480b6168801236a8e3e17facae007853a017838e0ee8e3635188de23989e6145821a02f89c673bac3a07682a226c40bf01480b616884ea007843269183eea8a8581017c0b636a801e01480121688e3e01684260438ca20178322609978a24085fe04593fa151941d02ec0520168426328805e09c40b70898556014801e157843204780b6b5e80ba07c80c102dc226014801200780f2345a83a0478d4e14e80b602f83ba0d0856615786de20f884e0238432016843e10985160868872077922abd99bca6bc867e1d79bb902ec2261558052004801e03c8d16245a83a0478d4e02d80be20f855e10c805a109ad7a1749b0e23a80c29c9834648180ba32a8ac1030c0121488126078826902dc226014801200780f23458916a0e811e353853a20f855e10c843e109838a0cf81f602d80c248a88ea0869b0d02fc052004801e14e843210980be3a98155047c052004822603c85569e28d6e239801e345891620f8cce15a856610c843e109853a05c81563a9811e07f8465055c052089855e10c85e9047c05208983da155a2b200480f2007a83a0478c3a345a78a351843210f883e2398d6e245842605c82b2264895e14e8d2623789e6333810e3a984421f787b21f0a94e336411f014801208980f2155801e9e28d6e10983da145872a2a9853a2d0805a0439239017c156888a21e315a161014c05206383d62f880f1014c05206c805e19180f1017c1b215a85662ed811e2ec8aaa005805e293801e3448d1a37c88be33a411f2ed81b215a856601481e637c801e22f811e041820aa8aaa56056411f06c81e60078df22ed856a159855e0da9ceea8a805e6919b0e054811d079c18e16a41b30f5818f191805307980522f881e606c818e1a141e701481e5063c05206381e703c83d5063c18e007aa2a12f418f063805207985b2157848606c85e9079c83e06c8dee37c837e0d7418f20f81b204182d201485aa8d0886e37b83d615585660df8749014c05206341b7145827e33e418f007818e14a825d063c18e06c8686063859eb2284bd063c64a09e80f219286460048afe11b40f3063843203c8ab214485a903cc18e10c842e06d855e10580f20ad41b7063855e2bf8445063c55e34a4173279821a08780be1f79229055e22a85a8c4e318a16d054db8e6d584fa6c2414b1308bc904cc9ee0088259044c8c6a0640f30e58a31032c53613140af0ed847d025c396131408b043886500ed41a00e941d00cc30a84c401f022801e14da3c6006ac6a032801e35e8532007808abef8552b85a3c607b801abc6ab5e00c853624b810e0b3823635c84365d3809609c9b3a17580ae7fa4097022853617c8c4a16a805a0078536022afbe8f1801ab1a803615780961158111025c10e00c82ce16a801e14d808a8f1801ab1a8d520b6801e022803204382ce35ca3c607baf1a24b8536ad7823610d85aa016afbe157853e166809d00cc01e022853624b851627a81f202580f2befab5e8f1af1a154880695bb0e200a803600681fab3885aa0168d7235e822a2928032bfe82861ea8c9d044c14e11e40330438272135803206d84ae08540f314d801e0228096032c29a37bafbe8f185a215784c60528325025ec6a006a3c5022c01e0258aaa14d830e01684323b9b0c2c628ece8e48d7a14c892e022853e16880ca03c811207c857a08d411304382ce0279ff603edfee3189fa503cc53eb858596095874e03c809d032c96232e8f21022c01e14d80963b9b0c214c8cce24b810e089808a34081f208d813203281b60d88e46044800e98985422149351032c1320078536025b0c224b8ee614c8d7235e808a07c823627a822633c8df22aaac6ac62a392145810e054970a9fba44e03282962e280fa0948831054c10e09c840a12a80a20a7a14504cc01e14d85320258226022b18a145810e54c8346180840a2a1a14503ec10e0a980aa03e409706385ea055809631281520638d520078d7a14c8172168892e14d9b0e1d58706759810e08a82ce04c9c4ec38819e085418f054817216881560258c4a0869f5a0639d49069f0e20d1418f0078d7a14d892e3549b3a7fb87560de4173007853205481560258c4a1458172180953208941730078d7a14c853624b810e3548172453970a10241730ab8261025c096086853214d810e0b384d6069413305c971a04c84fa0d39f21025c53614c84d617a8156054805a11e801e35e853214d821e0258a3e14d892e1d585a24094157054801e35e853214d8456055818e0878211063c5ea055c152115801e14c8536145810e08682ce0638226340815654c81a70ba85d1055c10e0b3840e055418f14c810e) (packedGroup 6 0x10c03a168809604382ce00d801e1028042043840a0d183de4f883ea50aa4d624eabd1010d0b214b403b025810e0b380360d1801e00e93b64eba6124ec403b043832a5064037025810e0b38066009851600e805a01485ae15880429e38102aed802a00d80628a18302244405300e8066025810e0b3805a11280520288066025810e0b3803a01685a209fa6de145829e38e8e3ea9a88d22b580620178302199405f0a7829216881f20078516086806207382fe05aa6d237c89c606e8142548405b09f80260f585aa010a78e0408bea2b281c210e8b6230683a606f403b025810e0b38066017803a0f583f216a403b019805e122809604382ce09f801e9b78052009805a16b889215885fa010a78e040869eaed95b601883fe1e787a60ec81122638992027803a18a8f46948863627ea626633409f025810e00782ce00381160f7af62609ac9e65a405b025810e0b384da168805a019805e122810e00780aa50694924fd86d218a85c23cd8f3e3c38fea899909e9de809e51e40ab025810e0b3801e1688066017848a016827e02aaf3e33395224e4862a42c8f3e3fa80b20bc9f525d48d265e282d638d40b3007945902ac10e02a82de0f740aba8e8351027cccebcf409701980520099d4a7e39c3a027853e061819e78f9fa602584027d6805a7fda6fa3b78ebac1c929aba4a3ea7fb40970199d4a0149c3a0679fa6112806602a8026025b12502ac0260048646c49409f0099f8e0199d4a02780120fe8a15027c2260199d4a0149c3a0f5809e0619e3d027cdce0149c3a0199d4a027844a0679fa5027c05a7fd805270e80267e38066752805e7d6809e7fe805270e8066752810e45981a27fa409f4a09f6e8fa9fee0d98c4e2ee40670148026043809e02c80aa01983d608984560168dce7e39c3a7d69fa6b739ff62298a7e3ac8ec23b58e5a448a29278f8c623158c667fb9ffa46e9fe9019c53e02c80aa01480267e884560169f8e7d6adce7fda0de01940b37e8846102ac0b27e88456027810e0b3801e457821a02e8d1616884f202a8346134852e02d840ab5e40b70d1801e04385be0a780b602f40ab7e8805a02c801e02e8d1637c8456027a6de379821a45785a213c8152046814e08bac7ea8aa21204382ce07c851601880aa0a5898ea9787463a9a9722a3a7f22628a5902ac0520438e3a06d8b422a3923ac0280aa21740bb45780b2027810e0b3802624580ba057a3c637c862d02ec09e04382ce0868916457a21202c9fa2115802602e80fe0a4829eb7e896237c85ae8f1859502ec346007810e02e85be02d945a50880bf42c949102ec91601681f2009851623c88ca2598cc102dc34604385be02d941a514949aaf2a5e605240b70d18902333a3c6a7785d21278d5e066992902cc21a02c80ba08b84764579fa2027810e0b381f200784e607284ee168855228d8a4e0ae81b6aaa834622086960ce88a20dcae4e52140b302e80b27e8845636e8026343847601685062a09f267248b723ac8ed644880b678940bb02c9fa21158dba0098d0e11d805a014a08688b9dfe2dc88a63ac8ed64489e8202dc0fe053801a0f2853e13940b30149c4e7068506736409f19280120098266a56864602740670149c3a01688a67fd4053014adca0198012191864a027c0267e39f5a0fd9fa5019c01e14e805208a809eb72821e00983420eb83ba7e39fa67fb9ea27d685ea01983f69b8afbe0168eb214f8f4e7fd409f08a821e014adca23b4053014822a752405f009866a01740530098122027805a014847a0eb80f1027c052048802619a864e0488052009851e19a40630078539017c05a11e405308a805ec1dafc60488076014805a0e88ece0c58a660279fa67fd9fee7f78b7231880621d78145027c05e03d80760e883162998eceb1a8122c1d8052016afc604e822a7fd80b203e809d02cc05ec1d812201d805201683a20c58a6608a9ff62dc813a03d8dcea448bc1027c00e0168012009810e16b853e0f4809e88b85da04581a633899c1017c02608a9f8d014cbae009830a85a828276f4027047802601480b6168843e1098012043805e10280b20ee86021d340b3009805202d805e07c85a210c843e10980ba8069b963a98adeb1080a1017c05e02c8026007805202d85a2004825a02f84b616240bf01780b2009825a268805202d85a2004824610ca9f640b84a23f4a44a09b81d221fafbe34d40b3009801e01480b616880120f08249017c026007805202d85a21524027007805202d85a210c8426004805e02f802602c81f203040b3014801e004853a009812628d80be01480b6168805e2e48daa279843201684260048ea60ef84ea08780b237c85ce15c40270498a2e01480b6168805e31080260cf412701480b6168805e31080269b580b636a805200485a201786fa2e481b602f801e10c842617f80c36e58ea614e40bf0178b9201480b61688012030811e02f85fe06d411f01480f30078b6d02fca3601480b6168805e806843e10983ba)) (q (packedGroup 6 0xb40130048c1200d40071cc800601c80521cc400702085162f18a561cca95a02e8c960558006024408301787327e8805e1cc80820558c9632483ae0244083017873201cc01210b81b1019c7320178cf233f801a0f6808e2bf842a1438a56a8280ae2b78ca1010d39e003807100bc06602a802e0228c96324808100bc0aa06d8066037808202a8c8a02880ce01080a6021814203e810e02d802e20e40df02a839e05540cf02a836e05540677e880aa05580660e5803902cc1920038199019c066022c1b602a406701980aa3258089019c0aa01980b23258c9239540b321d83862e68b960dd406709086ae1a986e2a92806502adfa202c8112046849a04d813e05240a703e80420d680f5024c08212e806602a8089019c042019819600c40871afa36607040831c881c501fc6a6013407734580f101bcaee2bda76a0134063246804d015c0461db8a9a96883069af404b1638145007c062013806e0078092207805624686a6c088049018c6be01b801e024881e01880762728057048b086015407703784ba05b406f01f881e8e2801e0248122207806e9ff80861a9875901bed42013801e024811e010806212e81d1018c01e0248061007c06e20780ce26f9fe2020804e01d801e12e812606b401f055839e007406f01b809201f818501dc0ce257881e02987b21ad8075029c0a601dc076020809220780ea0ea839a32b408303389be7f8881e1a9891ab50afc61c6406f03389be7f8895e01ba73e62fad4101bc81e01b80927e889ca113868d01bc0822079fa2053844e03f806d071c01e0134007001851d06fc00614e41ab0018e7d068c0060e4419b001889d05cc0065484167001a029055c00613141530019869052c006503414700197c104ac0065f3410b001950d03bc00618340e30018605036c0065f740cf2078951024c0da02480e231d881e03340e302483ba207809231d845a62f895e1eb86b6c488c9203a8076c21805605240db2078a0e08c881e0248c76033f122013a38ab638109024c81e024ac2a013a38ab63801d02bcff60ef81ad024c81e03b408b010810e068806501cc0065f1401b1cc8516079853624b805e33f8cf2032812a01c801a35c80be0228ece024af0e24c892a02b81e23228b9d022d4f206b8732017817205581be04881aa022872eb2f950a054408b059850e1aa92a22ba40731cc851614d805e0328ee6048807253c81ca03680e24aa822a071809d01cc7320178ee601c401b01385361cc805e33f80ca05c8d7202f81e607b8ece0c5801a8f1808a0518199022c0060038a8606b8c4a19e860202281e208380ce72d9bee3929cad07bc73202f805e35c85360488146409873204880be0178d7214d80ca06b81e605981475a880061cc8bce256805e33f8cf2143892e032851605c815606a814618381f223a834a1ac8d9d06ae23e06a4167001867a1808165079c00614d81ae03281e691c94f29998d065a8804e182a9ee05f8e52033822a70141ab001afbe15ba5c213baf1a06a823623a86b2bfe831901cc7320178d0210d80721cc805e08aa3c617a41e7067809d078c006131842104ac95e2608129035c00603541db0c480065f541d303381ad073c0063649799013c04e00197bd06dc00630641af00184b1067c00613f4127033804102cc0b2067810d042c14201086ca01940cb5c2a0561b580ca24b8d3e145810a36189d22d28c7609d856e04781b606b410b14d800635e80fa03280b2145892e09389e61d5835603d40cb00880cac38809f001809d032c006145892e34f89ce361879609f848a008afbe04280ca13f800e138aa3a456410b0018f29030c0065dc40970018cd9022e13e71e86ce84d406b0019391005c00601a401302e8015001c05a194800600487ca025401702c80c2049400714a80120228cde00480162cc8005007c01e04240af00780ad072c01e106406f007806d070c01e53541bf0078af106ec01e23d41b700785e105bc01e05b403f007803d06ac01e06a41b30079d0506bc01e31641a70078c51066c01e758418f0079d25062c01eb184187007847d060c01e0a34173007ab5905ac01e27d415f007b0bd056c01ec0141570078b69052c01e0624147007a5e9050c01e870412b0078e01049c01e81741230078481047c01e0bb411b0079be9044c01e71d410f0079de103ec01e87440f7007a0ad03cc01e87740cb007a18d00cc01e7984017007801200c8bae005845e0f840c310480a100cc01e00c8011000c01e00040bf00784a502ec01e7ea4007007800502dc01e87640b3007a13102ac0862d640a3007a1d5027c01e7f24097007969d019c01e87340637e88039017c01e37e405b0079fc5014c53203240430079ca900ec01e04a40370078031009c6be917401f025864a0258066009810e0b3801e00d834600e85aa0148042134405318d809600d803ab078f46948a80604382ce0d19399010cb660f1840500ec09604382ce00d8346007803a16880425069492ba093f5) (packedGroup 5 0x7800b02181da003800a2408022151803642c803d008c032022806e02f807603080ba02c807e026817a00aabb5002c09600c800a01ab085002c022076806200c802e02b82c202a848eaa08f6601381420028d32b95801900cc09e02b8031018c07201140532718081005c17e019806203b80167559e65005cc4a01440070018015020c1ce020801501cc072005407b073807a0054003312800100dc53e00d40c304081cd02fc15e07340bb06e81cd02dcc4ab2040b39e281cd026cc26005408f14f80e1022c09a073407f02381cd00cc06605f803101dc5fa073406f06081cd01ac06e005400b002aea9019c00a238406300281a100dc00a05c40270029389007c00a4ed401b00293a1004c00a4c1400f01a800b0038146007801200d801a27b8886063825a14580120118936002401b012801a007c03600489be00380420b2a662042401b0068012007801600b803626f890a00381462e980a204cac82b92a3da009ab69006c012007801600b803626f890a14589de27b800e006807e0518ba609680a2b1eae4a1f68986022403701980360058012003813207692e29958fa241dac160514037003814600489ee019825a008802e1db8cce0118ba24b8813a075806600589ae004800e051880200d8062c5f801a01d804207687360088fa6036888e0cb407707588fac3c8175019c01227b800e04c825a09f8066059807502bc01e00540ab21881cd029cc4a11440130038146003812a1ff8011024c5360764013003812a26889fe003812a067810a3f3a326024902200481ce9f480c1024cfd2912823e99e408b24d87ad021c0ca00540371fdb159002c03600240130458011020c0361bc407b00d96a101cc0361cc404f1af869100fc15200393c100ec0360028189004c9a200382e6030810a07a823e2458072076890240b8d32a4ba71ab938fce3f48fd6036816200ba3263c3a44a3fa8dc200d89c605aa6a65bc8d6600585be333a6762bd803e748a52e149804e00e81de0c7801101cc00e04280c201c80d6036800604b80161fe804901cc00e24586e6032802e005846a051405f2be805d01bc822013406700d877d017c06e06b405302c827100ec07a00e90422a98d221a680e695a81bd00ec05e472821e21f40377e8804a04f810d00bc1aa4ec401b205804d004c6ae031400700b800602f8ca20208012006851614d81a60418066310402f004801a0208d02113915eab0a3c6056401300180820049fa200e8b32))) (q (packedGroup 3 0x11805600e8ba216f8bfa002ac36009400714d81da00180ee00c8029006c04a006801602880923738d52338802203c402b87b83b28514017000801e00a8709000c05a08a8001001c0160014033017800500ac0a600140030008005009ee0a001402302d8005007c4ae001401b2e98005004c802001400b31a80070038006025805a0b0804a001809602b80421f4800a00780d2004806605f9e6a79e808e01a807a0f3802d001c02600681da001802e002804a376801d006c01a416a522a018049006c02a008804a1ffaf9e33396ce338801a014802d00ac902002a88a0074023) (packedGroup 1 0xe005800a000801a00b801e99980d2001400b1458002006802e270804a004801e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check2 : (runProg 6 (evenMask 217) (branch1after1,get4 branch1after1 0) branch1part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h26 h30 h64 h72 h76 h78 h87 h90 h91 h92 h102 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zc 5 (by decide)
  have Xab:=zc 2 (by decide)
  have Xac:=zc 0 (by decide)
  have Xad:=zu 30 0 [31,28,14] (by decide)
  have Xae:=zu 30 0 [31,28,62] (by decide)
  have Xaf:=zu 30 0 [31,26,14] (by decide)
  have Xag:=zu 21 0 [20,17,5] (by decide)
  have Xah:=zu 25 0 [24,9,57] (by decide)
  have Xaj:=zu 57 1 [59,61,41] (by decide)
  have Xak:=zl 30 1 [31,28,26,22,62] (by decide)
  have Xal:=zl 61 1 [60,63,53,45,29] (by decide)
  have Xam:=zu 35 1 [33,43,51] (by decide)
  have Xan:=zu 51 0 [59,35,19] (by decide)
  have Xao:=zu 21 1 [20,29,53] (by decide)
  have Xap:=zl 54 1 [55,50,62,38,22] (by decide)
  have Xaq:=zu 28 0 [30,24,20] (by decide)
  have Xat:=zl 62 1 [63,58,54,46,30] (by decide)
  have Xau:=zs 19 (by decide)
  have Xav:=zb 31 3 (by decide)
  have Xaw:=zl 21 1 [20,17,29,5,53] (by decide)
  have Xax:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xay:=zu 55 1 [54,51,39] (by decide)
  have Xaz:=zl 28 1 [29,30,24,20,12] (by decide)
  have XaB:=zu 59 1 [51,43,27] (by decide)
  have XaC:=zl 14 0 [15,12,10,30,46] (by decide)
  have XaD:=zb 13 0 (by decide)
  have XaE:=zu 19 1 [18,23,3] (by decide)
  have XaF:=zu 23 1 [19,31,55] (by decide)
  have XaI:=zu 30 0 [31,28,26] (by decide)
  have XaL:=zu 15 1 [14,11,47] (by decide)
  have XaN:=zb 17 5 (by decide)
  have XaO:=zs 39 (by decide)
  have XaP:=zu 21 0 [23,17,53] (by decide)
  have XaQ:=zl 54 0 [55,52,50,38,22] (by decide)
  have XaR:=zl 25 0 [27,29,17,9,57] (by decide)
  have XaT:=zl 57 1 [56,59,61,49,25] (by decide)
  have XaU:=zs 31 (by decide)
  have XaV:=zl 17 1 [16,19,21,1,49] (by decide)
  have XaW:=zu 28 1 [29,30,24] (by decide)
  have XaX:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XaY:=zs 59 (by decide)
  have Xba:=zu 31 1 [27,23,15] (by decide)
  have Xbb:=zu 19 0 [18,23,3] (by decide)
  have Xbd:=zu 55 1 [53,51,23] (by decide)
  have Xbe:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xbh:=zb 13 4 (by decide)
  have Xbi:=zu 19 1 [18,3,51] (by decide)
  have Xbk:=zu 30 0 [31,26,62] (by decide)
  have Xbm:=zu 35 0 [39,51,3] (by decide)
  have Xbo:=zb 18 5 (by decide)
  have Xbp:=zu 53 1 [55,49,61] (by decide)
  have Xbq:=zb 47 1 (by decide)
  have Xbr:=zu 21 1 [20,23,17] (by decide)
  have Xbs:=zu 39 1 [35,47,55] (by decide)
  have Xbt:=zu 54 1 [55,50,38] (by decide)
  have Xbu:=zl 26 0 [27,24,30,10,58] (by decide)
  have Xbv:=zu 43 1 [42,47,11] (by decide)
  have Xbw:=zl 57 1 [59,61,49,41,25] (by decide)
  have Xbx:=zb 28 1 (by decide)
  have Xby:=zu 21 1 [17,29,5] (by decide)
  have Xbz:=zl 41 0 [40,43,45,57,9] (by decide)
  have XbA:=zu 55 0 [53,51,23] (by decide)
  have XbC:=zl 59 0 [58,57,51,43,27] (by decide)
  have XbD:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XbE:=zu 19 0 [17,23,51] (by decide)
  have XbF:=zl 37 0 [36,39,33,45,53] (by decide)
  have XbG:=zl 51 1 [50,49,59,35,19] (by decide)
  have XbH:=zl 55 1 [54,53,51,63,23] (by decide)
  have XbI:=zu 29 1 [28,21,61] (by decide)
  have XbK:=zu 19 1 [17,27,3] (by decide)
  have XbL:=zu 38 1 [36,34,6] (by decide)
  have XbM:=zb 41 2 (by decide)
  have XbN:=zu 24 0 [25,26,28] (by decide)
  have XbO:=zu 57 0 [59,61,25] (by decide)
  have XbP:=zu 30 0 [28,14,62] (by decide)
  have XbS:=zl 20 1 [21,22,16,28,52] (by decide)
  have XbT:=zu 39 0 [38,47,55] (by decide)
  have XbU:=zl 53 1 [52,55,49,61,37] (by decide)
  have XbV:=zc 10 (by decide)
  have XbW:=zu 21 1 [20,17,29] (by decide)
  have XbX:=zu 27 1 [31,11,59] (by decide)
  have XbY:=zu 31 1 [30,29,23] (by decide)
  have Xca:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xcb:=zu 51 1 [49,55,59] (by decide)
  have Xcc:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xce:=zu 59 1 [58,57,27] (by decide)
  have Xcf:=zl 13 0 [12,15,5,29,45] (by decide)
  have Xch:=zu 19 1 [18,17,27] (by decide)
  have Xcj:=zl 23 0 [22,21,19,31,55] (by decide)
  have Xcl:=zl 29 1 [28,31,21,13,61] (by decide)
  have Xcn:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xco:=zb 17 0 (by decide)
  have Xcp:=zu 19 1 [23,27,51] (by decide)
  have Xcq:=zl 38 1 [39,36,34,46,6] (by decide)
  have Xcr:=zl 24 1 [25,28,16,8,56] (by decide)
  have Xct:=zu 57 1 [56,59,61] (by decide)
  have Xcu:=zu 30 1 [31,28,62] (by decide)
  have Xcv:=zu 61 1 [57,45,29] (by decide)
  have Xcw:=zu 35 1 [34,39,3] (by decide)
  have Xcx:=zb 23 1 (by decide)
  have Xcy:=zs 21 (by decide)
  have Xcz:=zu 39 0 [37,35,55] (by decide)
  have XcA:=zl 53 1 [52,49,61,37,21] (by decide)
  have XcB:=zb 48 2 (by decide)
  have XcC:=zu 21 0 [20,17,53] (by decide)
  have XcD:=zu 39 0 [35,47,55] (by decide)
  have XcE:=zu 25 0 [17,9,57] (by decide)
  have XcG:=zu 57 1 [59,49,41] (by decide)
  have XcH:=zl 30 1 [31,28,26,14,62] (by decide)
  have XcI:=zu 17 1 [21,1,49] (by decide)
  have XcJ:=zb 25 4 (by decide)
  have XcK:=zu 21 1 [20,5,53] (by decide)
  have XcM:=zl 28 0 [29,30,24,12,60] (by decide)
  have XcP:=zu 31 1 [29,27,23] (by decide)
  have XcR:=zl 62 1 [60,58,54,46,30] (by decide)
  have XcS:=zu 19 0 [18,17,23] (by decide)
  have XcT:=zu 51 1 [55,59,35] (by decide)
  have XcU:=zb 31 4 (by decide)
  have XcV:=zl 21 1 [23,17,29,5,53] (by decide)
  have XcW:=zl 41 1 [40,45,33,57,9] (by decide)
  have XcX:=zu 55 1 [54,51,23] (by decide)
  have XcY:=zl 28 1 [29,30,24,20,60] (by decide)
  have Xda:=zl 59 1 [58,57,63,51,43] (by decide)
  have Xdc:=zb 13 1 (by decide)
  have Xdd:=zu 19 1 [18,23,51] (by decide)
  have Xdf:=zl 23 1 [22,21,19,31,7] (by decide)
  have Xdj:=zu 15 1 [14,31,47] (by decide)
  have Xdl:=zb 18 0 (by decide)
  have Xdm:=zl 20 0 [21,22,16,28,4] (by decide)
  have Xdn:=zu 39 0 [38,37,35] (by decide)
  have Xdo:=zu 53 1 [52,55,61] (by decide)
  have Xdp:=zu 21 0 [23,5,53] (by decide)
  have Xdq:=zu 39 1 [38,35,47] (by decide)
  have Xdr:=zu 54 1 [55,52,62] (by decide)
  have Xds:=zu 26 0 [24,30,18] (by decide)
  have Xdt:=zu 43 1 [42,41,11] (by decide)
  have Xdu:=zl 57 1 [56,59,61,41,25] (by decide)
  have Xdv:=zl 47 1 [46,45,43,63,15] (by decide)
  have Xdw:=zl 62 0 [63,60,58,46,30] (by decide)
  have Xdx:=zl 17 1 [16,19,25,1,49] (by decide)
  have Xdy:=zu 35 1 [39,51,3] (by decide)
  have Xdz:=zb 26 2 (by decide)
  have XdA:=zu 41 0 [33,57,9] (by decide)
  have XdB:=zu 55 0 [54,53,23] (by decide)
  have XdC:=zu 28 1 [29,30,20] (by decide)
  have XdF:=zl 31 1 [30,29,23,15,63] (by decide)
  have XdG:=zu 19 0 [18,23,51] (by decide)
  have XdH:=zu 37 0 [39,53,5] (by decide)
  have XdI:=zu 23 0 [21,19,55] (by decide)
  have XdK:=zl 28 1 [30,24,20,12,60] (by decide)
  have XdL:=zl 33 1 [32,35,37,49,1] (by decide)
  have XdN:=zb 13 5 (by decide)
  have XdO:=zu 19 1 [17,23,27] (by decide)
  have XdQ:=zl 23 1 [22,19,31,7,55] (by decide)
  have XdR:=zu 30 0 [31,14,62] (by decide)
  have XdT:=zl 61 0 [60,63,57,45,29] (by decide)
  have XdV:=zb 20 0 (by decide)
  have XdW:=zu 20 1 [21,28,4] (by decide)
  have XdX:=zu 39 0 [38,35,47] (by decide)
  have XdY:=zu 53 1 [55,49,21] (by decide)
  have XdZ:=zb 47 2 (by decide)
  have Xea:=zl 39 1 [38,37,35,47,7] (by decide)
  have Xeb:=zu 54 1 [55,62,38] (by decide)
  have Xed:=zs 58 (by decide)
  have Xef:=zl 18 0 [19,16,22,2,50] (by decide)
  have Xeg:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xeh:=zb 28 4 (by decide)
  have Xei:=zu 55 0 [53,39,23] (by decide)
  have Xej:=zu 28 1 [29,20,12] (by decide)
  have Xel:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xem:=zs 49 (by decide)
  have Xen:=zu 19 0 [17,3,51] (by decide)
  have Xeo:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xep:=zu 23 0 [19,31,55] (by decide)
  have Xeq:=zu 29 1 [31,21,61] (by decide)
  have Xeu:=zu 19 1 [17,27,51] (by decide)
  have Xev:=zu 53 0 [55,61,37] (by decide)
  have Xew:=zl 24 1 [25,26,28,16,8] (by decide)
  have Xey:=zu 30 0 [26,14,62] (by decide)
  have XeA:=zu 61 1 [60,57,29] (by decide)
  have XeB:=zu 35 1 [34,33,51] (by decide)
  have XeD:=zb 20 5 (by decide)
  have XeE:=zl 20 1 [21,22,16,4,52] (by decide)
  have XeF:=zb 47 5 (by decide)
  have XeG:=zu 21 1 [20,17,5] (by decide)
  have XeH:=zl 39 1 [37,35,47,55,7] (by decide)
  have XeI:=zl 54 1 [55,52,50,62,22] (by decide)
  have XeJ:=zu 27 1 [19,11,59] (by decide)
  have XeK:=zl 11 1 [10,9,15,3,43] (by decide)
  have XeM:=zl 62 1 [63,60,58,54,46] (by decide)
  have XeN:=zl 18 1 [19,16,22,2,50] (by decide)
  have XeO:=zb 31 0 (by decide)
  have XeP:=zl 21 1 [20,23,17,29,53] (by decide)
  have XeQ:=zl 41 1 [40,43,45,33,57] (by decide)
  have XeR:=zu 55 1 [54,53,51] (by decide)
  have XeS:=zu 59 1 [58,51,27] (by decide)
  have XeT:=zl 13 0 [15,9,5,29,45] (by decide)
  have XeU:=zu 19 1 [18,17,3] (by decide)
  have XeV:=zs 38 (by decide)
  have XeX:=zu 23 1 [21,19,31] (by decide)
  have XeY:=zl 29 1 [28,25,21,13,61] (by decide)
  have Xfa:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xfc:=zs 50 (by decide)
  have Xfd:=zb 17 1 (by decide)
  have Xfe:=zu 19 1 [23,3,51] (by decide)
  have Xff:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xfg:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xfh:=zu 57 1 [56,59,41] (by decide)
  have Xfi:=zu 30 1 [31,14,62] (by decide)
  have Xfj:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xfk:=zl 61 1 [60,63,57,53,45] (by decide)
  have Xfl:=zu 17 0 [19,21,25] (by decide)
  have Xfm:=zu 51 0 [55,59,35] (by decide)
  have Xfn:=zb 23 2 (by decide)
  have Xfo:=zu 21 0 [20,23,17] (by decide)
  have Xfp:=zu 21 0 [20,5,53] (by decide)
  have Xfr:=zu 57 1 [61,49,41] (by decide)
  have Xfs:=zu 47 1 [43,39,15] (by decide)
  have Xft:=zl 61 1 [63,57,53,45,29] (by decide)
  have Xfu:=zl 17 1 [16,19,21,25,1] (by decide)
  have Xfv:=zu 35 1 [33,51,3] (by decide)
  have Xfw:=zl 51 0 [50,49,55,59,19] (by decide)
  have Xfx:=zb 25 5 (by decide)
  have Xfy:=zu 21 1 [23,17,29] (by decide)
  have XfA:=zs 55 (by decide)
  have XfD:=zu 31 1 [29,27,15] (by decide)
  have XfE:=zu 19 0 [18,17,3] (by decide)
  have XfF:=zb 31 5 (by decide)
  have XfG:=zs 23 (by decide)
  have XfH:=zu 55 1 [54,39,23] (by decide)
  have XfI:=zl 28 1 [29,30,24,12,60] (by decide)
  have XfK:=zs 60 (by decide)
  have XfL:=zu 33 1 [41,49,1] (by decide)
  have XfN:=zb 13 2 (by decide)
  have XfO:=zl 23 1 [22,21,19,31,55] (by decide)
  have XfQ:=zl 56 1 [57,58,60,40,24] (by decide)
  have XfS:=zu 15 1 [11,31,47] (by decide)
  have XfT:=zu 35 0 [33,39,3] (by decide)
  have XfV:=zl 20 0 [21,22,16,28,52] (by decide)
  have XfW:=zu 39 0 [38,37,47] (by decide)
  have XfX:=zu 53 1 [52,55,21] (by decide)
  have XfY:=zc 4 (by decide)
  have XfZ:=zu 21 0 [17,5,53] (by decide)
  have Xgb:=zl 57 1 [56,59,49,41,25] (by decide)
  have Xgc:=zl 31 0 [30,29,27,23,63] (by decide)
  have Xgd:=zl 47 1 [46,45,39,63,15] (by decide)
  have Xge:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xgf:=zu 51 1 [50,55,59] (by decide)
  have Xgg:=zb 26 4 (by decide)
  have Xgh:=zu 55 0 [54,51,23] (by decide)
  have Xgj:=zl 59 0 [58,57,63,51,27] (by decide)
  have Xgl:=zu 19 0 [18,3,51] (by decide)
  have Xgm:=zl 51 1 [50,49,55,59,19] (by decide)
  have Xgn:=zu 29 1 [28,31,21] (by decide)
  have Xgp:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xgr:=zb 14 0 (by decide)
  have Xgs:=zu 19 1 [17,23,3] (by decide)
  have Xgu:=zu 30 0 [28,26,14] (by decide)
  have Xgw:=zl 61 0 [60,63,53,45,29] (by decide)
  have Xgy:=zb 20 1 (by decide)
  have Xgz:=zu 20 1 [21,28,52] (by decide)
  have XgA:=zu 39 0 [38,35,55] (by decide)
  have XgB:=zu 53 1 [55,61,21] (by decide)
  have XgC:=zu 21 1 [20,23,5] (by decide)
  have XgD:=zu 27 1 [31,19,11] (by decide)
  have XgE:=zu 43 1 [42,35,11] (by decide)
  have XgG:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XgH:=zl 35 1 [34,39,43,51,3] (by decide)
  have XgI:=zu 21 1 [17,5,53] (by decide)
  have XgJ:=zu 28 1 [29,20,60] (by decide)
  have XgK:=zl 59 0 [57,63,51,43,27] (by decide)
  have XgM:=zu 19 0 [23,3,51] (by decide)
  have XgN:=zl 51 1 [49,55,59,35,19] (by decide)
  have XgO:=zl 55 1 [54,53,63,39,23] (by decide)
  have XgP:=zl 29 1 [28,31,25,21,13] (by decide)
  have XgR:=zl 14 1 [15,12,10,6,46] (by decide)
  have XgT:=zb 14 4 (by decide)
  have XgU:=zu 19 1 [17,3,51] (by decide)
  have XgV:=zu 38 1 [34,54,6] (by decide)
  have XgW:=zb 41 4 (by decide)
  have XgX:=zl 24 1 [25,26,28,16,56] (by decide)
  have XgY:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XgZ:=zu 57 0 [59,41,25] (by decide)
  have Xhb:=zu 61 1 [57,53,45] (by decide)
  have Xhc:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xhd:=zl 53 1 [52,55,49,37,21] (by decide)
  have Xhe:=zu 21 1 [20,17,53] (by decide)
  have Xhg:=zl 54 1 [55,52,50,38,22] (by decide)
  have Xhi:=zs 12 (by decide)
  have Xhj:=zu 31 1 [30,27,23] (by decide)
  have Xhk:=zl 62 1 [63,60,58,46,30] (by decide)
  have Xhl:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xhm:=zb 31 1 (by decide)
  have Xhn:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xho:=zu 55 1 [54,53,39] (by decide)
  have Xhq:=zu 59 1 [57,51,27] (by decide)
  have Xhs:=zu 19 1 [18,17,51] (by decide)
  have Xhu:=zb 37 1 (by decide)
  have Xhv:=zu 23 1 [21,19,55] (by decide)
  have Xhx:=zl 29 1 [31,25,21,13,61] (by decide)
  have Xhz:=zl 14 1 [12,10,6,30,46] (by decide)
  have XhA:=zl 34 1 [35,32,38,50,2] (by decide)
  have XhC:=zb 17 2 (by decide)
  have XhD:=zu 19 1 [27,3,51] (by decide)
  have XhE:=zl 38 1 [39,34,46,54,6] (by decide)
  have XhF:=zl 53 0 [52,55,49,61,21] (by decide)
  have XhG:=zb 44 0 (by decide)
  have XhH:=zu 25 0 [24,17,9] (by decide)
  have XhJ:=zu 57 1 [56,61,41] (by decide)
  have XhK:=zu 30 1 [28,14,62] (by decide)
  have XhL:=zl 47 0 [46,45,43,63,15] (by decide)
  have XhM:=zl 61 1 [60,63,57,53,29] (by decide)
  have XhN:=zl 17 0 [16,19,21,1,49] (by decide)
  have XhO:=zu 35 1 [33,39,51] (by decide)
  have XhP:=zu 51 0 [55,59,19] (by decide)
  have XhQ:=zu 21 0 [20,23,5] (by decide)
  have XhR:=zu 39 0 [37,47,55] (by decide)
  have XhS:=zs 54 (by decide)
  have XhT:=zu 21 0 [23,17,5] (by decide)
  have XhU:=zl 25 0 [24,27,29,9,57] (by decide)
  have XhW:=zl 47 1 [46,45,43,39,63] (by decide)
  have XhX:=zs 62 (by decide)
  have XhY:=zl 17 1 [16,19,21,25,49] (by decide)
  have XhZ:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xia:=zb 26 0 (by decide)
  have Xib:=zu 21 1 [23,17,5] (by decide)
  have Xic:=zs 41 (by decide)
  have Xid:=zu 55 0 [54,53,51] (by decide)
  have Xif:=zl 58 1 [59,56,62,50,26] (by decide)
  have Xii:=zu 19 0 [18,17,51] (by decide)
  have Xij:=zu 37 0 [39,33,53] (by decide)
  have Xik:=zc 11 (by decide)
  have Xil:=zu 55 1 [53,51,39] (by decide)
  have Xim:=zl 28 1 [29,30,20,12,60] (by decide)
  have Xin:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xiq:=zu 19 1 [18,27,51] (by decide)
  have Xir:=zl 23 1 [22,21,19,7,55] (by decide)
  have Xit:=zs 57 (by decide)
  have Xiv:=zs 61 (by decide)
  have Xiw:=zl 15 1 [14,13,7,31,47] (by decide)
  have Xix:=zu 35 0 [33,51,3] (by decide)
  have Xiz:=zb 18 2 (by decide)
  have XiA:=zl 20 0 [21,22,16,4,52] (by decide)
  have XiB:=zu 39 0 [38,37,55] (by decide)
  have XiC:=zu 53 1 [52,61,21] (by decide)
  have XiD:=zb 47 0 (by decide)
  have XiE:=zu 39 1 [38,47,55] (by decide)
  have XiF:=zu 54 1 [55,50,62] (by decide)
  have XiH:=zl 57 1 [56,61,49,41,25] (by decide)
  have XiI:=zl 31 0 [30,29,27,15,63] (by decide)
  have XiJ:=zl 47 1 [46,43,39,63,15] (by decide)
  have XiK:=zl 62 0 [63,58,54,46,30] (by decide)
  have XiL:=zb 28 0 (by decide)
  have XiM:=zu 55 0 [53,51,39] (by decide)
  have XiN:=zu 28 1 [29,24,20] (by decide)
  have XiP:=zl 59 0 [58,57,63,43,27] (by decide)
  have XiR:=zb 3 4 (by decide)
  have XiS:=zu 19 0 [17,23,3] (by decide)
  have XiT:=zu 37 0 [33,53,5] (by decide)
  have XiU:=zl 51 1 [50,49,55,35,19] (by decide)
  have XiV:=zu 29 1 [28,31,61] (by decide)
  have XiX:=zb 14 1 (by decide)
  have XiY:=zu 38 1 [39,54,6] (by decide)
  have XiZ:=zb 41 1 (by decide)
  have Xja:=zs 24 (by decide)
  have Xjc:=zu 30 0 [28,26,62] (by decide)
  have Xje:=zl 61 0 [63,57,53,45,29] (by decide)
  have Xjg:=zb 20 2 (by decide)
  have Xjh:=zl 20 1 [21,22,16,28,4] (by decide)
  have Xji:=zu 53 1 [49,61,21] (by decide)
  have Xjj:=zb 47 4 (by decide)
  have Xjk:=zl 39 1 [38,37,47,55,7] (by decide)
  have Xjl:=zu 27 1 [31,19,59] (by decide)
  have Xjm:=zu 43 1 [42,59,11] (by decide)
  have Xjn:=zu 31 1 [30,29,27] (by decide)
  have Xjp:=zl 18 1 [19,16,22,26,2] (by decide)
  have Xjq:=zu 41 1 [45,57,9] (by decide)
  have Xjr:=zl 55 0 [54,51,63,39,23] (by decide)
  have Xjs:=zu 28 1 [30,24,20] (by decide)
  have Xju:=zl 13 0 [12,15,9,29,45] (by decide)
  have Xjv:=zs 33 (by decide)
  have Xjx:=zu 19 1 [18,17,23] (by decide)
  have Xjz:=zl 55 1 [53,51,63,39,23] (by decide)
  have XjA:=zl 29 1 [28,31,25,13,61] (by decide)
  have XjC:=zl 14 1 [15,12,10,30,46] (by decide)
  have XjF:=zu 19 1 [23,27,3] (by decide)
  have XjG:=zl 38 1 [39,36,34,46,54] (by decide)
  have XjH:=zu 53 0 [55,37,21] (by decide)
  have XjI:=zb 41 5 (by decide)
  have XjJ:=zl 24 1 [25,26,16,8,56] (by decide)
  have XjK:=zs 43 (by decide)
  have XjL:=zu 57 0 [61,41,25] (by decide)
  have XjM:=zu 30 1 [31,28,14] (by decide)
  have XjN:=zs 47 (by decide)
  have XjO:=zu 61 1 [57,53,29] (by decide)
  have XjP:=zs 51 (by decide)
  have XjQ:=zb 23 0 (by decide)
  have XjR:=zl 20 1 [22,16,28,4,52] (by decide)
  have XjS:=zu 39 0 [37,35,47] (by decide)
  have XjT:=zu 21 1 [20,29,5] (by decide)
  have XjV:=zl 54 1 [55,52,62,38,22] (by decide)
  have XjX:=zu 31 1 [30,27,15] (by decide)
  have XjY:=zl 62 1 [63,60,54,46,30] (by decide)
  have XjZ:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xka:=zl 21 1 [20,23,29,5,53] (by decide)
  have Xkb:=zl 41 1 [40,43,45,57,9] (by decide)
  have Xkc:=zu 55 1 [54,53,23] (by decide)
  have Xkf:=zu 23 1 [21,31,55] (by decide)
  have Xki:=zs 30 (by decide)
  have Xkl:=zu 15 1 [14,11,31] (by decide)
  have Xkm:=zs 35 (by decide)
  have Xko:=zb 17 4 (by decide)
  have Xkp:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xkq:=zu 25 0 [24,17,57] (by decide)
  have Xks:=zu 57 1 [59,61,49] (by decide)
  have Xkt:=zl 30 1 [31,28,26,22,14] (by decide)
  have Xku:=zl 47 0 [46,45,39,63,15] (by decide)
  have Xkv:=zl 61 1 [60,63,57,45,29] (by decide)
  have Xkw:=zu 35 1 [33,39,3] (by decide)
  have Xkx:=zu 51 0 [55,35,19] (by decide)
  have Xky:=zu 21 0 [20,23,53] (by decide)
  have Xkz:=zu 54 0 [55,62,38] (by decide)
  have XkA:=zb 51 0 (by decide)
  have XkC:=zu 39 0 [37,55,7] (by decide)
  have XkD:=zu 54 0 [52,62,38] (by decide)
  have XkF:=zl 47 0 [46,43,39,63,15] (by decide)
  have XkG:=zu 17 1 [19,21,49] (by decide)
  have XkH:=zb 25 2 (by decide)
  have XkJ:=zu 5 0 [13,21,37] (by decide)
  have XkM:=zu 31 1 [30,23,15] (by decide)
  have XkO:=zu 51 1 [49,35,19] (by decide)
  have XkQ:=zl 6 1 [7,2,14,22,38] (by decide)
  have XkR:=zu 33 1 [35,41,49] (by decide)
  have XkT:=zl 38 0 [39,36,46,54,6] (by decide)
  have XkV:=zb 37 4 (by decide)
  have XkY:=zu 35 0 [34,33,51] (by decide)
  have XkZ:=zs 20 (by decide)
  have Xla:=zl 53 0 [52,49,61,37,21] (by decide)
  have Xlb:=zb 44 4 (by decide)
  have Xld:=zu 39 0 [47,55,7] (by decide)
  have Xlf:=zu 11 1 [10,3,27] (by decide)
  have Xlg:=zl 47 1 [46,45,43,39,15] (by decide)
  have Xlh:=zl 62 0 [63,60,58,54,46] (by decide)
  have Xli:=zu 35 1 [39,43,3] (by decide)
  have Xlj:=zl 51 0 [50,55,59,35,19] (by decide)
  have Xlk:=zb 26 1 (by decide)
  have Xll:=zu 21 1 [23,17,53] (by decide)
  have Xlm:=zu 41 0 [43,45,9] (by decide)
  have Xln:=zu 55 0 [54,53,39] (by decide)
  have Xlo:=zl 5 1 [4,7,1,21,37] (by decide)
  have Xlq:=zu 37 0 [39,33,5] (by decide)
  have Xlr:=zu 51 1 [59,35,19] (by decide)
  have Xls:=zb 33 0 (by decide)
  have Xlu:=zu 23 0 [21,19,7] (by decide)
  have Xlv:=zs 45 (by decide)
  have Xlw:=zu 14 1 [15,12,6] (by decide)
  have Xlx:=zl 33 1 [32,35,37,41,1] (by decide)
  have Xly:=zu 38 1 [39,36,6] (by decide)
  have Xlz:=zb 38 3 (by decide)
  have XlA:=zl 23 1 [22,21,31,7,55] (by decide)
  have XlC:=zu 57 0 [56,59,61] (by decide)
  have XlD:=zs 9 (by decide)
  have XlE:=zl 61 0 [60,63,57,53,29] (by decide)
  have XlG:=zl 20 0 [21,16,28,4,52] (by decide)
  have XlH:=zu 39 0 [38,37,7] (by decide)
  have XlI:=zl 31 0 [30,29,23,15,63] (by decide)
  have XlK:=zl 62 0 [60,58,54,46,30] (by decide)
  have XlL:=zl 18 0 [19,16,22,26,50] (by decide)
  have XlM:=zl 35 1 [34,33,39,51,3] (by decide)
  have XlN:=zu 51 1 [50,55,19] (by decide)
  have XlO:=zu 28 1 [29,24,12] (by decide)
  have XlP:=zl 12 1 [13,14,8,4,28] (by decide)
  have XlR:=zb 5 2 (by decide)
  have XlS:=zb 33 5 (by decide)
  have XlU:=zu 23 0 [19,31,7] (by decide)
  have XlY:=zu 14 1 [12,6,30] (by decide)
  have Xma:=zb 14 2 (by decide)
  have Xmb:=zs 53 (by decide)
  have Xmd:=zl 9 1 [8,13,1,25,41] (by decide)
  have Xme:=zu 61 1 [60,57,53] (by decide)
  have Xmg:=zu 35 1 [34,33,39] (by decide)
  have Xmh:=zb 20 4 (by decide)
  have Xmi:=zl 39 1 [38,35,47,55,7] (by decide)
  have Xmj:=zl 54 1 [55,52,50,62,38] (by decide)
  have Xmm:=zu 11 1 [3,27,43] (by decide)
  have Xmn:=zu 62 1 [58,54,30] (by decide)
  have Xmo:=zs 36 (by decide)
  have Xmq:=zu 41 1 [33,57,9] (by decide)
  have Xmr:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xms:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xmt:=zu 28 1 [30,24,12] (by decide)
  have Xmu:=zu 33 0 [35,37,41] (by decide)
  have Xmv:=zb 7 2 (by decide)
  have Xmw:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xmx:=zb 35 5 (by decide)
  have Xmz:=zs 56 (by decide)
  have XmC:=zl 49 1 [51,53,57,33,17] (by decide)
  have XmD:=zu 53 0 [61,37,21] (by decide)
  have XmE:=zb 42 0 (by decide)
  have XmG:=zu 10 1 [11,14,42] (by decide)
  have XmH:=zl 47 0 [46,45,43,39,63] (by decide)
  have XmI:=zs 17 (by decide)
  have XmJ:=zu 51 0 [50,55,19] (by decide)
  have XmL:=zu 54 0 [50,62,38] (by decide)
  have XmN:=zu 11 1 [10,9,27] (by decide)
  have XmO:=zu 47 1 [45,39,15] (by decide)
  have XmP:=zl 61 1 [60,57,53,45,29] (by decide)
  have XmQ:=zu 35 1 [33,43,3] (by decide)
  have XmR:=zl 51 0 [50,49,55,59,35] (by decide)
  have XmS:=zl 54 1 [52,50,62,38,22] (by decide)
  have XmU:=zl 36 1 [37,38,32,52,4] (by decide)
  have XmW:=zl 14 0 [15,12,6,30,46] (by decide)
  have XmX:=zu 33 1 [35,41,1] (by decide)
  have XmY:=zl 38 0 [39,34,46,54,6] (by decide)
  have XmZ:=zb 38 0 (by decide)
  have Xnc:=zu 35 0 [33,39,51] (by decide)
  have Xnd:=zb 44 5 (by decide)
  have Xng:=zl 31 0 [30,29,27,23,15] (by decide)
  have Xnh:=zl 51 0 [49,55,59,35,19] (by decide)
  have Xnj:=zu 21 1 [23,29,5] (by decide)
  have Xnk:=zl 5 1 [4,7,13,21,37] (by decide)
  have Xnl:=zl 59 0 [58,57,63,51,43] (by decide)
  have Xnn:=zb 0 5 (by decide)
  have Xno:=zl 51 1 [50,49,55,59,35] (by decide)
  have Xnp:=zb 33 1 (by decide)
  have Xnq:=zu 55 1 [53,39,23] (by decide)
  have Xnt:=zu 14 1 [15,12,30] (by decide)
  have Xnu:=zu 38 1 [39,34,54] (by decide)
  have Xnv:=zb 38 5 (by decide)
  have Xnx:=zu 57 0 [56,59,25] (by decide)
  have Xny:=zu 9 0 [13,25,41] (by decide)
  have XnA:=zl 35 0 [34,33,39,43,51] (by decide)
  have XnC:=zu 21 1 [20,23,29] (by decide)
  have XnD:=zl 26 0 [27,24,18,10,58] (by decide)
  have XnE:=zl 31 0 [30,27,23,15,63] (by decide)
  have XnF:=zu 62 1 [60,58,54] (by decide)
  have XnG:=zu 51 1 [50,59,35] (by decide)
  have XnH:=zu 21 1 [17,29,53] (by decide)
  have XnI:=zl 41 0 [40,45,33,57,9] (by decide)
  have XnJ:=zl 13 0 [12,15,9,5,29] (by decide)
  have XnL:=zb 5 4 (by decide)
  have XnM:=zl 37 0 [36,39,33,45,5] (by decide)
  have XnN:=zb 35 0 (by decide)
  have XnQ:=zl 55 1 [54,53,51,39,23] (by decide)
  have XnS:=zu 14 1 [10,6,30] (by decide)
  have XnT:=zb 14 3 (by decide)
  have XnU:=zu 38 1 [36,54,6] (by decide)
  have XnV:=zb 41 3 (by decide)
  have XnW:=zu 3 1 [11,19,35] (by decide)
  have XnX:=zu 57 0 [59,49,25] (by decide)
  have XnZ:=zu 39 0 [38,47,7] (by decide)
  have Xoa:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xoe:=zu 31 1 [30,29,15] (by decide)
  have Xog:=zu 51 1 [49,55,19] (by decide)
  have Xoi:=zu 28 1 [30,20,12] (by decide)
  have Xok:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xom:=zb 7 3 (by decide)
  have Xon:=zb 37 0 (by decide)
  have Xop:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xos:=zl 53 0 [52,55,49,61,37] (by decide)
  have Xot:=zb 42 2 (by decide)
  have Xow:=zu 10 1 [11,2,42] (by decide)
  have Xox:=zu 35 1 [34,51,3] (by decide)
  have Xoy:=zu 39 0 [37,35,7] (by decide)
  have Xoz:=zl 53 1 [55,49,61,37,21] (by decide)
  have XoA:=zb 48 4 (by decide)
  have XoC:=zu 39 0 [35,47,7] (by decide)
  have XoD:=zl 54 0 [55,52,50,62,38] (by decide)
  have XoF:=zl 25 0 [24,27,29,17,57] (by decide)
  have XoG:=zl 30 1 [31,28,22,14,62] (by decide)
  have XoH:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have XoI:=zl 5 1 [4,7,1,13,21] (by decide)
  have XoJ:=zl 28 0 [29,30,20,12,60] (by decide)
  have XoM:=zu 37 0 [36,33,53] (by decide)
  have XoN:=zu 51 1 [55,59,19] (by decide)
  have XoQ:=zl 14 0 [15,10,6,30,46] (by decide)
  have XoR:=zu 19 1 [18,27,3] (by decide)
  have XoS:=zl 38 0 [36,34,46,54,6] (by decide)
  have XoU:=zb 38 1 (by decide)
  have XoV:=zl 45 1 [47,41,37,61,13] (by decide)
  have XoW:=zb 18 1 (by decide)
  have XoY:=zu 39 1 [38,35,55] (by decide)
  have XoZ:=zu 54 1 [55,52,38] (by decide)
  have Xpb:=zl 26 0 [27,24,30,18,10] (by decide)
  have Xpc:=zu 11 1 [9,15,27] (by decide)
  have Xpd:=zl 62 0 [63,60,54,46,30] (by decide)
  have Xpe:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xpg:=zu 21 1 [23,29,53] (by decide)
  have Xph:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xpi:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xpj:=zu 28 1 [29,30,12] (by decide)
  have Xpk:=zs 32 (by decide)
  have Xpm:=zu 37 0 [33,45,5] (by decide)
  have Xpn:=zb 33 2 (by decide)
  have Xpo:=zs 2 (by decide)
  have Xpp:=zu 23 0 [21,31,7] (by decide)
  have Xpr:=zu 55 1 [51,39,23] (by decide)
  have Xpt:=zu 14 1 [15,10,6] (by decide)
  have Xpu:=zu 38 1 [39,34,6] (by decide)
  have Xpv:=zb 41 0 (by decide)
  have Xpw:=zu 3 1 [2,11,35] (by decide)
  have Xpx:=zl 23 1 [21,19,31,7,55] (by decide)
  have Xpz:=zu 57 0 [56,41,25] (by decide)
  have XpA:=zu 9 1 [8,11,41] (by decide)
  have XpC:=zl 35 0 [34,33,39,43,3] (by decide)
  have XpD:=zb 47 3 (by decide)
  have XpF:=zl 39 1 [38,37,35,55,7] (by decide)
  have XpG:=zu 54 1 [52,62,38] (by decide)
  have XpH:=zu 11 1 [15,3,27] (by decide)
  have XpI:=zl 31 0 [29,27,23,15,63] (by decide)
  have XpJ:=zu 62 1 [60,58,30] (by decide)
  have XpK:=zu 18 1 [19,2,50] (by decide)
  have XpL:=zu 51 1 [50,59,19] (by decide)
  have XpM:=zb 28 5 (by decide)
  have XpO:=zu 41 1 [43,57,9] (by decide)
  have XpP:=zl 55 0 [54,53,63,39,23] (by decide)
  have XpQ:=zu 6 1 [4,14,38] (by decide)
  have XpS:=zl 13 0 [12,15,9,5,45] (by decide)
  have XpU:=zb 7 0 (by decide)
  have XpV:=zl 37 0 [36,39,33,53,5] (by decide)
  have XpW:=zb 35 1 (by decide)
  have XpY:=zu 23 0 [19,7,55] (by decide)
  have Xqc:=zu 53 0 [55,61,21] (by decide)
  have Xqd:=zl 3 1 [2,1,7,19,35] (by decide)
  have Xqe:=zl 30 0 [28,26,22,14,62] (by decide)
  have Xqg:=zu 35 1 [34,33,3] (by decide)
  have Xqh:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xqi:=zb 21 3 (by decide)
  have Xqj:=zu 39 0 [38,55,7] (by decide)
  have Xqk:=zb 48 0 (by decide)
  have Xql:=zl 27 1 [26,25,31,19,59] (by decide)
  have Xqp:=zu 51 1 [49,59,35] (by decide)
  have Xqr:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xqs:=zl 6 1 [7,4,2,22,38] (by decide)
  have Xqt:=zu 28 1 [30,20,60] (by decide)
  have Xqu:=zs 14 (by decide)
  have Xqv:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xqw:=zb 7 4 (by decide)
  have Xqx:=zl 38 0 [39,36,34,46,54] (by decide)
  have XqD:=zb 25 0 (by decide)
  have XqE:=zb 48 5 (by decide)
  have XqF:=zu 39 0 [35,55,7] (by decide)
  have XqG:=zl 54 0 [55,52,50,62,22] (by decide)
  have XqH:=zl 57 1 [56,59,61,49,41] (by decide)
  have XqI:=zu 11 1 [10,15,27] (by decide)
  have XqJ:=zl 30 1 [31,26,22,14,62] (by decide)
  have XqK:=zu 35 1 [39,43,51] (by decide)
  have XqM:=zl 5 1 [4,7,1,13,37] (by decide)
  have XqN:=zl 28 0 [29,24,20,12,60] (by decide)
  have XqO:=zu 31 1 [29,23,15] (by decide)
  have XqP:=zb 0 1 (by decide)
  have XqQ:=zu 51 1 [55,35,19] (by decide)
  have XqS:=zu 23 0 [21,19,31] (by decide)
  have XqU:=zl 14 0 [12,10,6,30,46] (by decide)
  have XqV:=zl 33 1 [32,35,37,41,49] (by decide)
  have XqW:=zb 13 3 (by decide)
  have XqX:=zu 38 1 [39,36,54] (by decide)
  have XqZ:=zb 38 2 (by decide)
  have Xra:=zl 21 0 [23,17,29,5,53] (by decide)
  have Xrc:=zl 26 0 [27,24,30,18,58] (by decide)
  have Xrd:=zs 18 (by decide)
  have Xre:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xrf:=zu 51 1 [50,55,35] (by decide)
  have Xrh:=zu 21 1 [23,5,53] (by decide)
  have Xri:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xrj:=zl 5 1 [7,1,13,21,37] (by decide)
  have Xrm:=zb 33 4 (by decide)
  have Xro:=zu 23 0 [21,7,55] (by decide)
  have Xrq:=zl 55 1 [54,53,51,63,39] (by decide)
  have Xrt:=zu 14 1 [15,6,30] (by decide)
  have Xru:=zs 34 (by decide)
  have Xrv:=zu 19 1 [17,23,51] (by decide)
  have Xrw:=zl 52 1 [53,54,60,36,20] (by decide)
  have Xrx:=zu 57 0 [59,61,41] (by decide)
  have Xry:=zu 9 1 [11,1,41] (by decide)
  have XrA:=zl 35 0 [34,39,43,51,3] (by decide)
  have XrB:=zu 39 0 [38,35,7] (by decide)
  have XrC:=zu 21 1 [20,23,53] (by decide)
  have XrD:=zu 54 1 [50,62,38] (by decide)
  have XrF:=zu 11 1 [15,27,43] (by decide)
  have XrG:=zu 62 1 [60,54,30] (by decide)
  have XrH:=zl 35 1 [33,39,43,51,3] (by decide)
  have XrI:=zu 51 1 [50,35,19] (by decide)
  have XrJ:=zb 30 2 (by decide)
  have XrL:=zu 21 1 [29,5,53] (by decide)
  have XrM:=zu 6 1 [2,14,38] (by decide)
  have XrN:=zu 59 1 [58,57,51] (by decide)
  have XrO:=zb 7 1 (by decide)
  have XrP:=zl 37 0 [36,39,45,53,5] (by decide)
  have XrQ:=zb 35 2 (by decide)
  have XrR:=zu 23 0 [31,7,55] (by decide)
  have XrU:=zb 14 5 (by decide)
  have XrV:=zu 10 1 [11,8,42] (by decide)
  have XrX:=zu 35 1 [34,39,51] (by decide)
  have XrY:=zl 53 1 [52,55,61,37,21] (by decide)
  have XrZ:=zb 48 1 (by decide)
  have Xsa:=zs 28 (by decide)
  have Xsf:=zu 51 1 [49,59,19] (by decide)
  have Xsg:=zb 31 2 (by decide)
  have Xsi:=zl 6 1 [7,4,14,22,38] (by decide)
  have Xsj:=zu 28 1 [24,20,60] (by decide)
  have Xsk:=zu 59 1 [57,43,27] (by decide)
  have Xsl:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xsm:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xsn:=zb 7 5 (by decide)
  have Xso:=zu 19 1 [18,23,27] (by decide)
  have Xsp:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xsr:=zb 37 3 (by decide)
  have Xst:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xsu:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xsv:=zb 44 1 (by decide)
  have Xsx:=zu 17 1 [19,21,1] (by decide)
  have Xsy:=zb 25 1 (by decide)
  have Xsz:=zu 39 0 [37,47,7] (by decide)
  have XsA:=zp true [28,35,47] [] 0 0 (by decide)
  have XsB:=zp false [5,9,20] [] 0 0 (by decide)
  have XsC:=zu 11 1 [10,9,15] (by decide)
  have XsD:=zp false [33,53,63] [] 0 0 (by decide)
  have XsE:=zp true [14,55,61] [] 0 0 (by decide)
  have XsF:=zp true [35,47,55] [] 0 0 (by decide)
  have XsG:=zp false [9,29,57] [] 0 0 (by decide)
  have XsI:=zp true [22,59,61] [] 0 0 (by decide)
  have XsJ:=zp false [3,17,23] [] 0 0 (by decide)
  have XsK:=zp true [28,47,59] [] 0 0 (by decide)
  have XsL:=zp false [5,15,53] [] 0 0 (by decide)
  have XsM:=zp false [17,23] [46] 0 1 (by decide)
  have XsN:=zp false [15,17,30] [] 0 0 (by decide)
  have XsO:=zb 61 5 (by decide)
  have XsP:=zp false [17,53,63] [] 0 0 (by decide)
  have XsQ:=zp false [3,23,53] [] 0 0 (by decide)
  have XsR:=zp true [19,31,62] [] 0 0 (by decide)
  have XsS:=zp true [47,59,62] [] 0 0 (by decide)
  have XsT:=zp true [14,19,31] [] 0 0 (by decide)
  have XsU:=zp false [29,33,63] [] 0 0 (by decide)
  have XsV:=zp false [5,24,29] [] 0 0 (by decide)
  have XsW:=zp true [21,22,31] [] 0 0 (by decide)
  have XsX:=zp false [5,18] [40] 1 0 (by decide)
  have XsY:=zp false [9,20,23] [] 0 0 (by decide)
  have XsZ:=zp false [15,29,57] [] 0 0 (by decide)
  have Xta:=zp true [22,41,47] [] 0 0 (by decide)
  have Xtb:=zp false [20,57,63] [] 0 0 (by decide)
  have Xtc:=zp true [14,22,35] [] 0 0 (by decide)
  have Xtd:=zp true [19,21,22] [] 0 0 (by decide)
  have Xte:=zp false [5,53,57] [] 0 0 (by decide)
  have Xtf:=zp false [9,30,63] [] 0 0 (by decide)
  have Xth:=zc 8 (by decide)
  have Xti:=zp false [3,18,23] [] 0 0 (by decide)
  have Xtj:=zp true [28,55,61] [] 0 0 (by decide)
  have Xtk:=zp false [15,17,53] [] 0 0 (by decide)
  have Xtl:=zb 62 2 (by decide)
  have Xtm:=zp false [18,23,51] [] 0 0 (by decide)
  have Xtn:=zu 7 0 [6,3,23] (by decide)
  have Xto:=zp false [9,15,29] [] 0 0 (by decide)
  have Xtp:=zp false [24,63] [46] 0 1 (by decide)
  have Xtq:=zl 3 0 [2,1,11,19,35] (by decide)
  have Xtr:=zp true [14,19,47] [] 0 0 (by decide)
  have Xts:=zp false [3,53,63] [] 0 0 (by decide)
  have Xtt:=zp false [29,51,63] [] 0 0 (by decide)
  have Xtu:=zp true [22,31,55] [] 0 0 (by decide)
  have Xtv:=zp false [15,30,63] [] 0 0 (by decide)
  have Xtx:=zp true [22,41,62] [] 0 0 (by decide)
  have Xty:=zs 5 (by decide)
  have Xtz:=zp true [14,22,55] [] 0 0 (by decide)
  have XtA:=zp true [28,38,55] [] 0 0 (by decide)
  have XtB:=zu 11 1 [9,3,43] (by decide)
  have XtC:=zp true [19,22,31] [] 0 0 (by decide)
  have XtE:=zs 6 (by decide)
  have XtF:=zp true [28,61,62] [] 0 0 (by decide)
  have XtG:=zp true [19,28,47] [] 0 0 (by decide)
  have XtH:=zp false [6,29,63] [] 0 0 (by decide)
  have XtI:=zu 7 0 [5,3,39] (by decide)
  have XtJ:=zp false [24,51,63] [] 0 0 (by decide)
  have XtK:=zp true [14,31,62] [] 0 0 (by decide)
  have XtL:=zp false [5,23,29] [] 0 0 (by decide)
  have XtM:=zp false [3,18] [46] 0 1 (by decide)
  have XtN:=zp false [9,15,63] [] 0 0 (by decide)
  have XtO:=zp false [29,63] [40] 1 0 (by decide)
  have XtP:=zp false [15,23,53] [] 0 0 (by decide)
  have XtQ:=zu 3 1 [1,11,35] (by decide)
  have XtR:=zp false [20,24,53] [] 0 0 (by decide)
  have XtS:=zp true [14,41,55] [] 0 0 (by decide)
  have XtT:=zp false [5,29,63] [] 0 0 (by decide)
  have XtU:=zp false [5,51] [46] 0 1 (by decide)
  have XtV:=zp false [9,24,29] [] 0 0 (by decide)
  have XtW:=zp true [22,35,47] [] 0 0 (by decide)
  have XtY:=zp true [22,47,62] [] 0 0 (by decide)
  have XtZ:=zu 5 0 [7,1,37] (by decide)
  have Xua:=zp false [23,29,63] [] 0 0 (by decide)
  have Xub:=zp true [28,41,59] [] 0 0 (by decide)
  have Xuc:=zp true [19,22,59] [] 0 0 (by decide)
  have Xud:=zp true [21,35,59] [] 0 0 (by decide)
  have Xue:=zp false [15,17,20] [] 0 0 (by decide)
  have Xuf:=zc 7 (by decide)
  have Xug:=zp false [23,57,63] [] 0 0 (by decide)
  have Xuh:=zp true [19,31,41] [] 0 0 (by decide)
  have Xui:=zp false [23,51] [46] 0 1 (by decide)
  have Xuj:=zp false [15,20,23] [] 0 0 (by decide)
  have Xuk:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xul:=zp true [31,41,59] [] 0 0 (by decide)
  have Xum:=zp false [9,17,63] [] 0 0 (by decide)
  have Xun:=zp true [22,28,59] [] 0 0 (by decide)
  have Xuo:=zp true [28,31,47] [] 0 0 (by decide)
  have Xup:=zp true [14,47,59] [] 0 0 (by decide)
  have Xuq:=zp true [35,38,47] [] 0 0 (by decide)
  have Xur:=zp false [5,63] [46] 0 1 (by decide)
  have Xus:=zb 51 2 (by decide)
  have Xut:=zp false [17,18,23] [] 0 0 (by decide)
  have Xuu:=zp true [28,35,55] [] 0 0 (by decide)
  have Xuv:=zp false [5,9,23] [] 0 0 (by decide)
  have Xuw:=zp true [14,55,62] [] 0 0 (by decide)
  have Xux:=zp false [9,29,63] [] 0 0 (by decide)
  have Xuz:=zb 59 0 (by decide)
  have XuA:=zp true [22,59,62] [] 0 0 (by decide)
  have XuB:=zl 5 0 [4,1,13,21,37] (by decide)
  have XuC:=zp true [28,47,61] [] 0 0 (by decide)
  have XuD:=zb 62 0 (by decide)
  have XuE:=zp false [17,57,63] [] 0 0 (by decide)
  have XuF:=zp false [3,23,63] [] 0 0 (by decide)
  have XuG:=zu 7 0 [6,5,3] (by decide)
  have XuH:=zp false [24,29,53] [] 0 0 (by decide)
  have XuI:=zp false [5,20,29] [] 0 0 (by decide)
  have XuJ:=zp false [15,20,53] [] 0 0 (by decide)
  have XuK:=zl 2 1 [3,6,10,18,34] (by decide)
  have XuL:=zp false [20,23,29] [] 0 0 (by decide)
  have XuM:=zp false [3,33,63] [] 0 0 (by decide)
  have XuN:=zp false [5,18] [46] 0 1 (by decide)
  have XuO:=zp false [9,20,53] [] 0 0 (by decide)
  have XuP:=zp false [15,29,63] [] 0 0 (by decide)
  have XuQ:=zb 53 1 (by decide)
  have XuR:=zp true [22,41,55] [] 0 0 (by decide)
  have XuS:=zp false [5,9,53] [] 0 0 (by decide)
  have XuT:=zu 11 1 [9,15,3] (by decide)
  have XuU:=zp true [19,21,59] [] 0 0 (by decide)
  have XuV:=zp false [5,53,63] [] 0 0 (by decide)
  have XuW:=zp false [9,33,63] [] 0 0 (by decide)
  have XuX:=zb 59 3 (by decide)
  have XuY:=zp false [17,29,53] [] 0 0 (by decide)
  have XuZ:=zp false [23,39,63] [] 0 0 (by decide)
  have Xva:=zp true [28,55,62] [] 0 0 (by decide)
  have Xvb:=zp false [17,63] [40] 1 0 (by decide)
  have Xvc:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xvd:=zp false [18,23,53] [] 0 0 (by decide)
  have Xve:=zu 7 0 [6,3,39] (by decide)
  have Xvf:=zp false [24,30,63] [] 0 0 (by decide)
  have Xvg:=zp false [5,20,57] [] 0 0 (by decide)
  have Xvh:=zp true [19,41,47] [] 0 0 (by decide)
  have Xvi:=zp true [59,61,62] [] 0 0 (by decide)
  have Xvj:=zu 3 1 [2,11,19] (by decide)
  have Xvk:=zp false [20,23,57] [] 0 0 (by decide)
  have Xvl:=zp false [29,53,63] [] 0 0 (by decide)
  have Xvm:=zp true [31,59,61] [] 0 0 (by decide)
  have Xvn:=zp false [5,33] [40] 1 0 (by decide)
  have Xvo:=zp true [22,31,59] [] 0 0 (by decide)
  have Xvp:=zb 54 0 (by decide)
  have Xvq:=zp false [17,20,63] [] 0 0 (by decide)
  have Xvr:=zp true [22,47,55] [] 0 0 (by decide)
  have Xvs:=zu 5 0 [4,7,13] (by decide)
  have Xvt:=zp true [14,22,59] [] 0 0 (by decide)
  have Xvu:=zp false [5,15,20] [] 0 0 (by decide)
  have Xvv:=zu 11 1 [9,27,43] (by decide)
  have Xvw:=zp false [51,57,63] [] 0 0 (by decide)
  have Xvx:=zp false [9,53,63] [] 0 0 (by decide)
  have Xvz:=zc 1 (by decide)
  have XvA:=zu 6 0 [7,14,38] (by decide)
  have XvB:=zp false [23,53,57] [] 0 0 (by decide)
  have XvC:=zp false [5,17,63] [] 0 0 (by decide)
  have XvD:=zp true [19,28,59] [] 0 0 (by decide)
  have XvE:=zp true [21,55,59] [] 0 0 (by decide)
  have XvF:=zp false [15,18,29] [] 0 0 (by decide)
  have XvG:=zp false [18,24,63] [] 0 0 (by decide)
  have XvH:=zu 7 0 [5,23,39] (by decide)
  have XvI:=zp false [24,53,63] [] 0 0 (by decide)
  have XvJ:=zp true [19,47,55] [] 0 0 (by decide)
  have XvK:=zp false [3,23] [46] 0 1 (by decide)
  have XvL:=zp false [9,17,29] [] 0 0 (by decide)
  have XvM:=zp true [22,28,41] [] 0 0 (by decide)
  have XvN:=zp false [29,63] [46] 0 1 (by decide)
  have XvO:=zp false [15,23,63] [] 0 0 (by decide)
  have XvP:=zp false [20,24,63] [] 0 0 (by decide)
  have XvQ:=zs 10 (by decide)
  have XvR:=zb 55 3 (by decide)
  have XvS:=zp false [17,23,63] [] 0 0 (by decide)
  have XvT:=zu 5 0 [7,13,21] (by decide)
  have XvU:=zp true [19,22,61] [] 0 0 (by decide)
  have XvV:=zp false [15,17,23] [] 0 0 (by decide)
  have XvW:=zb 61 2 (by decide)
  have XvX:=zl 6 1 [7,4,2,14,38] (by decide)
  have XvY:=zp false [24,29,30] [] 0 0 (by decide)
  have XvZ:=zp true [19,31,47] [] 0 0 (by decide)
  have Xwa:=zp false [23,63] [40] 1 0 (by decide)
  have Xwb:=zp true [14,19,22] [] 0 0 (by decide)
  have Xwc:=zl 7 0 [6,3,15,23,39] (by decide)
  have Xwd:=zp false [29,30,63] [] 0 0 (by decide)
  have Xwe:=zp true [31,41,61] [] 0 0 (by decide)
  have Xwf:=zp true [19,59,61] [] 0 0 (by decide)
  have Xwg:=zp true [22,28,61] [] 0 0 (by decide)
  have Xwh:=zp false [15,24,63] [] 0 0 (by decide)
  have Xwi:=zp true [35,38,55] [] 0 0 (by decide)
  have Xwj:=zp false [3,5,63] [] 0 0 (by decide)
  have Xwk:=zp false [15,53,63] [] 0 0 (by decide)
  have Xwl:=zb 51 4 (by decide)
  have Xwm:=zp false [20,53,57] [] 0 0 (by decide)
  have Xwn:=zp true [14,22,28] [] 0 0 (by decide)
  have Xwo:=zp false [5,9,29] [] 0 0 (by decide)
  have Xwp:=zu 11 1 [10,15,3] (by decide)
  have Xwq:=zp false [33,57,63] [] 0 0 (by decide)
  have Xwr:=zp false [9,63] [40] 1 0 (by decide)
  have Xws:=zb 59 1 (by decide)
  have Xwt:=zp false [17,24,63] [] 0 0 (by decide)
  have Xwu:=zp true [22,61,62] [] 0 0 (by decide)
  have Xwv:=zp false [3,17,51] [] 0 0 (by decide)
  have Xww:=zp false [23,33,53] [] 0 0 (by decide)
  have Xwx:=zp true [28,47,62] [] 0 0 (by decide)
  have Xwy:=zp false [5,15,63] [] 0 0 (by decide)
  have Xwz:=zp true [38,47,55] [] 0 0 (by decide)
  have XwA:=zc 6 (by decide)
  have XwB:=zu 7 0 [6,5,23] (by decide)
  have XwC:=zp false [24,29,57] [] 0 0 (by decide)
  have XwD:=zp false [5,20,33] [] 0 0 (by decide)
  have XwE:=zs 3 (by decide)
  have XwF:=zp false [20,23,33] [] 0 0 (by decide)
  have XwH:=zp true [31,47,62] [] 0 0 (by decide)
  have XwI:=zp false [5,24,53] [] 0 0 (by decide)
  have XwJ:=zp false [9,20,63] [] 0 0 (by decide)
  have XwK:=zp true [22,31,41] [] 0 0 (by decide)
  have XwL:=zp false [53,63] [46] 0 1 (by decide)
  have XwM:=zp true [22,41,59] [] 0 0 (by decide)
  have XwN:=zp false [3,9,63] [] 0 0 (by decide)
  have XwO:=zp false [23,24,53] [] 0 0 (by decide)
  have XwP:=zp true [14,22,41] [] 0 0 (by decide)
  have XwQ:=zp false [5,9,63] [] 0 0 (by decide)
  have XwR:=zb 59 4 (by decide)
  have XwS:=zp false [17,29,57] [] 0 0 (by decide)
  have XwT:=zp false [23,51,53] [] 0 0 (by decide)
  have XwU:=zp true [14,28,31] [] 0 0 (by decide)
  have XwV:=zp true [28,59,61] [] 0 0 (by decide)
  have XwW:=zp false [5,17,29] [] 0 0 (by decide)
  have XwX:=zp true [41,47,61] [] 0 0 (by decide)
  have XwY:=zp false [17,63] [46] 0 1 (by decide)
  have XwZ:=zp false [15,17,63] [] 0 0 (by decide)
  have Xxa:=zb 62 4 (by decide)
  have Xxb:=zu 7 0 [6,23,39] (by decide)
  have Xxc:=zp true [14,31,59] [] 0 0 (by decide)
  have Xxd:=zp false [5,20,63] [] 0 0 (by decide)
  have Xxe:=zp true [22,28,31] [] 0 0 (by decide)
  have Xxf:=zp false [20,23,63] [] 0 0 (by decide)
  have Xxg:=zp true [14,19,59] [] 0 0 (by decide)
  have Xxh:=zp false [3,57,63] [] 0 0 (by decide)
  have Xxi:=zp false [29,54,63] [] 0 0 (by decide)
  have Xxj:=zp false [5,33] [46] 0 1 (by decide)
  have Xxk:=zp false [9,23,53] [] 0 0 (by decide)
  have Xxl:=zp true [22,31,61] [] 0 0 (by decide)
  have Xxm:=zp false [17,23,29] [] 0 0 (by decide)
  have Xxn:=zp true [22,47,59] [] 0 0 (by decide)
  have Xxo:=zu 5 0 [4,7,37] (by decide)
  have Xxp:=zp true [14,22,61] [] 0 0 (by decide)
  have Xxq:=zp false [5,15,23] [] 0 0 (by decide)
  have Xxr:=zp true [19,22,47] [] 0 0 (by decide)
  have Xxs:=zp false [9,57,63] [] 0 0 (by decide)
  have Xxt:=zp false [23,53,63] [] 0 0 (by decide)
  have Xxu:=zp true [14,28,41] [] 0 0 (by decide)
  have Xxv:=zp true [19,28,61] [] 0 0 (by decide)
  have Xxw:=zp true [21,59,62] [] 0 0 (by decide)
  have Xxx:=zp false [3,29,63] [] 0 0 (by decide)
  have Xxy:=zu 7 0 [3,23,39] (by decide)
  have Xxz:=zp false [5,23,33] [] 0 0 (by decide)
  have XxA:=zp true [19,47,59] [] 0 0 (by decide)
  have XxB:=zp true [22,28,47] [] 0 0 (by decide)
  have XxC:=zp false [15,24,29] [] 0 0 (by decide)
  have XxD:=zp false [20,29,53] [] 0 0 (by decide)
  have XxF:=zp true [14,41,61] [] 0 0 (by decide)
  have XxH:=zc 9 (by decide)
  have XxI:=zp false [17,24,29] [] 0 0 (by decide)
  have XxJ:=zp true [22,55,61] [] 0 0 (by decide)
  have XxK:=zp false [3,15,63] [] 0 0 (by decide)
  have XxL:=zu 5 0 [7,13,37] (by decide)
  have XxM:=zp true [19,22,62] [] 0 0 (by decide)
  have XxN:=zp false [24,29,33] [] 0 0 (by decide)
  have XxO:=zp true [14,28,61] [] 0 0 (by decide)
  have XxP:=zp false [5,18,63] [] 0 0 (by decide)
  have XxQ:=zp false [23,63] [46] 0 1 (by decide)
  have XxR:=zl 7 0 [5,3,15,23,39] (by decide)
  have XxS:=zp false [5,23,57] [] 0 0 (by decide)
  have XxT:=zp false [30,57,63] [] 0 0 (by decide)
  have XxU:=zp false [5,33,63] [] 0 0 (by decide)
  have XxV:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XxW:=zb 51 5 (by decide)
  have XxX:=zp false [17,18,51] [] 0 0 (by decide)
  have XxZ:=zp false [20,53,63] [] 0 0 (by decide)
  have Xya:=zp true [14,22,31] [] 0 0 (by decide)
  have Xyb:=zp false [39,51,63] [] 0 0 (by decide)
  have Xyc:=zp false [5,51,63] [] 0 0 (by decide)
  have Xyd:=zp false [9,63] [46] 0 1 (by decide)
  have Xye:=zb 59 2 (by decide)
  have Xyf:=zp false [17,51] [46] 0 1 (by decide)
  have Xyg:=zb 62 1 (by decide)
  have Xyh:=zu 7 0 [6,5,39] (by decide)
  have Xyi:=zp false [24,29,63] [] 0 0 (by decide)
  have Xyj:=zp true [14,31,41] [] 0 0 (by decide)
  have Xyk:=zp true [55,59,62] [] 0 0 (by decide)
  have Xyl:=zp false [24,63] [40] 1 0 (by decide)
  have Xym:=zp false [15,20,63] [] 0 0 (by decide)
  have Xyn:=zu 3 0 [7,19,35] (by decide)
  have Xyo:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xyp:=zp false [29,39,63] [] 0 0 (by decide)
  have Xyq:=zp true [14,38,41] [] 0 0 (by decide)
  have Xyr:=zp false [5,24,63] [] 0 0 (by decide)
  have Xys:=zp true [22,31,47] [] 0 0 (by decide)
  have Xyt:=zp false [57,63] [40] 1 0 (by decide)
  have Xyu:=zp false [15,30,57] [] 0 0 (by decide)
  have Xyw:=zp false [17,20,29] [] 0 0 (by decide)
  have Xyx:=zp true [22,41,61] [] 0 0 (by decide)
  have Xyy:=zp false [23,24,63] [] 0 0 (by decide)
  have Xyz:=zp true [14,22,47] [] 0 0 (by decide)
  have XyA:=zp true [28,38,47] [] 0 0 (by decide)
  have XyB:=zp false [5,15,17] [] 0 0 (by decide)
  have XyC:=zu 11 1 [9,3,27] (by decide)
  have XyD:=zp false [51,53,63] [] 0 0 (by decide)
  have XyE:=zp false [5,57,63] [] 0 0 (by decide)
  have XyF:=zp false [17,29,63] [] 0 0 (by decide)
  have XyG:=zp false [3,18,51] [] 0 0 (by decide)
  have XyH:=zp true [28,59,62] [] 0 0 (by decide)
  have XyI:=zp true [19,28,41] [] 0 0 (by decide)
  have XyJ:=zp false [18,23] [46] 0 1 (by decide)
  have XyK:=zu 7 0 [5,3,23] (by decide)
  have XyL:=zp true [14,31,61] [] 0 0 (by decide)
  have XyM:=zp true [19,41,59] [] 0 0 (by decide)
  have XyN:=zp false [3,17] [46] 0 1 (by decide)
  have XyO:=zp false [29,63] [40] 0 0 (by decide)
  have XyP:=zu 3 1 [1,11,19] (by decide)
  have XyQ:=zp false [29,57,63] [] 0 0 (by decide)
  have XyR:=zp true [14,41,47] [] 0 0 (by decide)
  have XyS:=zp false [5,29,57] [] 0 0 (by decide)
  have XyT:=zp false [5,51] [40] 1 0 (by decide)
  have XyU:=zp false [9,23,63] [] 0 0 (by decide)
  have XyV:=zp true [22,31,62] [] 0 0 (by decide)
  have XyX:=zb 54 5 (by decide)
  have XyY:=zp false [17,23,51] [] 0 0 (by decide)
  have XyZ:=zp true [22,47,61] [] 0 0 (by decide)
  have Xza:=zu 5 0 [7,1,13] (by decide)
  have Xzb:=zp false [23,29,53] [] 0 0 (by decide)
  have Xzc:=zp true [14,22,62] [] 0 0 (by decide)
  have Xzd:=zp false [53,57,63] [] 0 0 (by decide)
  have Xze:=zp true [19,22,55] [] 0 0 (by decide)
  have Xzf:=zp true [21,35,55] [] 0 0 (by decide)
  have Xzg:=zb 61 1 (by decide)
  have Xzh:=zp false [15,18,63] [] 0 0 (by decide)
  have Xzj:=zp false [18,29,63] [] 0 0 (by decide)
  have Xzk:=zl 7 0 [6,5,3,15,39] (by decide)
  have Xzl:=zp false [24,57,63] [] 0 0 (by decide)
  have Xzm:=zp true [19,47,61] [] 0 0 (by decide)
  have Xzn:=zp false [3,51] [46] 0 1 (by decide)
  have Xzo:=zp false [15,24,30] [] 0 0 (by decide)
  have Xzp:=zs 4 (by decide)
  have Xzq:=zp false [20,29,63] [] 0 0 (by decide)
  have Xzr:=zp true [14,41,62] [] 0 0 (by decide)
  have Xzs:=zp false [9,24,63] [] 0 0 (by decide)
  have Xzu:=zp false [3,17,18] [] 0 0 (by decide)
  have Xzv:=zu 5 0 [7,21,37] (by decide)
  have Xzw:=zp true [28,47,55] [] 0 0 (by decide)
  have Xzx:=zp false [17,18] [46] 0 1 (by decide)
  have Xzy:=zp false [15,17,29] [] 0 0 (by decide)
  have Xzz:=zb 61 4 (by decide)
  have XzA:=zp false [3,23,51] [] 0 0 (by decide)
  have XzB:=zp true [14,28,62] [] 0 0 (by decide)
  have XzC:=zp false [18,57,63] [] 0 0 (by decide)
  have XzD:=zp true [14,19,28] [] 0 0 (by decide)
  have XzF:=zp true [31,47,55] [] 0 0 (by decide)
  have XzG:=zp false [5,23,63] [] 0 0 (by decide)
  have XzH:=zp true [21,22,28] [] 0 0 (by decide)
  have XzI:=zp false [9,18,63] [] 0 0 (by decide)
  have XzJ:=zp false [20,33,53] [] 0 0 (by decide)
  have XzK:=zp true [28,35,38] [] 0 0 (by decide)
  have XzM:=zp true [14,55,59] [] 0 0 (by decide)
  have XzN:=zp false [9,29,53] [] 0 0 (by decide)
  have XzO:=zp false [15,57,63] [] 0 0 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u12 := (R u76 (zs 11 (by decide)) 76)
  have u28 := (R u92 (zs 27 (by decide)) 92)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xai:=bk43.2.1.2.2.2.2
  have Xar:=bk107.2.2.2.1.2.2
  have Xas:=bk113.1.1.2.1.2.2
  have XaA:=bk109.1.2.1.2.1
  have XaG:=bk107.1.2.2.2.1.2
  have XaH:=bk113.2.2.2.2.1.2
  have XaJ:=bk109.2.2.1.1.2
  have XaK:=bk109.2.2.2.2.1
  have XaM:=bk49.2.1.1.1.2.1
  have XaS:=bk107.2.1.2.2.1.1
  have XaZ:=bk109.1.1.1.1.2
  have Xbc:=bk43.2.1.1.1.1
  have Xbf:=bk45.2.2.2.1.2.2
  have Xbg:=bk113.1.2.1.2.2.2
  have Xbj:=bk113.2.2.1.2.2.1
  have Xbl:=bk43.2.2.1.1.2.2
  have Xbn:=bk113.2.1.2.1.1
  have XbB:=bk109.2.1.1.1.1
  have XbJ:=bk113.1.2.2.1.2.2
  have XbQ:=bk107.2.2.1.1.2.2
  have XbR:=bk113.2.1.1.2.2.2
  have XbZ:=bk113.1.1.1.2.2.1
  have Xcd:=bk109.2.1.1.1.2
  have Xcg:=bk49.1.2.1.2.1
  have Xci:=bk49.2.1.2.2.2.2
  have Xck:=bk43.2.1.1.2.1.2
  have Xcm:=bk109.2.2.2.1.1
  have Xcs:=bk43.2.1.2.1.2.2
  have XcF:=bk43.2.1.1.2.2.2
  have XcL:=bk107.1.2.1.2.1.1
  have XcN:=bk45.1.2.1.2.2.1
  have XcO:=bk107.2.2.2.1.1
  have XcQ:=bk113.1.1.2.2.1
  have XcZ:=bk109.1.2.1.1.2
  have Xdb:=bk49.1.2.1.1.2.2
  have Xde:=bk113.2.2.1.1.1
  have Xdg:=bk107.2.1.1.1.1
  have Xdh:=bk113.2.2.2.2.2.2
  have Xdi:=bk109.2.1.2.2.2.1
  have Xdk:=bk113.2.1.2.1.2.2
  have XdD:=bk109.1.2.2.2.2.2
  have XdE:=bk109.1.1.1.1.1
  have XdJ:=bk43.1.2.2.2.1.1
  have XdM:=bk113.1.2.1.2.2.1
  have XdP:=bk113.2.1.2.2.2.2
  have XdS:=bk43.2.2.1.2.1.1
  have XdU:=bk113.2.1.1.2.2.1
  have Xec:=bk107.2.1.1.2.2.2
  have Xee:=bk49.1.1.2.1.2.1
  have Xek:=bk109.1.2.2.1.2
  have Xer:=bk45.2.2.2.2.1.2
  have Xes:=bk107.1.1.2.1.2.2
  have Xet:=bk113.2.1.1.1.1
  have Xex:=bk107.2.1.1.2.1.2
  have Xez:=bk107.2.2.1.2.1.1
  have XeC:=bk113.2.1.1.1.2.1
  have XeL:=bk113.1.1.1.2.2.2
  have XeW:=bk49.2.2.1.2.1
  have XeZ:=bk109.2.2.1.2.2.2
  have Xfb:=bk107.1.1.2.2.2.1
  have Xfq:=bk107.2.1.2.1.2.2
  have Xfz:=bk107.1.2.1.2.1.2
  have XfB:=bk107.2.2.2.2.2.2
  have XfC:=bk45.1.1.1.2.2.1
  have XfJ:=bk109.2.1.2.1.1
  have XfM:=bk113.1.2.2.1.1
  have XfP:=bk107.1.2.2.2.1.1
  have XfR:=bk109.2.2.1.2.1
  have XfU:=bk113.2.1.2.2.1
  have Xga:=bk107.2.1.2.2.2.1
  have Xgi:=bk109.1.2.2.2.2.1
  have Xgk:=bk109.1.1.1.2.2.2
  have Xgo:=bk45.2.2.2.1.1
  have Xgq:=bk113.1.2.2.2.2.1
  have Xgt:=bk113.2.1.2.2.2.1
  have Xgv:=bk43.2.2.1.1.2.1
  have Xgx:=bk113.2.1.1.2.1
  have XgF:=bk43.2.2.2.2.1.2
  have XgL:=bk49.1.2.1.2.2.2
  have XgQ:=bk109.2.2.2.1.2.2
  have XgS:=bk113.1.2.2.2.2.2
  have Xha:=bk107.2.2.1.1.2.1
  have Xhf:=bk43.1.2.1.1.2.1
  have Xhh:=bk107.2.2.2.2.1.1
  have Xhp:=bk109.1.2.2.1.1
  have Xhr:=bk49.1.2.2.1.2.2
  have Xht:=bk113.2.2.1.2.1
  have Xhw:=bk107.1.2.2.2.2.1
  have Xhy:=bk109.2.2.2.2.2.2
  have XhB:=bk49.2.1.2.1.2.1
  have XhI:=bk43.2.1.2.2.1.1
  have XhV:=bk107.2.1.2.1.2.1
  have Xie:=bk45.2.1.1.2.2.2
  have Xig:=bk109.1.1.1.2.1
  have Xih:=bk113.1.2.1.1.1
  have Xio:=bk45.2.2.2.2.1.1
  have Xip:=bk113.1.2.2.1.2.1
  have Xis:=bk107.1.2.2.1.2.1
  have Xiu:=bk43.2.2.1.2.1.2
  have Xiy:=bk113.2.1.2.1.2.1
  have XiG:=bk107.2.1.2.2.2.2
  have XiO:=bk109.1.2.2.2.1
  have XiQ:=bk109.1.1.1.2.2.1
  have XiW:=bk113.1.2.2.2.1
  have Xjb:=bk107.1.2.1.2.2.2
  have Xjd:=bk107.2.2.1.2.1.2
  have Xjf:=bk113.2.1.1.1.2.2
  have Xjo:=bk113.1.1.1.2.1
  have Xjt:=bk109.2.1.1.2.2.2
  have Xjw:=bk49.1.2.1.2.2.1
  have Xjy:=bk49.2.2.1.1.2.2
  have XjB:=bk109.2.2.2.1.2.1
  have XjD:=bk107.1.1.2.2.1.1
  have XjE:=bk113.1.2.1.2.1
  have XjU:=bk107.1.2.1.1.2.1
  have XjW:=bk107.2.2.2.2.1.2
  have Xkd:=bk109.1.2.1.2.2.1
  have Xke:=bk49.1.2.2.1.2.1
  have Xkg:=bk107.1.2.2.2.2.2
  have Xkh:=bk113.2.2.2.1.2.1
  have Xkj:=bk109.2.2.1.1.1
  have Xkk:=bk109.2.2.2.2.2.1
  have Xkn:=bk49.2.1.1.2.2.2
  have Xkr:=bk43.2.1.2.2.2.1
  have XkB:=bk1.1.1.1.1.2.1
  have XkE:=bk65.2.2.1.1.2.1
  have XkI:=bk107.1.2.1.1.2.2
  have XkK:=bk45.1.2.1.2.2.2
  have XkL:=bk45.1.1.1.2.1
  have XkN:=bk109.1.1.2.2.2.1
  have XkP:=bk65.1.2.1.2.2.2
  have XkS:=bk49.1.2.2.2.2.1
  have XkU:=bk113.2.2.1.1.2.1
  have XkW:=bk65.2.1.1.1.2.2
  have XkX:=bk65.2.2.2.2.1.2
  have Xlc:=bk65.1.1.1.1.2.1
  have Xle:=bk65.2.2.1.2.2.2
  have Xlp:=bk113.1.1.2.2.2.2
  have Xlt:=bk65.1.2.1.1.2.1
  have XlB:=bk107.1.2.2.1.2.2
  have XlF:=bk1.1.2.2.2.1.2
  have XlJ:=bk49.1.1.1.1.2.2
  have XlQ:=bk65.2.1.2.2.1.1
  have XlT:=bk1.2.1.1.2.1.2
  have XlV:=bk43.1.2.2.1.1
  have XlW:=bk45.2.1.2.2.2.2
  have XlX:=bk45.2.2.2.2.2.1
  have XlZ:=bk43.1.1.2.1.2.2
  have Xmc:=bk107.1.2.1.2.2.1
  have Xmf:=bk65.1.2.2.2.1.2
  have Xmk:=bk45.1.2.2.2.1
  have Xml:=bk43.2.2.2.1.2.1
  have Xmp:=bk65.1.2.1.2.2.1
  have Xmy:=bk65.2.1.1.2.1.1
  have XmA:=bk45.2.1.2.1.2.1
  have XmB:=bk107.1.1.2.2.2.2
  have XmF:=bk1.2.2.1.2.1.2
  have XmK:=bk1.1.1.1.2.1
  have XmM:=bk65.2.2.1.1.2.2
  have XmT:=bk45.1.1.1.1.2.1
  have XmV:=bk65.1.2.2.1.1
  have Xna:=bk65.2.2.2.1.2.1
  have Xnb:=bk109.2.2.1.2.2.1
  have Xne:=bk65.1.1.1.2.1
  have Xnf:=bk65.2.2.2.1.1
  have Xni:=bk1.1.2.1.1.2.2
  have Xnm:=bk113.1.1.2.2.2.1
  have Xnr:=bk45.2.2.1.1.2.1
  have Xns:=bk45.2.2.2.1.2.1
  have Xnw:=bk107.2.1.1.1.2.2
  have Xnz:=bk1.1.2.2.2.2.1
  have XnB:=bk65.1.1.2.1.2.1
  have XnK:=bk65.2.1.2.2.1.2
  have XnO:=bk65.2.1.2.1.2.2
  have XnP:=bk43.2.1.1.1.2.1
  have XnR:=bk45.2.1.2.2.1
  have XnY:=bk65.1.2.2.2.2.1
  have Xob:=bk65.1.1.2.2.2.1
  have Xoc:=bk45.2.1.1.1.1
  have Xod:=bk43.2.2.2.2.2.1
  have Xof:=bk45.1.1.2.2.1
  have Xoh:=bk65.1.2.1.1.2.2
  have Xoj:=bk109.1.2.1.2.2.2
  have Xol:=bk49.1.2.2.2.1
  have Xoo:=bk65.2.1.1.2.1.2
  have Xoq:=bk113.2.2.2.1.2.2
  have Xor:=bk45.2.1.2.1.1
  have Xou:=bk1.2.2.1.1.2.2
  have Xov:=bk43.2.1.2.1.2.1
  have XoB:=bk1.1.1.2.1.2.1
  have XoE:=bk65.2.2.1.2.1.1
  have XoK:=bk45.1.2.1.2.1
  have XoL:=bk113.1.1.2.1.2.1
  have XoO:=bk65.1.2.2.1.2.2
  have XoP:=bk43.1.2.2.2.2.1
  have XoT:=bk113.2.2.2.1.1
  have XoX:=bk65.1.1.1.2.2.1
  have Xpa:=bk65.2.1.2.2.2.2
  have Xpf:=bk1.1.2.1.2.1.1
  have Xpl:=bk113.1.2.1.1.2.2
  have Xpq:=bk43.1.2.2.1.2.1
  have Xps:=bk45.2.2.1.1.1
  have Xpy:=bk107.2.1.1.2.1.1
  have XpB:=bk1.1.2.2.2.2.2
  have XpE:=bk65.1.1.2.1.2.2
  have XpN:=bk1.1.2.1.1.2.1
  have XpR:=bk109.2.1.1.2.2.1
  have XpT:=bk65.2.1.2.2.2.1
  have XpX:=bk65.2.1.2.1.1
  have XpZ:=bk43.1.2.1.2.2.2
  have Xqa:=bk45.2.1.2.2.2.1
  have Xqb:=bk107.1.1.2.2.1.2
  have Xqf:=bk65.1.2.2.2.2.2
  have Xqm:=bk45.1.2.2.1.2.2
  have Xqn:=bk113.1.1.1.1.2.2
  have Xqo:=bk45.1.1.2.2.2.1
  have Xqq:=bk65.1.2.1.2.1.1
  have Xqy:=bk65.2.1.1.2.2.1
  have Xqz:=bk113.2.2.2.2.1.1
  have XqA:=bk45.2.2.1.2.1
  have XqB:=bk1.2.2.1.2.2.2
  have XqC:=bk107.1.1.2.1.1
  have XqL:=bk1.1.2.1.2.1.2
  have XqR:=bk65.1.2.2.2.1.1
  have XqT:=bk43.1.2.2.2.1.2
  have XqY:=bk113.2.2.1.2.2.2
  have Xrb:=bk65.2.2.1.1.1
  have Xrg:=bk1.1.2.1.2.2.2
  have Xrk:=bk1.2.1.2.2.1.1
  have Xrl:=bk113.1.2.1.1.2.1
  have Xrn:=bk1.2.1.2.1.1
  have Xrp:=bk43.1.2.2.1.2.2
  have Xrr:=bk45.2.2.1.1.2.2
  have Xrs:=bk45.2.2.2.2.2.2
  have Xrz:=bk1.2.1.1.1.1
  have XrE:=bk43.2.2.2.1.2.2
  have XrK:=bk65.1.2.1.2.1.2
  have XrS:=bk43.1.2.1.2.2.1
  have XrT:=bk45.2.1.2.1.2.2
  have XrW:=bk65.2.1.1.1.1
  have Xsb:=bk45.1.2.2.1.1
  have Xsc:=bk45.1.1.1.1.1
  have Xsd:=bk113.1.1.1.1.2.1
  have Xse:=bk109.1.1.2.2.2.2
  have Xsh:=bk65.1.2.2.1.2.1
  have Xsq:=bk113.2.2.1.1.2.2
  have Xss:=bk65.2.1.1.1.2.1
  have Xsw:=bk65.2.2.1.2.1.2
  by_cases h8 : (∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
    have good : Claims4 f s35438 := ⟨⟨⟨⟨⟨⟨XkB,(zb 51 1 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),XkB⟩,⟨Xag,(R (zp true [13,28,61] [] 0 0 (by decide)) u78 78),Xag,Xag⟩,⟨(R u8 XkC 8),(R (R (R (zp true [22,37,62] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R u8 XkC 8),(R u8 XkC 8)⟩,⟨XkD,(R (zp false [3,6,29] [] 0 0 (by decide)) u30 30),XkD,XkD⟩⟩,⟨⟨XkE,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R (R (zp false [20,33,63] [] 0 0 (by decide)) u64 64) u128 128),XkE⟩,⟨(R u26 Xah 26),(zp true [14,21,62] [] 0 0 (by decide)),(R u26 Xah 26),(R u26 Xah 26)⟩,⟨Xai,XsA,Xai,Xai⟩,⟨Xaj,XsB,Xaj,Xaj⟩⟩,⟨⟨(R u76 XsC 76),(R (zp true [26,31] [16] 1 0 (by decide)) u91 91),(R (R XsD u64 64) u128 128),(R u76 XsC 76)⟩,⟨(R (R Xak u87 87) u91 91),XsE,(R (R Xak u87 87) u91 91),(R (R Xak u87 87) u91 91)⟩,⟨(R (R XkF u16 16) u64 64),XsF,(R (R XkF u16 16) u64 64),(R (R XkF u16 16) u64 64)⟩,⟨(R Xal u128 128),(zp false [5,39,54] [] 0 0 (by decide)),(R Xal u128 128),(R Xal u128 128)⟩⟩,⟨⟨XkG,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),XkG,XkG⟩,⟨Xam,(R (zp true [21,26,59] [] 0 0 (by decide)) u91 91),Xam,Xam⟩,⟨Xan,(zp false [9,33] [40] 1 0 (by decide)),Xan,Xan⟩,⟨XkH,(R XsG u30 30),XkH,XkH⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,Xab,(zp false [17,24,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Xao,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Xao,Xao⟩,⟨(R u109 XkI 109),(R (R XsI u23 23) u87 87),(R u109 XkI 109),(R u109 XkI 109)⟩,⟨(R Xap u87 87),XsJ,(R Xap u87 87),(R Xap u87 87)⟩⟩,⟨⟨XkJ,(zp true [14,61] [16] 1 0 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),XkJ⟩,⟨Xaq,(R (zp true [14,26,41] [] 0 0 (by decide)) u91 91),Xaq,Xaq⟩,⟨XkK,XsK,XkK,XkK⟩,⟨Xar,(R XsL u16 16),Xar,Xar⟩⟩,⟨⟨XkL,(zp true [28,41] [32] 0 1 (by decide)),XkL,XkL⟩,⟨XkM,(R (zp true [19,26,31] [] 0 0 (by decide)) u91 91),XkM,XkM⟩,⟨Xas,(R (zp true [37,59,61] [] 0 0 (by decide)) u102 102),Xas,Xas⟩,⟨(R Xat u128 128),(R (R (zp false [6,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xat u128 128),(R Xat u128 128)⟩⟩,⟨⟨Xau,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Xau,Xau⟩,⟨XkN,(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),XkN,XkN⟩,⟨XkO,XsM,XkO,XkO⟩,⟨Xav,(R XsN u16 16),Xav,Xav⟩⟩⟩,⟨⟨⟨XkP,XsO,(R (R XsP u64 64) u128 128),XkP⟩,⟨Xaw,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Xaw,Xaw⟩,⟨Xax,(R (zp true [26,31,62] [] 0 0 (by decide)) u91 91),Xax,Xax⟩,⟨Xay,XsQ,Xay,Xay⟩⟩,⟨⟨(R (R XkQ u72 72) u87 87),(R (zp true [21,26] [16] 1 0 (by decide)) u91 91),(R (zp false [24,29,51] [] 0 0 (by decide)) u30 30),(R (R XkQ u72 72) u87 87)⟩,⟨Xaz,(zp true [14,31,35] [] 0 0 (by decide)),Xaz,Xaz⟩,⟨XaA,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),XaA,XaA⟩,⟨(R u92 XaB 92),(zp false [5,20,24] [] 0 0 (by decide)),(R u92 XaB 92),(R u92 XaB 92)⟩⟩,⟨⟨(R XaC u16 16),(zp true [31,61] [16] 1 0 (by decide)),(R XaC u16 16),(R XaC u16 16)⟩,⟨XkR,XsR,XkR,XkR⟩,⟨XkS,XsS,XkS,XkS⟩,⟨XaD,(R (R (zp false [6,57,63] [] 0 0 (by decide)) u64 64) u128 128),XaD,XaD⟩⟩,⟨⟨XaE,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),XaE,XaE⟩,⟨XkT,(R (R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87) u91 91),XkT,XkT⟩,⟨XkU,(zp false [24,51] [40] 1 0 (by decide)),XkU,XkU⟩,⟨XkV,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),XkV,XkV⟩⟩⟩,⟨⟨⟨XkW,(R (R (zp true [13,26] [32] 0 1 (by decide)) u78 78) u91 91),(zp false [20,23,24] [] 0 0 (by decide)),XkW⟩,⟨XaF,XsT,XaF,XaF⟩,⟨XaG,(R (zp true [26,41,59] [] 0 0 (by decide)) u91 91),XaG,XaG⟩,⟨XaH,(zp false [3,33,39] [] 0 0 (by decide)),XaH,XaH⟩⟩,⟨⟨XkX,(R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R XsU u30 30) u64 64) u128 128),XkX⟩,⟨XaI,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),XaI,XaI⟩,⟨XaJ,(zp true [31,47,59] [] 0 0 (by decide)),XaJ,XaJ⟩,⟨XaK,(R XsV u30 30),XaK,XaK⟩⟩,⟨⟨(R u76 XaL 76),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R u76 XaL 76),(R u76 XaL 76)⟩,⟨XkY,(R (R XsW u23 23) u87 87),XkY,XkY⟩,⟨XaM,XsX,XaM,XaM⟩,⟨XaN,XsY,XaN,XaN⟩⟩,⟨⟨XkZ,(R (R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u91 91) u102 102),XkZ,XkZ⟩,⟨XaO,(R (R (R (zp true [22,31,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),XaO,XaO⟩,⟨Xla,(zp false [51,57] [46] 0 1 (by decide)),Xla,Xla⟩,⟨Xlb,(R (R XsZ u16 16) u30 30),Xlb,Xlb⟩⟩⟩⟩,⟨⟨⟨⟨Xlc,(zb 53 0 (by decide)),(R (R (zp false [17,18,63] [] 0 0 (by decide)) u64 64) u128 128),Xlc⟩,⟨XaP,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),XaP,XaP⟩,⟨(R u8 Xld 8),(R (R Xta u23 23) u87 87),(R u8 Xld 8),(R u8 Xld 8)⟩,⟨(R XaQ u23 23),(R (zp false [3,9,29] [] 0 0 (by decide)) u30 30),(R XaQ u23 23),(R XaQ u23 23)⟩⟩,⟨⟨Xle,(R (R (zp true [14,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (R Xtb u64 64) u128 128),Xle⟩,⟨(R (R (R u26 XaR 26) u28 28) u30 30),(R (R Xtc u23 23) u87 87),(R (R (R u26 XaR 26) u28 28) u30 30),(R (R (R u26 XaR 26) u28 28) u30 30)⟩,⟨XaS,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),XaS,XaS⟩,⟨(R XaT u90 90),(zp false [5,9,33] [] 0 0 (by decide)),(R XaT u90 90),(R XaT u90 90)⟩⟩,⟨⟨(R u92 (R u76 Xlf 76) 92),(R (R (zp true [26,37] [32] 0 1 (by decide)) u91 91) u102 102),(R (R (zp false [39,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R u92 (R u76 Xlf 76) 92)⟩,⟨XaU,(R (R Xtd u23 23) u87 87),XaU,XaU⟩,⟨Xlg,(zp true [35,61,62] [] 0 0 (by decide)),Xlg,Xlg⟩,⟨(R Xlh u64 64),Xte,(R Xlh u64 64),(R Xlh u64 64)⟩⟩,⟨⟨XaV,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),XaV,XaV⟩,⟨Xli,(zp true [21,28,38] [] 0 0 (by decide)),Xli,Xli⟩,⟨Xlj,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Xlj,Xlj⟩,⟨Xlk,(R (R Xtf u64 64) u128 128),Xlk,Xlk⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,Xth,(R (zp false [17,29,39] [] 0 0 (by decide)) u30 30),bk1.1.2.1.2.2.1⟩,⟨Xll,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),Xll,Xll⟩,⟨Xlm,(R (R (zp true [26,28,37] [] 0 0 (by decide)) u91 91) u102 102),Xlm,Xlm⟩,⟨Xln,Xti,Xln,Xln⟩⟩,⟨⟨(R (R Xlo u72 72) u102 102),(R (R (zp true [19,22] [16] 1 0 (by decide)) u23 23) u87 87),(zp false [23,39,51] [] 0 0 (by decide)),(R (R Xlo u72 72) u102 102)⟩,⟨XaW,(R (zp true [14,26,61] [] 0 0 (by decide)) u91 91),XaW,XaW⟩,⟨(R u45 XaX 45),Xtj,(R u45 XaX 45),(R u45 XaX 45)⟩,⟨XaY,(zp false [5,17,23] [] 0 0 (by decide)),XaY,XaY⟩⟩,⟨⟨XaZ,(zp true [28,55] [32] 0 1 (by decide)),XaZ,XaZ⟩,⟨(R u92 Xba 92),(R (zp true [19,26,62] [] 0 0 (by decide)) u91 91),(R u92 Xba 92),(R u92 Xba 92)⟩,⟨Xlp,(zp true [41,47,55] [] 0 0 (by decide)),Xlp,Xlp⟩,⟨Xab,(R (zp false [6,24,29] [] 0 0 (by decide)) u30 30),Xab,Xab⟩⟩,⟨⟨Xbb,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Xbb,Xbb⟩,⟨Xlq,(zp true [21,41,47] [] 0 0 (by decide)),Xlq,Xlq⟩,⟨Xlr,(zp false [17,53] [40] 1 0 (by decide)),Xlr,Xlr⟩,⟨Xls,(R Xtk u16 16),Xls,Xls⟩⟩⟩,⟨⟨⟨Xlt,Xtl,Xtm,Xlt⟩,⟨(R u8 Xlu 8),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u8 Xlu 8),(R u8 Xlu 8)⟩,⟨Xbc,(R (zp true [26,35,62] [] 0 0 (by decide)) u91 91),Xbc,Xbc⟩,⟨Xbd,(zp false [3,24,51] [] 0 0 (by decide)),Xbd,Xbd⟩⟩,⟨⟨(R u8 Xtn 8),(zp true [21,35] [32] 0 1 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),(R u8 Xtn 8)⟩,⟨Xbe,(zp true [14,31,47] [] 0 0 (by decide)),Xbe,Xbe⟩,⟨Xlv,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),Xlv,Xlv⟩,⟨Xbf,(zp false [5,20,53] [] 0 0 (by decide)),Xbf,Xbf⟩⟩,⟨⟨Xlw,(R (zp true [35,37] [16] 0 0 (by decide)) u102 102),Xlw,Xlw⟩,⟨(R Xlx u102 102),(R (zp true [19,37,61] [] 0 0 (by decide)) u102 102),(R Xlx u102 102),(R Xlx u102 102)⟩,⟨Xbg,(zp true [55,61,62] [] 0 0 (by decide)),Xbg,Xbg⟩,⟨Xbh,(R (R Xto u16 16) u30 30),Xbh,Xbh⟩⟩,⟨⟨Xbi,(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xbi,Xbi⟩,⟨Xly,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u23 23) u87 87) u91 91),Xly,Xly⟩,⟨Xbj,(R (R Xtp u64 64) u128 128),Xbj,Xbj⟩,⟨Xlz,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30),Xlz,Xlz⟩⟩⟩,⟨⟨⟨(R Xtq u12 12),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(zp false [20,23,53] [] 0 0 (by decide)),(R Xtq u12 12)⟩,⟨(R (R XlA u72 72) u87 87),Xtr,(R (R XlA u72 72) u87 87),(R (R XlA u72 72) u87 87)⟩,⟨XlB,(R (zp true [26,47,59] [] 0 0 (by decide)) u91 91),XlB,XlB⟩,⟨XlC,(R (R Xts u64 64) u128 128),XlC,XlC⟩⟩,⟨⟨XlD,(R (R (R (zp true [22,37] [32] 0 1 (by decide)) u23 23) u87 87) u102 102),(R (R (R Xtt u30 30) u64 64) u128 128),XlD⟩,⟨Xbk,(zp true [14,38,47] [] 0 0 (by decide)),Xbk,Xbk⟩,⟨(R u45 Xbl 45),(zp true [31,55,61] [] 0 0 (by decide)),(R u45 Xbl 45),(R u45 Xbl 45)⟩,⟨(R (R XlE u30 30) u64 64),(R (zp false [5,29,30] [] 0 0 (by decide)) u30 30),(R (R XlE u30 30) u64 64),(R (R XlE u30 30) u64 64)⟩⟩,⟨⟨(R u49 XlF 49),(zp true [41,61] [32] 0 1 (by decide)),(R u49 XlF 49),(R u49 XlF 49)⟩,⟨Xbm,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u23 23) u87 87),Xbm,Xbm⟩,⟨Xbn,(R (zp false [5,29] [46] 0 1 (by decide)) u30 30),Xbn,Xbn⟩,⟨Xbo,(zp false [9,23,30] [] 0 0 (by decide)),Xbo,Xbo⟩⟩,⟨⟨XlG,(R (R (zp true [13,26,55] [] 0 0 (by decide)) u78 78) u91 91),XlG,XlG⟩,⟨(R u8 XlH 8),(R (R Xtu u23 23) u87 87),(R u8 XlH 8),(R u8 XlH 8)⟩,⟨Xbp,(R (R (zp false [57,63] [46] 0 1 (by decide)) u64 64) u128 128),Xbp,Xbp⟩,⟨Xbq,(R (R (R Xtv u16 16) u64 64) u128 128),Xbq,Xbq⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 53 5 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Xbr,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Xbr,Xbr⟩,⟨Xbs,(R (R Xtx u23 23) u87 87),Xbs,Xbs⟩,⟨Xbt,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Xbt,Xbt⟩⟩,⟨⟨Xty,(zp true [14,31] [32] 0 1 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u30 30),Xty⟩,⟨(R Xbu u28 28),(R (R Xtz u23 23) u87 87),(R Xbu u28 28),(R Xbu u28 28)⟩,⟨(R u107 (R u76 Xbv 76) 107),XtA,(R u107 (R u76 Xbv 76) 107),(R u107 (R u76 Xbv 76) 107)⟩,⟨(R Xbw u90 90),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R Xbw u90 90),(R Xbw u90 90)⟩⟩,⟨⟨(R u76 XtB 76),(R (zp true [26,59] [32] 0 1 (by decide)) u91 91),(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u76 XtB 76)⟩,⟨(R (R (R XlI u16 16) u30 30) u64 64),(R (R XtC u23 23) u87 87),(R (R (R XlI u16 16) u30 30) u64 64),(R (R (R XlI u16 16) u30 30) u64 64)⟩,⟨XlJ,(R (zp true [37,38,61] [] 0 0 (by decide)) u102 102),XlJ,XlJ⟩,⟨XlK,(R (zp false [6,9,29] [] 0 0 (by decide)) u30 30),XlK,XlK⟩⟩,⟨⟨(R XlL u23 23),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R XlL u23 23),(R XlL u23 23)⟩,⟨XlM,(zp true [21,28,62] [] 0 0 (by decide)),XlM,XlM⟩,⟨XlN,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30),XlN,XlN⟩,⟨Xbx,(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xbx,Xbx⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,Xac,(zp false [17,30,39] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Xby,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102),Xby,Xby⟩,⟨Xbz,(R (zp true [26,28,62] [] 0 0 (by decide)) u91 91),Xbz,Xbz⟩,⟨XbA,(R (R (zp false [3,18,63] [] 0 0 (by decide)) u64 64) u128 128),XbA,XbA⟩⟩,⟨⟨XtE,(zp true [19,28] [32] 0 1 (by decide)),(R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u128 128),XtE⟩,⟨XlO,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),XlO,XlO⟩,⟨XbB,XtF,XbB,XbB⟩,⟨(R XbC u28 28),(zp false [5,17,53] [] 0 0 (by decide)),(R XbC u28 28),(R XbC u28 28)⟩⟩,⟨⟨(R XlP u78 78),(zp true [28,61] [32] 0 1 (by decide)),(R XlP u78 78),(R XlP u78 78)⟩,⟨(R u113 XlQ 113),XtG,(R u113 XlQ 113),(R u113 XlQ 113)⟩,⟨(R u113 XbD 113),(zp true [41,55,59] [] 0 0 (by decide)),(R u113 XbD 113),(R u113 XbD 113)⟩,⟨XlR,(R (R (R XtH u30 30) u64 64) u128 128),XlR,XlR⟩⟩,⟨⟨XbE,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),XbE,XbE⟩,⟨XbF,(zp true [21,47,62] [] 0 0 (by decide)),XbF,XbF⟩,⟨XbG,(R (zp false [18,29] [40] 1 0 (by decide)) u30 30),XbG,XbG⟩,⟨XlS,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),XlS,XlS⟩⟩⟩,⟨⟨⟨XlT,(R (R (zp true [22] [16,32] 0 1 (by decide)) u23 23) u87 87),(zp false [18,24,51] [] 0 0 (by decide)),XlT⟩,⟨(R u8 XlU 8),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R u8 XlU 8),(R u8 XlU 8)⟩,⟨XlV,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u91 91) u102 102),XlV,XlV⟩,⟨(R XbH u128 128),(R (zp false [3,29,39] [] 0 0 (by decide)) u30 30),(R XbH u128 128),(R XbH u128 128)⟩⟩,⟨⟨(R u8 XtI 8),(zp true [21,47] [32] 0 1 (by decide)),(R (R XtJ u64 64) u128 128),(R u8 XtI 8)⟩,⟨XbI,XtK,XbI,XbI⟩,⟨XlW,(zp true [31,38,59] [] 0 0 (by decide)),XlW,XlW⟩,⟨XlX,(R XtL u30 30),XlX,XlX⟩⟩,⟨⟨XlY,(zp true [35,62] [32] 0 1 (by decide)),XlY,XlY⟩,⟨XlZ,(zp true [19,41,62] [] 0 0 (by decide)),XlZ,XlZ⟩,⟨XbJ,XtM,XbJ,XbJ⟩,⟨Xma,(R (R (R XtN u16 16) u64 64) u128 128),Xma,Xma⟩⟩,⟨⟨(R u92 XbK 92),(R (R (R (zp true [13,22,41] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R u92 XbK 92),(R u92 XbK 92)⟩,⟨XbL,(R (R (R (zp true [22,28,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),XbL,XbL⟩,⟨Xmb,(R (R (R XtO u30 30) u64 64) u128 128),Xmb,Xmb⟩,⟨XbM,(R XtP u16 16),XbM,XbM⟩⟩⟩,⟨⟨⟨(R u76 XtQ 76),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),XtR,(R u76 XtQ 76)⟩,⟨(R u26 XbN 26),(zp true [14,19,62] [] 0 0 (by decide)),(R u26 XbN 26),(R u26 XbN 26)⟩,⟨Xmc,(R (zp true [26,59,62] [] 0 0 (by decide)) u91 91),Xmc,Xmc⟩,⟨(R u26 XbO 26),(zp false [5,6,17] [] 0 0 (by decide)),(R u26 XbO 26),(R u26 XbO 26)⟩⟩,⟨⟨(R (R Xmd u78 78) u90 90),(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [30,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R Xmd u78 78) u90 90)⟩,⟨XbP,XtS,XbP,XbP⟩,⟨(R u109 XbQ 109),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R u109 XbQ 109),(R u109 XbQ 109)⟩,⟨Xme,(R (R (R XtT u30 30) u64 64) u128 128),Xme,Xme⟩⟩,⟨⟨(R u113 Xmf 113),(zp true [47,61] [32] 0 1 (by decide)),(R u113 Xmf 113),(R u113 Xmf 113)⟩,⟨Xmg,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u23 23) u87 87),Xmg,Xmg⟩,⟨XbR,XtU,XbR,XbR⟩,⟨Xmh,(R XtV u30 30),Xmh,Xmh⟩⟩,⟨⟨(R XbS u87 87),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R XbS u87 87),(R XbS u87 87)⟩,⟨XbT,(R (R XtW u23 23) u87 87),XbT,XbT⟩,⟨(R XbU u102 102),(zp false [3,5,20] [] 0 0 (by decide)),(R XbU u102 102),(R XbU u102 102)⟩,⟨XbV,(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),XbV,XbV⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 55 0 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨XbW,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),XbW,XbW⟩,⟨(R Xmi u72 72),(R (R XtY u23 23) u87 87),(R Xmi u72 72),(R Xmi u72 72)⟩,⟨Xmj,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Xmj,Xmj⟩⟩,⟨⟨(R u8 XtZ 8),(zp true [14,41] [32] 0 1 (by decide)),(R (R (R Xua u30 30) u64 64) u128 128),(R u8 XtZ 8)⟩,⟨(R u92 (R u76 XbX 76) 92),(R (zp true [14,26,28] [] 0 0 (by decide)) u91 91),(R u92 (R u76 XbX 76) 92),(R u92 (R u76 XbX 76) 92)⟩,⟨Xmk,Xub,Xmk,Xmk⟩,⟨Xml,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Xml,Xml⟩⟩,⟨⟨(R u92 (R u76 Xmm 76) 92),(zp true [28,31] [16] 1 0 (by decide)),(R (R (zp false [54,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R u92 (R u76 Xmm 76) 92)⟩,⟨XbY,(R (R Xuc u23 23) u87 87),XbY,XbY⟩,⟨XbZ,(R (zp true [37,47,61] [] 0 0 (by decide)) u102 102),XbZ,XbZ⟩,⟨Xmn,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30),Xmn,Xmn⟩⟩,⟨⟨(R (R Xca u87 87) u91 91),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R (R Xca u87 87) u91 91),(R (R Xca u87 87) u91 91)⟩,⟨Xmo,Xud,Xmo,Xmo⟩,⟨Xcb,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Xcb,Xcb⟩,⟨Xaa,(R Xue u16 16),Xaa,Xaa⟩⟩⟩,⟨⟨⟨Xmp,Xuf,(R (R (zp false [17,33,63] [] 0 0 (by decide)) u64 64) u128 128),Xmp⟩,⟨Xcc,(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),Xcc,Xcc⟩,⟨Xmq,(R (zp true [26,31,41] [] 0 0 (by decide)) u91 91),Xmq,Xmq⟩,⟨(R Xmr u64 64),(R (R (zp false [3,20,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xmr u64 64),(R Xmr u64 64)⟩⟩,⟨⟨(R (R Xms u72 72) u87 87),(zp true [19,55] [32] 0 0 (by decide)),(R (R Xug u64 64) u128 128),(R (R Xms u72 72) u87 87)⟩,⟨Xmt,(zp true [14,28,55] [] 0 0 (by decide)),Xmt,Xmt⟩,⟨Xcd,(zp true [31,35,59] [] 0 0 (by decide)),Xcd,Xcd⟩,⟨(R u92 Xce 92),(R (zp false [5,18,29] [] 0 0 (by decide)) u30 30),(R u92 Xce 92),(R u92 Xce 92)⟩⟩,⟨⟨(R (R Xcf u16 16) u30 30),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R (R Xcf u16 16) u30 30),(R (R Xcf u16 16) u30 30)⟩,⟨Xmu,Xuh,Xmu,Xmu⟩,⟨Xcg,(zp true [41,61,62] [] 0 0 (by decide)),Xcg,Xcg⟩,⟨Xmv,(R (R (zp false [6,33,63] [] 0 0 (by decide)) u64 64) u128 128),Xmv,Xmv⟩⟩,⟨⟨(R u92 Xch 92),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R u92 Xch 92),(R u92 Xch 92)⟩,⟨Xmw,(R (R (R (zp true [22,26,31] [] 0 0 (by decide)) u23 23) u87 87) u91 91),Xmw,Xmw⟩,⟨Xci,Xui,Xci,Xci⟩,⟨Xmx,(R Xuj u16 16),Xmx,Xmx⟩⟩⟩,⟨⟨⟨Xmy,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(zp false [18,30,51] [] 0 0 (by decide)),Xmy⟩,⟨(R Xcj u23 23),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R Xcj u23 23),(R Xcj u23 23)⟩,⟨Xck,(R (zp true [26,38,61] [] 0 0 (by decide)) u91 91),Xck,Xck⟩,⟨Xmz,(zp false [3,30,51] [] 0 0 (by decide)),Xmz,Xmz⟩⟩,⟨⟨(R (R u8 Xuk 8) u16 16),(R (R (R (zp true [22,26] [16] 1 0 (by decide)) u23 23) u87 87) u91 91),(R (zp false [29,30,51] [] 0 0 (by decide)) u30 30),(R (R u8 Xuk 8) u16 16)⟩,⟨(R Xcl u78 78),(zp true [14,35,61] [] 0 0 (by decide)),(R Xcl u78 78),(R Xcl u78 78)⟩,⟨XmA,Xul,XmA,XmA⟩,⟨Xcm,(zp false [5,23,51] [] 0 0 (by decide)),Xcm,Xcm⟩⟩,⟨⟨Xcn,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),Xcn,Xcn⟩,⟨XmB,(zp true [19,55,61] [] 0 0 (by decide)),XmB,XmB⟩,⟨XmC,(zp false [5,9] [40] 1 0 (by decide)),XmC,XmC⟩,⟨Xco,(R (R Xum u64 64) u128 128),Xco,Xco⟩⟩,⟨⟨(R u92 Xcp 92),(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R u92 Xcp 92),(R u92 Xcp 92)⟩,⟨Xcq,(R (R Xun u23 23) u87 87),Xcq,Xcq⟩,⟨XmD,(R (R (zp false [30,63] [46] 0 1 (by decide)) u64 64) u128 128),XmD,XmD⟩,⟨XmE,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),XmE,XmE⟩⟩⟩,⟨⟨⟨XmF,(R (zp true [13,55] [16] 0 0 (by decide)) u78 78),(zp false [20,30,33] [] 0 0 (by decide)),XmF⟩,⟨(R Xcr u90 90),(zp true [14,21,35] [] 0 0 (by decide)),(R Xcr u90 90),(R Xcr u90 90)⟩,⟨Xcs,Xuo,Xcs,Xcs⟩,⟨Xct,(zp false [5,6,53] [] 0 0 (by decide)),Xct,Xct⟩⟩,⟨⟨(R u107 (R u76 XmG 76) 107),(R (R (zp true [22,61] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [30,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R u107 (R u76 XmG 76) 107)⟩,⟨Xcu,Xup,Xcu,Xcu⟩,⟨(R XmH u64 64),Xuq,(R XmH u64 64),(R XmH u64 64)⟩,⟨Xcv,(zp false [5,33,39] [] 0 0 (by decide)),Xcv,Xcv⟩⟩,⟨⟨XmI,(zp true [55,62] [32] 0 1 (by decide)),XmI,XmI⟩,⟨Xcw,(R (zp true [21,26,38] [] 0 0 (by decide)) u91 91),Xcw,Xcw⟩,⟨XmJ,(R (R Xur u64 64) u128 128),XmJ,XmJ⟩,⟨Xcx,(R (zp false [9,29,33] [] 0 0 (by decide)) u30 30),Xcx,Xcx⟩⟩,⟨⟨Xcy,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Xcy,Xcy⟩,⟨Xcz,(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u23 23) u87 87) u102 102),Xcz,Xcz⟩,⟨(R XcA u102 102),(zp false [3,5,53] [] 0 0 (by decide)),(R XcA u102 102),(R XcA u102 102)⟩,⟨XcB,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),XcB,XcB⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨XmK,Xus,Xut,XmK⟩,⟨XcC,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),XcC,XcC⟩,⟨XcD,(R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87),XcD,XcD⟩,⟨XmL,(zp false [3,6,30] [] 0 0 (by decide)),XmL,XmL⟩⟩,⟨⟨XmM,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(zp false [20,51,53] [] 0 0 (by decide)),XmM⟩,⟨(R u26 XcE 26),(R (R (R (zp true [14,22,26] [] 0 0 (by decide)) u23 23) u87 87) u91 91),(R u26 XcE 26),(R u26 XcE 26)⟩,⟨XcF,Xuu,XcF,XcF⟩,⟨XcG,Xuv,XcG,XcG⟩⟩,⟨⟨(R u92 (R u76 XmN 76) 92),(R (zp true [26,31] [32] 0 1 (by decide)) u91 91),(R (R (zp false [33,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u92 (R u76 XmN 76) 92)⟩,⟨(R XcH u91 91),Xuw,(R XcH u91 91),(R XcH u91 91)⟩,⟨XmO,(zp true [35,47,62] [] 0 0 (by decide)),XmO,XmO⟩,⟨XmP,(R (R (zp false [5,39,63] [] 0 0 (by decide)) u64 64) u128 128),XmP,XmP⟩⟩,⟨⟨XcI,(R (R (R (zp true [13,14,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XcI,XcI⟩,⟨XmQ,(R (zp true [21,26,62] [] 0 0 (by decide)) u91 91),XmQ,XmQ⟩,⟨XmR,(zp false [9,53] [40] 1 0 (by decide)),XmR,XmR⟩,⟨XcJ,(R (R (R Xux u30 30) u64 64) u128 128),XcJ,XcJ⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,Xuz,(zp false [17,24,53] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨XcK,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),XcK,XcK⟩,⟨(R u109 XcL 109),(R (R XuA u23 23) u87 87),(R u109 XcL 109),(R u109 XcL 109)⟩,⟨(R XmS u87 87),(zp false [3,17,30] [] 0 0 (by decide)),(R XmS u87 87),(R XmS u87 87)⟩⟩,⟨⟨XuB,(zp true [14,61] [32] 0 1 (by decide)),(R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u128 128),XuB⟩,⟨(R XcM u30 30),(R (zp true [14,26,47] [] 0 0 (by decide)) u91 91),(R XcM u30 30),(R XcM u30 30)⟩,⟨XcN,XuC,XcN,XcN⟩,⟨XcO,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),XcO,XcO⟩⟩,⟨⟨XmT,(zp true [28,47] [16] 1 0 (by decide)),XmT,XmT⟩,⟨(R u92 XcP 92),(R (R (zp true [19,26,37] [] 0 0 (by decide)) u91 91) u102 102),(R u92 XcP 92),(R u92 XcP 92)⟩,⟨XcQ,(zp true [38,41,61] [] 0 0 (by decide)),XcQ,XcQ⟩,⟨XcR,(R (zp false [6,23,29] [] 0 0 (by decide)) u30 30),XcR,XcR⟩⟩,⟨⟨XcS,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),XcS,XcS⟩,⟨(R XmU u102 102),(zp true [21,38,47] [] 0 0 (by decide)),(R XmU u102 102),(R XmU u102 102)⟩,⟨XcT,(R (zp false [17,29] [46] 0 1 (by decide)) u30 30),XcT,XcT⟩,⟨XcU,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),XcU,XcU⟩⟩⟩,⟨⟨⟨XmV,XuD,(R (R XuE u64 64) u128 128),XmV⟩,⟨XcV,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),XcV,XcV⟩,⟨XcW,(R (R (zp true [26,35,37] [] 0 0 (by decide)) u91 91) u102 102),XcW,XcW⟩,⟨XcX,(R (R XuF u64 64) u128 128),XcX,XcX⟩⟩,⟨⟨(R u8 XuG 8),(R (zp true [21,26] [32] 0 1 (by decide)) u91 91),(R XuH u30 30),(R u8 XuG 8)⟩,⟨XcY,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),XcY,XcY⟩,⟨XcZ,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),XcZ,XcZ⟩,⟨(R Xda u128 128),(R XuI u30 30),(R Xda u128 128),(R Xda u128 128)⟩⟩,⟨⟨(R XmW u16 16),(zp true [31,61] [32] 0 1 (by decide)),(R XmW u16 16),(R XmW u16 16)⟩,⟨XmX,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),XmX,XmX⟩,⟨Xdb,(zp true [47,61,62] [] 0 0 (by decide)),Xdb,Xdb⟩,⟨Xdc,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Xdc,Xdc⟩⟩,⟨⟨Xdd,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Xdd,Xdd⟩,⟨XmY,(R (R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u87 87) u91 91),XmY,XmY⟩,⟨Xde,(zp false [24,51] [46] 0 1 (by decide)),Xde,Xde⟩,⟨XmZ,(R XuJ u16 16),XmZ,XmZ⟩⟩⟩,⟨⟨⟨XuK,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R XuL u30 30),XuK⟩,⟨(R (R Xdf u72 72) u87 87),(zp true [14,19,35] [] 0 0 (by decide)),(R (R Xdf u72 72) u87 87),(R (R Xdf u72 72) u87 87)⟩,⟨Xdg,(R (zp true [26,41,61] [] 0 0 (by decide)) u91 91),Xdg,Xdg⟩,⟨Xdh,(R (R XuM u64 64) u128 128),Xdh,Xdh⟩⟩,⟨⟨Xna,(R (R (zp true [22,31] [16] 1 0 (by decide)) u23 23) u87 87),(R (zp false [29,39,51] [] 0 0 (by decide)) u30 30),Xna⟩,⟨Xad,(R (zp true [14,37,61] [] 0 0 (by decide)) u102 102),Xad,Xad⟩,⟨Xdi,(zp true [31,47,61] [] 0 0 (by decide)),Xdi,Xdi⟩,⟨Xnb,(zp false [5,24,30] [] 0 0 (by decide)),Xnb,Xnb⟩⟩,⟨⟨Xdj,(zp true [41,47] [32] 0 1 (by decide)),Xdj,Xdj⟩,⟨Xnc,(R (R (zp true [21,22,35] [] 0 0 (by decide)) u23 23) u87 87),Xnc,Xnc⟩,⟨Xdk,XuN,Xdk,Xdk⟩,⟨Xdl,XuO,Xdl,Xdl⟩⟩,⟨⟨(R Xdm u23 23),(R (R (zp true [13,26,38] [] 0 0 (by decide)) u78 78) u91 91),(R Xdm u23 23),(R Xdm u23 23)⟩,⟨Xdn,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u23 23) u87 87),Xdn,Xdn⟩,⟨Xdo,(zp false [53,57] [40] 1 0 (by decide)),Xdo,Xdo⟩,⟨Xnd,(R (R (R (R XuP u16 16) u30 30) u64 64) u128 128),Xnd,Xnd⟩⟩⟩⟩,⟨⟨⟨⟨Xne,XuQ,(zp false [17,20,23] [] 0 0 (by decide)),Xne⟩,⟨Xdp,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Xdp,Xdp⟩,⟨Xdq,(R (R XuR u23 23) u87 87),Xdq,Xdq⟩,⟨Xdr,(zp false [3,9,30] [] 0 0 (by decide)),Xdr,Xdr⟩⟩,⟨⟨Xnf,(R (zp true [14,26] [16] 1 0 (by decide)) u91 91),(zp false [23,24,30] [] 0 0 (by decide)),Xnf⟩,⟨Xds,(R (R (R (zp true [14,22,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),Xds,Xds⟩,⟨(R u107 (R u76 Xdt 76) 107),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R u107 (R u76 Xdt 76) 107),(R u107 (R u76 Xdt 76) 107)⟩,⟨(R Xdu u90 90),XuS,(R Xdu u90 90),(R Xdu u90 90)⟩⟩,⟨⟨(R u76 XuT 76),(R (zp true [26,41] [32] 0 1 (by decide)) u91 91),(R (R (zp false [39,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u76 XuT 76)⟩,⟨(R (R (R Xng u16 16) u28 28) u30 30),XuU,(R (R (R Xng u16 16) u28 28) u30 30),(R (R (R Xng u16 16) u28 28) u30 30)⟩,⟨(R Xdv u128 128),(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),(R Xdv u128 128),(R Xdv u128 128)⟩,⟨(R Xdw u64 64),(R (R XuV u64 64) u128 128),(R Xdw u64 64),(R Xdw u64 64)⟩⟩,⟨⟨(R Xdx u90 90),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R Xdx u90 90),(R Xdx u90 90)⟩,⟨Xdy,(zp true [21,28,41] [] 0 0 (by decide)),Xdy,Xdy⟩,⟨Xnh,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Xnh,Xnh⟩,⟨Xdz,(R (R XuW u64 64) u128 128),Xdz,Xdz⟩⟩⟩,⟨⟨⟨Xni,XuX,(R XuY u30 30),Xni⟩,⟨Xnj,(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u102 102),Xnj,Xnj⟩,⟨XdA,(R (zp true [26,28,38] [] 0 0 (by decide)) u91 91),XdA,XdA⟩,⟨XdB,(zp false [3,18,24] [] 0 0 (by decide)),XdB,XdB⟩⟩,⟨⟨(R (R (R Xnk u72 72) u78 78) u102 102),(R (R (zp true [19,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (R XuZ u64 64) u128 128),(R (R (R Xnk u72 72) u78 78) u102 102)⟩,⟨XdC,(R (zp true [14,26,62] [] 0 0 (by decide)) u91 91),XdC,XdC⟩,⟨XdD,Xva,XdD,XdD⟩,⟨(R Xnl u64 64),(zp false [5,17,24] [] 0 0 (by decide)),(R Xnl u64 64),(R Xnl u64 64)⟩⟩,⟨⟨XdE,(zp true [28,59] [16] 1 0 (by decide)),XdE,XdE⟩,⟨(R XdF u128 128),(zp true [19,28,31] [] 0 0 (by decide)),(R XdF u128 128),(R XdF u128 128)⟩,⟨Xnm,(zp true [41,47,59] [] 0 0 (by decide)),Xnm,Xnm⟩,⟨Xnn,(R (R (zp false [6,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xnn,Xnn⟩⟩,⟨⟨XdG,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),XdG,XdG⟩,⟨XdH,(zp true [21,41,55] [] 0 0 (by decide)),XdH,XdH⟩,⟨Xno,(R (R Xvb u64 64) u128 128),Xno,Xno⟩,⟨Xnp,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Xnp,Xnp⟩⟩⟩,⟨⟨⟨Xvc,(zb 62 3 (by decide)),Xvd,Xvc⟩,⟨XdI,(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),XdI,XdI⟩,⟨XdJ,(R (R (zp true [26,37,38] [] 0 0 (by decide)) u91 91) u102 102),XdJ,XdJ⟩,⟨Xnq,(R (R (zp false [3,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xnq,Xnq⟩⟩,⟨⟨(R u8 Xve 8),(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),(R (R Xvf u64 64) u128 128),(R u8 Xve 8)⟩,⟨XdK,(zp true [14,31,55] [] 0 0 (by decide)),XdK,XdK⟩,⟨Xnr,(zp true [31,38,41] [] 0 0 (by decide)),Xnr,Xnr⟩,⟨Xns,Xvg,Xns,Xns⟩⟩,⟨⟨Xnt,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Xnt,Xnt⟩,⟨(R XdL u102 102),Xvh,(R XdL u102 102),(R XdL u102 102)⟩,⟨XdM,Xvi,XdM,XdM⟩,⟨XdN,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),XdN,XdN⟩⟩,⟨⟨(R u92 XdO 92),(R (R (R (zp true [13,22,35] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R u92 XdO 92),(R u92 XdO 92)⟩,⟨Xnu,(R (R (R (zp true [22,26,62] [] 0 0 (by decide)) u23 23) u87 87) u91 91),Xnu,Xnu⟩,⟨XdP,(R (zp false [29,39] [40] 1 0 (by decide)) u30 30),XdP,XdP⟩,⟨Xnv,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Xnv,Xnv⟩⟩⟩,⟨⟨⟨(R u76 Xvj 76),(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),Xvk,(R u76 Xvj 76)⟩,⟨(R (R XdQ u72 72) u87 87),(zp true [14,19,55] [] 0 0 (by decide)),(R (R XdQ u72 72) u87 87),(R (R XdQ u72 72) u87 87)⟩,⟨Xnw,(R (zp true [26,47,61] [] 0 0 (by decide)) u91 91),Xnw,Xnw⟩,⟨(R u26 Xnx 26),(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u26 Xnx 26),(R u26 Xnx 26)⟩⟩,⟨⟨(R u26 Xny 26),(R (R (zp true [22,38] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R Xvl u30 30) u64 64) u128 128),(R u26 Xny 26)⟩,⟨XdR,(zp true [14,38,59] [] 0 0 (by decide)),XdR,XdR⟩,⟨(R u45 XdS 45),Xvm,(R u45 XdS 45),(R u45 XdS 45)⟩,⟨(R (R XdT u30 30) u64 64),(R (zp false [5,29,39] [] 0 0 (by decide)) u30 30),(R (R XdT u30 30) u64 64),(R (R XdT u30 30) u64 64)⟩⟩,⟨⟨(R u49 Xnz 49),(zp true [41,62] [32] 0 1 (by decide)),(R u49 Xnz 49),(R u49 Xnz 49)⟩,⟨XnA,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u23 23) u87 87),XnA,XnA⟩,⟨XdU,Xvn,XdU,XdU⟩,⟨XdV,(zp false [9,23,33] [] 0 0 (by decide)),XdV,XdV⟩⟩,⟨⟨XdW,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u91 91),XdW,XdW⟩,⟨XdX,(R (R Xvo u23 23) u87 87),XdX,XdX⟩,⟨XdY,(zp false [3,5,6] [] 0 0 (by decide)),XdY,XdY⟩,⟨XdZ,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),XdZ,XdZ⟩⟩⟩⟩,⟨⟨⟨⟨XnB,Xvp,(R (R Xvq u64 64) u128 128),XnB⟩,⟨XnC,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),XnC,XnC⟩,⟨(R (R Xea u72 72) u102 102),(R (R Xvr u23 23) u87 87),(R (R Xea u72 72) u102 102),(R (R Xea u72 72) u102 102)⟩,⟨Xeb,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Xeb,Xeb⟩⟩,⟨⟨(R u8 Xvs 8),(zp true [14,35] [32] 0 1 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u30 30),(R u8 Xvs 8)⟩,⟨(R XnD u28 28),(R (R Xvt u23 23) u87 87),(R XnD u28 28),(R XnD u28 28)⟩,⟨Xec,(zp true [28,38,59] [] 0 0 (by decide)),Xec,Xec⟩,⟨Xed,(R Xvu u16 16),Xed,Xed⟩⟩,⟨⟨(R u92 (R u76 Xvv 76) 92),(R (zp true [26,61] [32] 0 1 (by decide)) u91 91),(R (R Xvw u64 64) u128 128),(R u92 (R u76 Xvv 76) 92)⟩,⟨(R (R (R XnE u16 16) u28 28) u64 64),(R (R (R (zp true [19,22,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R (R (R XnE u16 16) u28 28) u64 64),(R (R (R XnE u16 16) u28 28) u64 64)⟩,⟨Xee,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Xee,Xee⟩,⟨XnF,(R (R (zp false [6,9,63] [] 0 0 (by decide)) u64 64) u128 128),XnF,XnF⟩⟩,⟨⟨(R Xef u23 23),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R Xef u23 23),(R Xef u23 23)⟩,⟨Xeg,(zp true [21,35,38] [] 0 0 (by decide)),Xeg,Xeg⟩,⟨XnG,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),XnG,XnG⟩,⟨Xeh,(R (R Xvx u64 64) u128 128),Xeh,Xeh⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,Xvz,(zp false [17,30,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨XnH,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),XnH,XnH⟩,⟨XnI,(R (zp true [26,31,35] [] 0 0 (by decide)) u91 91),XnI,XnI⟩,⟨Xei,(zp false [3,20,23] [] 0 0 (by decide)),Xei,Xei⟩⟩,⟨⟨(R u8 XvA 8),(zp true [19,35] [32] 0 1 (by decide)),XvB,(R u8 XvA 8)⟩,⟨Xej,(zp true [14,28,38] [] 0 0 (by decide)),Xej,Xej⟩,⟨Xek,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Xek,Xek⟩,⟨(R (R Xel u28 28) u64 64),(R (R XvC u64 64) u128 128),(R (R Xel u28 28) u64 64),(R (R Xel u28 28) u64 64)⟩⟩,⟨⟨(R (R XnJ u16 16) u30 30),(zp true [28,62] [32] 0 1 (by decide)),(R (R XnJ u16 16) u30 30),(R (R XnJ u16 16) u30 30)⟩,⟨(R u113 XnK 113),XvD,(R u113 XnK 113),(R u113 XnK 113)⟩,⟨Xem,(zp true [41,55,61] [] 0 0 (by decide)),Xem,Xem⟩,⟨XnL,(zp false [6,30,54] [] 0 0 (by decide)),XnL,XnL⟩⟩,⟨⟨Xen,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Xen,Xen⟩,⟨XnM,XvE,XnM,XnM⟩,⟨Xeo,(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),Xeo,Xeo⟩,⟨XnN,(R (R XvF u16 16) u30 30),XnN,XnN⟩⟩⟩,⟨⟨⟨XnO,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R (R XvG u64 64) u128 128),XnO⟩,⟨Xep,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Xep,Xep⟩,⟨XnP,(R (R (zp true [26,37,62] [] 0 0 (by decide)) u91 91) u102 102),XnP,XnP⟩,⟨XnQ,(R (zp false [3,29,51] [] 0 0 (by decide)) u30 30),XnQ,XnQ⟩⟩,⟨⟨(R u8 XvH 8),(zp true [21,59] [32] 0 1 (by decide)),(R (R XvI u64 64) u128 128),(R u8 XvH 8)⟩,⟨Xeq,(zp true [14,35,41] [] 0 0 (by decide)),Xeq,Xeq⟩,⟨XnR,(zp true [31,38,61] [] 0 0 (by decide)),XnR,XnR⟩,⟨Xer,(zp false [5,23,30] [] 0 0 (by decide)),Xer,Xer⟩⟩,⟨⟨XnS,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),XnS,XnS⟩,⟨Xes,XvJ,Xes,Xes⟩,⟨Xet,XvK,Xet,Xet⟩,⟨XnT,(R XvL u30 30),XnT,XnT⟩⟩,⟨⟨(R u92 Xeu 92),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R u92 Xeu 92),(R u92 Xeu 92)⟩,⟨XnU,(R (R XvM u23 23) u87 87),XnU,XnU⟩,⟨Xev,(R (R (R XvN u30 30) u64 64) u128 128),Xev,Xev⟩,⟨XnV,(R (R (R XvO u16 16) u64 64) u128 128),XnV,XnV⟩⟩⟩,⟨⟨⟨(R u76 XnW 76),(R (zp true [13,47] [16] 0 0 (by decide)) u78 78),(R (R XvP u64 64) u128 128),(R u76 XnW 76)⟩,⟨(R (R Xew u90 90) u91 91),(R (R (zp true [14,21,22] [] 0 0 (by decide)) u23 23) u87 87),(R (R Xew u90 90) u91 91),(R (R Xew u90 90) u91 91)⟩,⟨Xex,(R (zp true [26,61,62] [] 0 0 (by decide)) u91 91),Xex,Xex⟩,⟨(R u26 XnX 26),(zp false [5,6,20] [] 0 0 (by decide)),(R u26 XnX 26),(R u26 XnX 26)⟩⟩,⟨⟨XvQ,(R (R (zp true [22,55] [32] 0 1 (by decide)) u23 23) u87 87),(zp false [30,39,57] [] 0 0 (by decide)),XvQ⟩,⟨Xey,(zp true [14,41,59] [] 0 0 (by decide)),Xey,Xey⟩,⟨(R u109 Xez 109),(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),(R u109 Xez 109),(R u109 Xez 109)⟩,⟨XeA,(zp false [5,30,39] [] 0 0 (by decide)),XeA,XeA⟩⟩,⟨⟨(R u113 XnY 113),(zp true [47,62] [32] 0 1 (by decide)),(R u113 XnY 113),(R u113 XnY 113)⟩,⟨XeB,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u23 23) u87 87),XeB,XeB⟩,⟨XeC,(zp false [5,57] [40] 1 0 (by decide)),XeC,XeC⟩,⟨XeD,(zp false [9,24,30] [] 0 0 (by decide)),XeD,XeD⟩⟩,⟨⟨(R XeE u87 87),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R XeE u87 87),(R XeE u87 87)⟩,⟨(R u8 XnZ 8),(R (R (zp true [22,35,59] [] 0 0 (by decide)) u23 23) u87 87),(R u8 XnZ 8),(R u8 XnZ 8)⟩,⟨Xoa,(zp false [3,5,23] [] 0 0 (by decide)),Xoa,Xoa⟩,⟨XeF,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),XeF,XeF⟩⟩⟩⟩,⟨⟨⟨⟨Xob,XvR,(R (R XvS u64 64) u128 128),Xob⟩,⟨XeG,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),XeG,XeG⟩,⟨(R (R XeH u72 72) u102 102),(R (R (zp true [22,55,59] [] 0 0 (by decide)) u23 23) u87 87),(R (R XeH u72 72) u102 102),(R (R XeH u72 72) u102 102)⟩,⟨(R XeI u87 87),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R XeI u87 87),(R XeI u87 87)⟩⟩,⟨⟨(R u8 XvT 8),(zp true [14,47] [32] 0 1 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),(R u8 XvT 8)⟩,⟨(R u92 (R u76 XeJ 76) 92),(R (zp true [14,26,31] [] 0 0 (by decide)) u91 91),(R u92 (R u76 XeJ 76) 92),(R u92 (R u76 XeJ 76) 92)⟩,⟨Xoc,(zp true [28,41,61] [] 0 0 (by decide)),Xoc,Xoc⟩,⟨Xod,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Xod,Xod⟩⟩,⟨⟨(R u76 XeK 76),(zp true [28,31] [32] 0 1 (by decide)),(R u76 XeK 76),(R u76 XeK 76)⟩,⟨Xoe,(R (R XvU u23 23) u87 87),Xoe,Xoe⟩,⟨XeL,(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),XeL,XeL⟩,⟨(R XeM u128 128),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R XeM u128 128),(R XeM u128 128)⟩⟩,⟨⟨(R XeN u87 87),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R XeN u87 87),(R XeN u87 87)⟩,⟨Xof,(zp true [21,35,62] [] 0 0 (by decide)),Xof,Xof⟩,⟨Xog,(R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u128 128),Xog,Xog⟩,⟨XeO,(R XvV u16 16),XeO,XeO⟩⟩⟩,⟨⟨⟨Xoh,XvW,(zp false [17,39,57] [] 0 0 (by decide)),Xoh⟩,⟨XeP,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),XeP,XeP⟩,⟨XeQ,(R (zp true [26,31,47] [] 0 0 (by decide)) u91 91),XeQ,XeQ⟩,⟨XeR,(R (zp false [3,23,29] [] 0 0 (by decide)) u30 30),XeR,XeR⟩⟩,⟨⟨(R XvX u72 72),(zp true [19,62] [32] 0 1 (by decide)),(R XvY u30 30),(R XvX u72 72)⟩,⟨Xoi,(zp true [14,28,59] [] 0 0 (by decide)),Xoi,Xoi⟩,⟨Xoj,(zp true [31,35,61] [] 0 0 (by decide)),Xoj,Xoj⟩,⟨(R u92 XeS 92),(zp false [5,18,53] [] 0 0 (by decide)),(R u92 XeS 92),(R u92 XeS 92)⟩⟩,⟨⟨(R (R XeT u16 16) u30 30),(zp true [31,41] [32] 0 1 (by decide)),(R (R XeT u16 16) u30 30),(R (R XeT u16 16) u30 30)⟩,⟨Xok,XvZ,Xok,Xok⟩,⟨Xol,(zp true [47,55,61] [] 0 0 (by decide)),Xol,Xol⟩,⟨Xom,(zp false [6,39,53] [] 0 0 (by decide)),Xom,Xom⟩⟩,⟨⟨XeU,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),XeU,XeU⟩,⟨XeV,(R (R (R (zp true [22,26,35] [] 0 0 (by decide)) u23 23) u87 87) u91 91),XeV,XeV⟩,⟨XeW,(R (R Xwa u64 64) u128 128),XeW,XeW⟩,⟨Xon,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Xon,Xon⟩⟩⟩,⟨⟨⟨Xoo,(R (R (R (zp true [13,22] [16] 1 0 (by decide)) u23 23) u78 78) u87 87),(R (R (zp false [18,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xoo⟩,⟨XeX,(R (R Xwb u23 23) u87 87),XeX,XeX⟩,⟨(R u43 Xop 43),(R (zp true [26,38,62] [] 0 0 (by decide)) u91 91),(R u43 Xop 43),(R u43 Xop 43)⟩,⟨Xoq,(zp false [3,30,53] [] 0 0 (by decide)),Xoq,Xoq⟩⟩,⟨⟨(R (R u8 Xwc 8) u16 16),(R (R (R (zp true [22,26] [32] 0 0 (by decide)) u23 23) u87 87) u91 91),(R (R (R Xwd u30 30) u64 64) u128 128),(R (R u8 Xwc 8) u16 16)⟩,⟨(R (R XeY u78 78) u90 90),(zp true [14,35,62] [] 0 0 (by decide)),(R (R XeY u78 78) u90 90),(R (R XeY u78 78) u90 90)⟩,⟨Xor,Xwe,Xor,Xor⟩,⟨XeZ,(zp false [5,23,53] [] 0 0 (by decide)),XeZ,XeZ⟩⟩,⟨⟨Xfa,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Xfa,Xfa⟩,⟨Xfb,Xwf,Xfb,Xfb⟩,⟨Xfc,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),Xfc,Xfc⟩,⟨Xfd,(R (zp false [9,18,29] [] 0 0 (by decide)) u30 30),Xfd,Xfd⟩⟩,⟨⟨Xfe,(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xfe,Xfe⟩,⟨Xff,(R (R Xwg u23 23) u87 87),Xff,Xff⟩,⟨Xos,(zp false [33,57] [40] 1 0 (by decide)),Xos,Xos⟩,⟨Xot,(R (R (R Xwh u16 16) u64 64) u128 128),Xot,Xot⟩⟩⟩,⟨⟨⟨Xou,(R (zp true [13,55] [32] 0 0 (by decide)) u78 78),(zp false [20,30,51] [] 0 0 (by decide)),Xou⟩,⟨(R Xfg u91 91),(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),(R Xfg u91 91),(R Xfg u91 91)⟩,⟨Xov,(zp true [28,31,59] [] 0 0 (by decide)),Xov,Xov⟩,⟨Xfh,(R (R (zp false [5,6,63] [] 0 0 (by decide)) u64 64) u128 128),Xfh,Xfh⟩⟩,⟨⟨(R u107 (R u76 Xow 76) 107),(R (R (zp true [22,62] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [30,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u107 (R u76 Xow 76) 107)⟩,⟨Xfi,(zp true [14,47,61] [] 0 0 (by decide)),Xfi,Xfi⟩,⟨(R Xfj u16 16),Xwi,(R Xfj u16 16),(R Xfj u16 16)⟩,⟨(R Xfk u128 128),(zp false [5,33,53] [] 0 0 (by decide)),(R Xfk u128 128),(R Xfk u128 128)⟩⟩,⟨⟨(R u26 Xfl 26),(zp true [59,61] [32] 0 1 (by decide)),(R u26 Xfl 26),(R u26 Xfl 26)⟩,⟨Xox,(R (zp true [21,26,41] [] 0 0 (by decide)) u91 91),Xox,Xox⟩,⟨Xfm,(R (zp false [6,29] [40] 1 0 (by decide)) u30 30),Xfm,Xfm⟩,⟨Xfn,(R (zp false [9,29,39] [] 0 0 (by decide)) u30 30),Xfn,Xfn⟩⟩,⟨⟨Xfo,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Xfo,Xfo⟩,⟨(R u8 Xoy 8),(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R u8 Xoy 8),(R u8 Xoy 8)⟩,⟨(R Xoz u102 102),(R (R Xwj u64 64) u128 128),(R Xoz u102 102),(R Xoz u102 102)⟩,⟨XoA,(R (R (R Xwk u16 16) u64 64) u128 128),XoA,XoA⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨XoB,Xwl,(zp false [17,18,30] [] 0 0 (by decide)),XoB⟩,⟨Xfp,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Xfp,Xfp⟩,⟨(R u8 XoC 8),(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87),(R u8 XoC 8),(R u8 XoC 8)⟩,⟨XoD,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),XoD,XoD⟩⟩,⟨⟨XoE,(zp true [14,19] [16] 1 0 (by decide)),Xwm,XoE⟩,⟨(R (R (R u26 XoF 26) u28 28) u30 30),(R (R Xwn u23 23) u87 87),(R (R (R u26 XoF 26) u28 28) u30 30),(R (R (R u26 XoF 26) u28 28) u30 30)⟩,⟨Xfq,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Xfq,Xfq⟩,⟨Xfr,(R Xwo u30 30),Xfr,Xfr⟩⟩,⟨⟨(R u76 Xwp 76),(R (zp true [26,35] [16] 1 0 (by decide)) u91 91),(R (R Xwq u64 64) u128 128),(R u76 Xwp 76)⟩,⟨(R XoG u87 87),(zp true [14,59,61] [] 0 0 (by decide)),(R XoG u87 87),(R XoG u87 87)⟩,⟨Xfs,(zp true [35,55,59] [] 0 0 (by decide)),Xfs,Xfs⟩,⟨(R Xft u128 128),(zp false [5,51,53] [] 0 0 (by decide)),(R Xft u128 128),(R Xft u128 128)⟩⟩,⟨⟨(R Xfu u90 90),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u78 78) u91 91),(R Xfu u90 90),(R Xfu u90 90)⟩,⟨Xfv,(zp true [21,28,35] [] 0 0 (by decide)),Xfv,Xfv⟩,⟨Xfw,(R (R Xwr u64 64) u128 128),Xfw,Xfw⟩,⟨Xfx,(zp false [9,30,39] [] 0 0 (by decide)),Xfx,Xfx⟩⟩⟩,⟨⟨⟨(R u65 XoH 65),Xws,(R (R Xwt u64 64) u128 128),(R u65 XoH 65)⟩,⟨Xfy,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Xfy,Xfy⟩,⟨(R u109 Xfz 109),(R (R Xwu u23 23) u87 87),(R u109 Xfz 109),(R u109 Xfz 109)⟩,⟨XfA,Xwv,XfA,XfA⟩⟩,⟨⟨(R (R XoI u72 72) u78 78),(zp true [14,62] [16] 1 0 (by decide)),Xww,(R (R XoI u72 72) u78 78)⟩,⟨(R XoJ u30 30),(R (zp true [14,26,55] [] 0 0 (by decide)) u91 91),(R XoJ u30 30),(R XoJ u30 30)⟩,⟨XoK,Xwx,XoK,XoK⟩,⟨XfB,(R (R (R Xwy u16 16) u64 64) u128 128),XfB,XfB⟩⟩,⟨⟨XfC,(zp true [28,47] [32] 0 1 (by decide)),XfC,XfC⟩,⟨(R u92 XfD 92),(R (zp true [19,26,41] [] 0 0 (by decide)) u91 91),(R u92 XfD 92),(R u92 XfD 92)⟩,⟨XoL,Xwz,XoL,XoL⟩,⟨Xac,(zp false [6,23,39] [] 0 0 (by decide)),Xac,Xac⟩⟩,⟨⟨XfE,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),XfE,XfE⟩,⟨XoM,(zp true [21,38,59] [] 0 0 (by decide)),XoM,XoM⟩,⟨XoN,(zp false [17,51] [40] 1 0 (by decide)),XoN,XoN⟩,⟨XfF,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),XfF,XfF⟩⟩⟩,⟨⟨⟨XoO,XwA,(zp false [18,20,23] [] 0 0 (by decide)),XoO⟩,⟨XfG,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),XfG,XfG⟩,⟨XoP,(R (zp true [26,35,38] [] 0 0 (by decide)) u91 91),XoP,XoP⟩,⟨XfH,(R (zp false [3,24,29] [] 0 0 (by decide)) u30 30),XfH,XfH⟩⟩,⟨⟨(R u8 XwB 8),(zp true [21,28] [16] 1 0 (by decide)),(R XwC u30 30),(R u8 XwB 8)⟩,⟨XfI,(zp true [14,31,38] [] 0 0 (by decide)),XfI,XfI⟩,⟨XfJ,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),XfJ,XfJ⟩,⟨XfK,XwD,XfK,XfK⟩⟩,⟨⟨(R XoQ u16 16),(zp true [31,62] [16] 1 0 (by decide)),(R XoQ u16 16),(R XoQ u16 16)⟩,⟨XfL,(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),XfL,XfL⟩,⟨XfM,(zp true [55,59,61] [] 0 0 (by decide)),XfM,XfM⟩,⟨XfN,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),XfN,XfN⟩⟩,⟨⟨(R u92 XoR 92),(R (R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u23 23) u78 78) u87 87) u91 91),(R u92 XoR 92),(R u92 XoR 92)⟩,⟨XoS,(R (R (R (zp true [22,26,55] [] 0 0 (by decide)) u23 23) u87 87) u91 91),XoS,XoS⟩,⟨XoT,(zp false [24,53] [40] 1 0 (by decide)),XoT,XoT⟩,⟨XoU,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),XoU,XoU⟩⟩⟩,⟨⟨⟨XwE,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),XwF,XwE⟩,⟨(R XfO u87 87),(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),(R XfO u87 87),(R XfO u87 87)⟩,⟨XfP,(R (zp true [26,41,62] [] 0 0 (by decide)) u91 91),XfP,XfP⟩,⟨XfQ,(R (R (zp false [3,39,63] [] 0 0 (by decide)) u64 64) u128 128),XfQ,XfQ⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u87 87),(R (zp false [29,39,53] [] 0 0 (by decide)) u30 30),bk65.2.2.2.2.1.1⟩,⟨Xae,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Xae,Xae⟩,⟨(R (R XoV u78 78) u102 102),XwH,(R (R XoV u78 78) u102 102),(R (R XoV u78 78) u102 102)⟩,⟨XfR,XwI,XfR,XfR⟩⟩,⟨⟨(R u76 XfS 76),(zp true [41,55] [32] 0 1 (by decide)),(R u76 XfS 76),(R u76 XfS 76)⟩,⟨XfT,(R (R (R (zp true [21,22,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),XfT,XfT⟩,⟨XfU,(zp false [5,23] [40] 1 0 (by decide)),XfU,XfU⟩,⟨XoW,(R (R XwJ u64 64) u128 128),XoW,XoW⟩⟩,⟨⟨(R XfV u23 23),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u78 78) u91 91),(R XfV u23 23),(R XfV u23 23)⟩,⟨XfW,(R (R XwK u23 23) u87 87),XfW,XfW⟩,⟨XfX,(R (R XwL u64 64) u128 128),XfX,XfX⟩,⟨XfY,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),XfY,XfY⟩⟩⟩⟩,⟨⟨⟨⟨XoX,(zb 53 2 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),XoX⟩,⟨XfZ,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),XfZ,XfZ⟩,⟨XoY,(R (R XwM u23 23) u87 87),XoY,XoY⟩,⟨XoZ,(R (R XwN u64 64) u128 128),XoZ,XoZ⟩⟩,⟨⟨Xpa,(R (zp true [14,26] [32] 0 1 (by decide)) u91 91),XwO,Xpa⟩,⟨(R Xpb u28 28),(R (R XwP u23 23) u87 87),(R Xpb u28 28),(R Xpb u28 28)⟩,⟨Xga,(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),Xga,Xga⟩,⟨(R Xgb u90 90),(R (R XwQ u64 64) u128 128),(R Xgb u90 90),(R Xgb u90 90)⟩⟩,⟨⟨(R u92 (R u76 Xpc 76) 92),(R (zp true [26,47] [32] 0 1 (by decide)) u91 91),(R (R (zp false [39,57,63] [] 0 0 (by decide)) u64 64) u128 128),(R u92 (R u76 Xpc 76) 92)⟩,⟨(R (R (R Xgc u28 28) u30 30) u64 64),(R (R (R (zp true [19,22,26] [] 0 0 (by decide)) u23 23) u87 87) u91 91),(R (R (R Xgc u28 28) u30 30) u64 64),(R (R (R Xgc u28 28) u30 30) u64 64)⟩,⟨(R Xgd u128 128),(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),(R Xgd u128 128),(R Xgd u128 128)⟩,⟨(R Xpd u64 64),(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xpd u64 64),(R Xpd u64 64)⟩⟩,⟨⟨(R Xge u90 90),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),(R Xge u90 90),(R Xge u90 90)⟩,⟨Xpe,(zp true [21,28,47] [] 0 0 (by decide)),Xpe,Xpe⟩,⟨Xgf,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Xgf,Xgf⟩,⟨Xgg,(zp false [9,39,57] [] 0 0 (by decide)),Xgg,Xgg⟩⟩⟩,⟨⟨⟨Xpf,XwR,(R XwS u30 30),Xpf⟩,⟨Xpg,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Xpg,Xpg⟩,⟨Xph,(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),Xph,Xph⟩,⟨Xgh,(zp false [3,18,30] [] 0 0 (by decide)),Xgh,Xgh⟩⟩,⟨⟨(R (R Xpi u78 78) u102 102),(R (zp true [19,26] [32] 0 1 (by decide)) u91 91),XwT,(R (R Xpi u78 78) u102 102)⟩,⟨Xpj,XwU,Xpj,Xpj⟩,⟨Xgi,XwV,Xgi,Xgi⟩,⟨(R (R Xgj u28 28) u64 64),(R XwW u30 30),(R (R Xgj u28 28) u64 64),(R (R Xgj u28 28) u64 64)⟩⟩,⟨⟨Xgk,(zp true [28,59] [32] 0 1 (by decide)),Xgk,Xgk⟩,⟨Xpk,(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),Xpk,Xpk⟩,⟨Xpl,XwX,Xpl,Xpl⟩,⟨Xaa,(R (zp false [6,29,33] [] 0 0 (by decide)) u30 30),Xaa,Xaa⟩⟩,⟨⟨Xgl,(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),Xgl,Xgl⟩,⟨Xpm,(zp true [21,47,55] [] 0 0 (by decide)),Xpm,Xpm⟩,⟨Xgm,(R (R XwY u64 64) u128 128),Xgm,Xgm⟩,⟨Xpn,(R (R (R XwZ u16 16) u64 64) u128 128),Xpn,Xpn⟩⟩⟩,⟨⟨⟨Xpo,Xxa,(R (R (zp false [18,23,63] [] 0 0 (by decide)) u64 64) u128 128),Xpo⟩,⟨(R u8 Xpp 8),(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),(R u8 Xpp 8),(R u8 Xpp 8)⟩,⟨Xpq,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u91 91) u102 102),Xpq,Xpq⟩,⟨Xpr,(R (zp false [3,29,30] [] 0 0 (by decide)) u30 30),Xpr,Xpr⟩⟩,⟨⟨(R u8 Xxb 8),(zp true [21,41] [16] 1 0 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),(R u8 Xxb 8)⟩,⟨Xgn,Xxc,Xgn,Xgn⟩,⟨Xps,(zp true [31,38,47] [] 0 0 (by decide)),Xps,Xps⟩,⟨Xgo,(R (R Xxd u64 64) u128 128),Xgo,Xgo⟩⟩,⟨⟨Xpt,(zp true [35,38] [32] 0 1 (by decide)),Xpt,Xpt⟩,⟨(R Xgp u102 102),(zp true [19,41,55] [] 0 0 (by decide)),(R Xgp u102 102),(R Xgp u102 102)⟩,⟨Xgq,(zp false [3,17] [40] 1 0 (by decide)),Xgq,Xgq⟩,⟨Xgr,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Xgr,Xgr⟩⟩,⟨⟨Xgs,(R (R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u23 23) u78 78) u87 87) u102 102),Xgs,Xgs⟩,⟨Xpu,(R (R Xxe u23 23) u87 87),Xpu,Xpu⟩,⟨Xgt,(R (zp false [29,51] [40] 1 0 (by decide)) u30 30),Xgt,Xgt⟩,⟨Xpv,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Xpv,Xpv⟩⟩⟩,⟨⟨⟨(R u76 Xpw 76),(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),(R (R Xxf u64 64) u128 128),(R u76 Xpw 76)⟩,⟨(R Xpx u72 72),Xxg,(R Xpx u72 72),(R Xpx u72 72)⟩,⟨Xpy,(R (zp true [26,47,62] [] 0 0 (by decide)) u91 91),Xpy,Xpy⟩,⟨(R u26 Xpz 26),(R (R Xxh u64 64) u128 128),(R u26 Xpz 26),(R u26 Xpz 26)⟩⟩,⟨⟨(R u76 XpA 76),(R (R (zp true [22,41] [16] 1 0 (by decide)) u23 23) u87 87),(R (R (R Xxi u30 30) u64 64) u128 128),(R u76 XpA 76)⟩,⟨Xgu,(zp true [14,38,61] [] 0 0 (by decide)),Xgu,Xgu⟩,⟨(R u45 Xgv 45),(zp true [31,59,62] [] 0 0 (by decide)),(R u45 Xgv 45),(R u45 Xgv 45)⟩,⟨(R (R Xgw u30 30) u64 64),(R (zp false [5,29,53] [] 0 0 (by decide)) u30 30),(R (R Xgw u30 30) u64 64),(R (R Xgw u30 30) u64 64)⟩⟩,⟨⟨(R u49 XpB 49),(zp true [47,55] [32] 0 1 (by decide)),(R u49 XpB 49),(R u49 XpB 49)⟩,⟨XpC,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u23 23) u87 87),XpC,XpC⟩,⟨Xgx,Xxj,Xgx,Xgx⟩,⟨Xgy,Xxk,Xgy,Xgy⟩⟩,⟨⟨Xgz,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u91 91),Xgz,Xgz⟩,⟨XgA,(R (R Xxl u23 23) u87 87),XgA,XgA⟩,⟨XgB,(zp false [3,5,9] [] 0 0 (by decide)),XgB,XgB⟩,⟨XpD,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),XpD,XpD⟩⟩⟩⟩,⟨⟨⟨⟨XpE,(zb 54 2 (by decide)),(R Xxm u30 30),XpE⟩,⟨XgC,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),XgC,XgC⟩,⟨(R (R XpF u72 72) u102 102),(R (R Xxn u23 23) u87 87),(R (R XpF u72 72) u102 102),(R (R XpF u72 72) u102 102)⟩,⟨XpG,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30),XpG,XpG⟩⟩,⟨⟨(R u8 Xxo 8),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R (zp false [23,29,39] [] 0 0 (by decide)) u30 30),(R u8 Xxo 8)⟩,⟨(R u92 (R u76 XgD 76) 92),(R (R Xxp u23 23) u87 87),(R u92 (R u76 XgD 76) 92),(R u92 (R u76 XgD 76) 92)⟩,⟨(R u107 (R u76 XgE 76) 107),(zp true [28,38,61] [] 0 0 (by decide)),(R u107 (R u76 XgE 76) 107),(R u107 (R u76 XgE 76) 107)⟩,⟨XgF,(R Xxq u16 16),XgF,XgF⟩⟩,⟨⟨(R u92 (R u76 XpH 76) 92),(R (zp true [26,62] [16] 1 0 (by decide)) u91 91),(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u92 (R u76 XpH 76) 92)⟩,⟨(R (R (R (R XpI u16 16) u28 28) u30 30) u64 64),(R (R Xxr u23 23) u87 87),(R (R (R (R XpI u16 16) u28 28) u30 30) u64 64),(R (R (R (R XpI u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 XgG 49),(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),(R u49 XgG 49),(R u49 XgG 49)⟩,⟨XpJ,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),XpJ,XpJ⟩⟩,⟨⟨XpK,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),XpK,XpK⟩,⟨XgH,(zp true [21,35,47] [] 0 0 (by decide)),XgH,XgH⟩,⟨XpL,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),XpL,XpL⟩,⟨XpM,(R (R Xxs u64 64) u128 128),XpM,XpM⟩⟩⟩,⟨⟨⟨XpN,(zb 61 0 (by decide)),(zp false [17,30,57] [] 0 0 (by decide)),XpN⟩,⟨XgI,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),XgI,XgI⟩,⟨XpO,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u91 91) u102 102),XpO,XpO⟩,⟨(R XpP u64 64),(zp false [3,20,30] [] 0 0 (by decide)),(R XpP u64 64),(R XpP u64 64)⟩⟩,⟨⟨XpQ,(zp true [19,41] [32] 0 1 (by decide)),(R (R Xxt u64 64) u128 128),XpQ⟩,⟨XgJ,Xxu,XgJ,XgJ⟩,⟨XpR,(zp true [31,35,47] [] 0 0 (by decide)),XpR,XpR⟩,⟨(R (R XgK u28 28) u64 64),(zp false [5,18,20] [] 0 0 (by decide)),(R (R XgK u28 28) u64 64),(R (R XgK u28 28) u64 64)⟩⟩,⟨⟨(R XpS u16 16),(zp true [31,35] [32] 0 1 (by decide)),(R XpS u16 16),(R XpS u16 16)⟩,⟨(R u113 XpT 113),Xxv,(R u113 XpT 113),(R u113 XpT 113)⟩,⟨XgL,(zp true [41,59,61] [] 0 0 (by decide)),XgL,XgL⟩,⟨XpU,(R (R (zp false [6,30,63] [] 0 0 (by decide)) u64 64) u128 128),XpU,XpU⟩⟩,⟨⟨XgM,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XgM,XgM⟩,⟨XpV,Xxw,XpV,XpV⟩,⟨XgN,(R (zp false [23,29] [40] 1 0 (by decide)) u30 30),XgN,XgN⟩,⟨XpW,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),XpW,XpW⟩⟩⟩,⟨⟨⟨XpX,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [18,29,30] [] 0 0 (by decide)) u30 30),XpX⟩,⟨(R u8 XpY 8),(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),(R u8 XpY 8),(R u8 XpY 8)⟩,⟨XpZ,(R (zp true [26,38,41] [] 0 0 (by decide)) u91 91),XpZ,XpZ⟩,⟨(R XgO u128 128),(R (R (R Xxx u30 30) u64 64) u128 128),(R XgO u128 128),(R XgO u128 128)⟩⟩,⟨⟨(R u8 Xxy 8),(zp true [21,62] [32] 0 1 (by decide)),(R (R (zp false [24,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u8 Xxy 8)⟩,⟨(R (R XgP u78 78) u90 90),(zp true [14,35,55] [] 0 0 (by decide)),(R (R XgP u78 78) u90 90),(R (R XgP u78 78) u90 90)⟩,⟨Xqa,(zp true [31,41,47] [] 0 0 (by decide)),Xqa,Xqa⟩,⟨XgQ,Xxz,XgQ,XgQ⟩⟩,⟨⟨XgR,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),XgR,XgR⟩,⟨Xqb,XxA,Xqb,Xqb⟩,⟨XgS,(zp false [3,51] [40] 1 0 (by decide)),XgS,XgS⟩,⟨XgT,(zp false [9,17,30] [] 0 0 (by decide)),XgT,XgT⟩⟩,⟨⟨XgU,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u23 23) u78 78) u87 87),XgU,XgU⟩,⟨XgV,(R (R XxB u23 23) u87 87),XgV,XgV⟩,⟨Xqc,(zp false [30,51] [46] 0 1 (by decide)),Xqc,Xqc⟩,⟨XgW,(R (R XxC u16 16) u30 30),XgW,XgW⟩⟩⟩,⟨⟨⟨(R Xqd u72 72),(R (zp true [13,47] [32] 0 0 (by decide)) u78 78),(R XxD u30 30),(R Xqd u72 72)⟩,⟨(R (R XgX u90 90) u91 91),(zp true [14,21,28] [] 0 0 (by decide)),(R (R XgX u90 90) u91 91),(R (R XgX u90 90) u91 91)⟩,⟨(R u107 XgY 107),(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),(R u107 XgY 107),(R u107 XgY 107)⟩,⟨(R u26 XgZ 26),(zp false [5,6,23] [] 0 0 (by decide)),(R u26 XgZ 26),(R u26 XgZ 26)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (zp false [30,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk43.1.1.1.2.2.1⟩,⟨(R Xqe u23 23),XxF,(R Xqe u23 23),(R Xqe u23 23)⟩,⟨(R u109 Xha 109),(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),(R u109 Xha 109),(R u109 Xha 109)⟩,⟨Xhb,(zp false [5,30,57] [] 0 0 (by decide)),Xhb,Xhb⟩⟩,⟨⟨(R u113 Xqf 113),(zp true [55,59] [32] 0 1 (by decide)),(R u113 Xqf 113),(R u113 Xqf 113)⟩,⟨Xqg,(R (zp true [21,26,28] [] 0 0 (by decide)) u91 91),Xqg,Xqg⟩,⟨Xqh,(R (R (zp false [5,63] [40] 0 0 (by decide)) u64 64) u128 128),Xqh,Xqh⟩,⟨Xqi,(zp false [9,24,39] [] 0 0 (by decide)),Xqi,Xqi⟩⟩,⟨⟨Xhc,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),Xhc,Xhc⟩,⟨(R u8 Xqj 8),(R (R (zp true [22,35,62] [] 0 0 (by decide)) u23 23) u87 87),(R u8 Xqj 8),(R u8 Xqj 8)⟩,⟨(R Xhd u102 102),(R (zp false [3,5,29] [] 0 0 (by decide)) u30 30),(R Xhd u102 102),(R Xhd u102 102)⟩,⟨Xqk,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xqk,Xqk⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,XxH,(R XxI u30 30),bk65.1.1.2.2.1.1⟩,⟨Xhe,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Xhe,Xhe⟩,⟨(R u45 Xhf 45),(R (R XxJ u23 23) u87 87),(R u45 Xhf 45),(R u45 Xhf 45)⟩,⟨(R Xhg u87 87),(R (R (R XxK u16 16) u64 64) u128 128),(R Xhg u87 87),(R Xhg u87 87)⟩⟩,⟨⟨(R u8 XxL 8),(zp true [14,55] [32] 0 1 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),(R u8 XxL 8)⟩,⟨(R u92 (R (R Xql u90 90) u91 91) 92),(R (zp true [14,26,35] [] 0 0 (by decide)) u91 91),(R u92 (R (R Xql u90 90) u91 91) 92),(R u92 (R (R Xql u90 90) u91 91) 92)⟩,⟨Xqm,(zp true [28,41,62] [] 0 0 (by decide)),Xqm,Xqm⟩,⟨Xhh,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),Xhh,Xhh⟩⟩,⟨⟨Xhi,(R (zp true [28,37] [16] 1 0 (by decide)) u102 102),Xhi,Xhi⟩,⟨(R u92 Xhj 92),(R (R XxM u23 23) u87 87),(R u92 Xhj 92),(R u92 Xhj 92)⟩,⟨Xqn,(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),Xqn,Xqn⟩,⟨(R Xhk u128 128),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R Xhk u128 128),(R Xhk u128 128)⟩⟩,⟨⟨(R Xhl u91 91),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Xhl u91 91),(R Xhl u91 91)⟩,⟨Xqo,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),Xqo,Xqo⟩,⟨Xqp,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u128 128),Xqp,Xqp⟩,⟨Xhm,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Xhm,Xhm⟩⟩⟩,⟨⟨⟨Xqq,(zb 61 3 (by decide)),(R (R (zp false [17,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xqq⟩,⟨Xqr,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Xqr,Xqr⟩,⟨Xhn,(R (zp true [26,31,59] [] 0 0 (by decide)) u91 91),Xhn,Xhn⟩,⟨Xho,(zp false [3,23,30] [] 0 0 (by decide)),Xho,Xho⟩⟩,⟨⟨(R (R Xqs u72 72) u87 87),(R (R (zp true [21,22] [16] 1 0 (by decide)) u23 23) u87 87),(R XxN u30 30),(R (R Xqs u72 72) u87 87)⟩,⟨Xqt,XxO,Xqt,Xqt⟩,⟨Xhp,(zp true [31,35,62] [] 0 0 (by decide)),Xhp,Xhp⟩,⟨(R u92 Xhq 92),(R (R XxP u64 64) u128 128),(R u92 Xhq 92),(R u92 Xhq 92)⟩⟩,⟨⟨Xqu,(zp true [31,47] [32] 0 1 (by decide)),Xqu,Xqu⟩,⟨Xqv,(zp true [19,31,55] [] 0 0 (by decide)),Xqv,Xqv⟩,⟨Xhr,(zp true [47,55,62] [] 0 0 (by decide)),Xhr,Xhr⟩,⟨Xqw,(R (R (zp false [6,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xqw,Xqw⟩⟩,⟨⟨Xhs,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Xhs,Xhs⟩,⟨Xqx,(R (R (R (R (zp true [22,26,37] [] 0 0 (by decide)) u23 23) u87 87) u91 91) u102 102),Xqx,Xqx⟩,⟨Xht,(R (R XxQ u64 64) u128 128),Xht,Xht⟩,⟨Xhu,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30),Xhu,Xhu⟩⟩⟩,⟨⟨⟨Xqy,(R (R (R (zp true [13,22] [32] 0 1 (by decide)) u23 23) u78 78) u87 87),(R (R (zp false [18,39,63] [] 0 0 (by decide)) u64 64) u128 128),Xqy⟩,⟨Xhv,(R (zp true [14,19,26] [] 0 0 (by decide)) u91 91),Xhv,Xhv⟩,⟨Xhw,(R (zp true [26,41,47] [] 0 0 (by decide)) u91 91),Xhw,Xhw⟩,⟨Xqz,(zp false [3,30,57] [] 0 0 (by decide)),Xqz,Xqz⟩⟩,⟨⟨(R (R u8 XxR 8) u16 16),(R (R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u87 87) u91 91),(R (zp false [29,33,39] [] 0 0 (by decide)) u30 30),(R (R u8 XxR 8) u16 16)⟩,⟨(R (R Xhx u78 78) u90 90),(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),(R (R Xhx u78 78) u90 90),(R (R Xhx u78 78) u90 90)⟩,⟨XqA,(zp true [31,41,62] [] 0 0 (by decide)),XqA,XqA⟩,⟨Xhy,XxS,Xhy,Xhy⟩⟩,⟨⟨Xhz,(R (zp true [37,61] [32] 0 1 (by decide)) u102 102),Xhz,Xhz⟩,⟨XhA,(R (R (R (zp true [21,22,26] [] 0 0 (by decide)) u23 23) u87 87) u91 91),XhA,XhA⟩,⟨XhB,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),XhB,XhB⟩,⟨XhC,(zp false [9,18,51] [] 0 0 (by decide)),XhC,XhC⟩⟩,⟨⟨(R u92 XhD 92),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u91 91),(R u92 XhD 92),(R u92 XhD 92)⟩,⟨XhE,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u23 23) u87 87),XhE,XhE⟩,⟨XhF,(R (R (zp false [33,63] [46] 0 1 (by decide)) u64 64) u128 128),XhF,XhF⟩,⟨XhG,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30),XhG,XhG⟩⟩⟩,⟨⟨⟨XqB,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R (R (zp false [20,30,63] [] 0 0 (by decide)) u64 64) u128 128),XqB⟩,⟨(R u26 XhH 26),(zp true [14,21,38] [] 0 0 (by decide)),(R u26 XhH 26),(R u26 XhH 26)⟩,⟨XhI,(zp true [28,31,61] [] 0 0 (by decide)),XhI,XhI⟩,⟨XhJ,(zp false [5,9,17] [] 0 0 (by decide)),XhJ,XhJ⟩⟩,⟨⟨XqC,(R (zp true [26,28] [16] 1 0 (by decide)) u91 91),(R (R XxT u64 64) u128 128),XqC⟩,⟨XhK,(zp true [14,47,62] [] 0 0 (by decide)),XhK,XhK⟩,⟨(R (R XhL u16 16) u64 64),(zp true [35,38,59] [] 0 0 (by decide)),(R (R XhL u16 16) u64 64),(R (R XhL u16 16) u64 64)⟩,⟨(R XhM u128 128),(R (R XxU u64 64) u128 128),(R XhM u128 128),(R XhM u128 128)⟩⟩,⟨⟨XhN,(zp true [59,62] [32] 0 1 (by decide)),XhN,XhN⟩,⟨XhO,(R (zp true [21,26,47] [] 0 0 (by decide)) u91 91),XhO,XhO⟩,⟨XhP,(zp false [6,57] [40] 1 0 (by decide)),XhP,XhP⟩,⟨XqD,(R (zp false [9,29,51] [] 0 0 (by decide)) u30 30),XqD,XqD⟩⟩,⟨⟨XhQ,(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),XhQ,XhQ⟩,⟨XhR,(R (R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87) u102 102),XhR,XhR⟩,⟨XhS,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),XhS,XhS⟩,⟨XqE,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XqE,XqE⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 XxV 1),XxW,XxX,(R u1 XxV 1)⟩,⟨XhT,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),XhT,XhT⟩,⟨(R u8 XqF 8),(R (R (zp true [22,38,62] [] 0 0 (by decide)) u23 23) u87 87),(R u8 XqF 8),(R u8 XqF 8)⟩,⟨(R XqG u23 23),(zp false [3,9,18] [] 0 0 (by decide)),(R XqG u23 23),(R XqG u23 23)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [14,22] [16] 1 0 (by decide)) u23 23) u87 87),(R (R XxZ u64 64) u128 128),bk65.2.2.1.2.2.1⟩,⟨(R (R (R u26 XhU 26) u28 28) u30 30),(R (R Xya u23 23) u87 87),(R (R (R u26 XhU 26) u28 28) u30 30),(R (R (R u26 XhU 26) u28 28) u30 30)⟩,⟨XhV,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),XhV,XhV⟩,⟨XqH,(zp false [5,9,30] [] 0 0 (by decide)),XqH,XqH⟩⟩,⟨⟨(R u92 (R u76 XqI 76) 92),(R (R (zp true [26,37] [16] 1 0 (by decide)) u91 91) u102 102),(R (R Xyb u64 64) u128 128),(R u92 (R u76 XqI 76) 92)⟩,⟨(R (R XqJ u87 87) u91 91),(zp true [14,61,62] [] 0 0 (by decide)),(R (R XqJ u87 87) u91 91),(R (R XqJ u87 87) u91 91)⟩,⟨(R XhW u128 128),(zp true [35,59,61] [] 0 0 (by decide)),(R XhW u128 128),(R XhW u128 128)⟩,⟨XhX,(R (R Xyc u64 64) u128 128),XhX,XhX⟩⟩,⟨⟨(R XhY u90 90),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R XhY u90 90),(R XhY u90 90)⟩,⟨XqK,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),XqK,XqK⟩,⟨XhZ,(R (R Xyd u64 64) u128 128),XhZ,XhZ⟩,⟨Xia,(zp false [9,30,57] [] 0 0 (by decide)),Xia,Xia⟩⟩⟩,⟨⟨⟨XqL,Xye,(R (zp false [17,29,30] [] 0 0 (by decide)) u30 30),XqL⟩,⟨Xib,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Xib,Xib⟩,⟨Xic,(R (zp true [26,28,31] [] 0 0 (by decide)) u91 91),Xic,Xic⟩,⟨Xid,(R (R (zp false [3,17,63] [] 0 0 (by decide)) u64 64) u128 128),Xid,Xid⟩⟩,⟨⟨(R (R (R XqM u72 72) u78 78) u102 102),(zp true [14,62] [32] 0 1 (by decide)),(R (R (zp false [23,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R (R (R XqM u72 72) u78 78) u102 102)⟩,⟨(R XqN u30 30),(R (zp true [14,26,59] [] 0 0 (by decide)) u91 91),(R XqN u30 30),(R XqN u30 30)⟩,⟨Xie,(zp true [28,55,59] [] 0 0 (by decide)),Xie,Xie⟩,⟨(R Xif u91 91),(zp false [5,17,20] [] 0 0 (by decide)),(R Xif u91 91),(R Xif u91 91)⟩⟩,⟨⟨Xig,(zp true [28,55] [16] 1 0 (by decide)),Xig,Xig⟩,⟨XqO,(R (zp true [19,26,47] [] 0 0 (by decide)) u91 91),XqO,XqO⟩,⟨Xih,(zp true [38,59,61] [] 0 0 (by decide)),Xih,Xih⟩,⟨XqP,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u128 128),XqP,XqP⟩⟩,⟨⟨Xii,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Xii,Xii⟩,⟨Xij,(zp true [21,38,62] [] 0 0 (by decide)),Xij,Xij⟩,⟨XqQ,Xyf,XqQ,XqQ⟩,⟨Xik,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Xik,Xik⟩⟩⟩,⟨⟨⟨XqR,Xyg,(zp false [18,20,53] [] 0 0 (by decide)),XqR⟩,⟨XqS,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),XqS,XqS⟩,⟨XqT,(R (zp true [26,35,61] [] 0 0 (by decide)) u91 91),XqT,XqT⟩,⟨Xil,(zp false [3,24,30] [] 0 0 (by decide)),Xil,Xil⟩⟩,⟨⟨(R u8 Xyh 8),(zp true [21,28] [32] 0 1 (by decide)),(R (R (R Xyi u30 30) u64 64) u128 128),(R u8 Xyh 8)⟩,⟨Xim,Xyj,Xim,Xim⟩,⟨(R u109 Xin 109),(R (zp true [31,37,61] [] 0 0 (by decide)) u102 102),(R u109 Xin 109),(R u109 Xin 109)⟩,⟨Xio,(zp false [5,20,51] [] 0 0 (by decide)),Xio,Xio⟩⟩,⟨⟨XqU,(zp true [31,62] [32] 0 1 (by decide)),XqU,XqU⟩,⟨(R XqV u102 102),(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),(R XqV u102 102),(R XqV u102 102)⟩,⟨Xip,Xyk,Xip,Xip⟩,⟨XqW,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),XqW,XqW⟩⟩,⟨⟨(R u92 Xiq 92),(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R u92 Xiq 92),(R u92 Xiq 92)⟩,⟨XqX,(R (R (R (zp true [22,26,59] [] 0 0 (by decide)) u23 23) u87 87) u91 91),XqX,XqX⟩,⟨XqY,(R (R Xyl u64 64) u128 128),XqY,XqY⟩,⟨XqZ,(R (R (R Xym u16 16) u64 64) u128 128),XqZ,XqZ⟩⟩⟩,⟨⟨⟨(R u8 Xyn 8),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(zp false [20,23,51] [] 0 0 (by decide)),(R u8 Xyn 8)⟩,⟨(R (R Xir u72 72) u87 87),(zp true [14,19,38] [] 0 0 (by decide)),(R (R Xir u72 72) u87 87),(R (R Xir u72 72) u87 87)⟩,⟨Xis,(R (zp true [26,47,55] [] 0 0 (by decide)) u91 91),Xis,Xis⟩,⟨Xit,(zp false [3,51,57] [] 0 0 (by decide)),Xit,Xit⟩⟩,⟨⟨Xyo,(R (R (zp true [22,35] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R Xyp u30 30) u64 64) u128 128),Xyo⟩,⟨Xaf,Xyq,Xaf,Xaf⟩,⟨(R u45 Xiu 45),(zp true [31,55,59] [] 0 0 (by decide)),(R u45 Xiu 45),(R u45 Xiu 45)⟩,⟨Xiv,(R (R Xyr u64 64) u128 128),Xiv,Xiv⟩⟩,⟨⟨(R (R Xiw u72 72) u78 78),(zp true [41,59] [32] 0 1 (by decide)),(R (R Xiw u72 72) u78 78),(R (R Xiw u72 72) u78 78)⟩,⟨Xix,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u23 23) u87 87),Xix,Xix⟩,⟨Xiy,(zp false [5,24] [40] 1 0 (by decide)),Xiy,Xiy⟩,⟨Xiz,(R (zp false [9,23,29] [] 0 0 (by decide)) u30 30),Xiz,Xiz⟩⟩,⟨⟨(R XiA u23 23),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u91 91),(R XiA u23 23),(R XiA u23 23)⟩,⟨XiB,(R (R Xys u23 23) u87 87),XiB,XiB⟩,⟨XiC,(R (R Xyt u64 64) u128 128),XiC,XiC⟩,⟨XiD,(R Xyu u16 16),XiD,XiD⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 53 4 (by decide)),(R Xyw u30 30),bk65.1.1.1.1.1⟩,⟨(R Xra u30 30),(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),(R Xra u30 30),(R Xra u30 30)⟩,⟨XiE,(R (R Xyx u23 23) u87 87),XiE,XiE⟩,⟨XiF,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),XiF,XiF⟩⟩,⟨⟨Xrb,(zp true [14,28] [32] 0 1 (by decide)),(R (R Xyy u64 64) u128 128),Xrb⟩,⟨(R Xrc u28 28),(R (R Xyz u23 23) u87 87),(R Xrc u28 28),(R Xrc u28 28)⟩,⟨XiG,XyA,XiG,XiG⟩,⟨(R XiH u90 90),(R XyB u16 16),(R XiH u90 90),(R XiH u90 90)⟩⟩,⟨⟨(R u92 (R u76 XyC 76) 92),(R (zp true [26,55] [32] 0 1 (by decide)) u91 91),(R (R XyD u64 64) u128 128),(R u92 (R u76 XyC 76) 92)⟩,⟨(R (R (R (R XiI u16 16) u28 28) u30 30) u64 64),(R (R (zp true [19,22,28] [] 0 0 (by decide)) u23 23) u87 87),(R (R (R (R XiI u16 16) u28 28) u30 30) u64 64),(R (R (R (R XiI u16 16) u28 28) u30 30) u64 64)⟩,⟨(R XiJ u128 128),(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),(R XiJ u128 128),(R XiJ u128 128)⟩,⟨(R XiK u64 64),(R (R XyE u64 64) u128 128),(R XiK u64 64),(R XiK u64 64)⟩⟩,⟨⟨Xrd,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Xrd,Xrd⟩,⟨Xre,(zp true [21,28,59] [] 0 0 (by decide)),Xre,Xre⟩,⟨Xrf,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Xrf,Xrf⟩,⟨XiL,(R (R (zp false [9,39,63] [] 0 0 (by decide)) u64 64) u128 128),XiL,XiL⟩⟩⟩,⟨⟨⟨Xrg,(zb 59 5 (by decide)),(R (R (R XyF u30 30) u64 64) u128 128),Xrg⟩,⟨Xrh,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u78 78) u102 102),Xrh,Xrh⟩,⟨Xri,(R (zp true [26,28,59] [] 0 0 (by decide)) u91 91),Xri,Xri⟩,⟨XiM,XyG,XiM,XiM⟩⟩,⟨⟨(R (R (R Xrj u72 72) u78 78) u102 102),(zp true [19,28] [16] 1 0 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),(R (R (R Xrj u72 72) u78 78) u102 102)⟩,⟨XiN,(zp true [14,28,35] [] 0 0 (by decide)),XiN,XiN⟩,⟨XiO,XyH,XiO,XiO⟩,⟨(R (R XiP u28 28) u64 64),(zp false [5,17,30] [] 0 0 (by decide)),(R (R XiP u28 28) u64 64),(R (R XiP u28 28) u64 64)⟩⟩,⟨⟨XiQ,(zp true [28,61] [16] 1 0 (by decide)),XiQ,XiQ⟩,⟨(R u49 Xrk 49),XyI,(R u49 Xrk 49),(R u49 Xrk 49)⟩,⟨Xrl,(zp true [41,47,62] [] 0 0 (by decide)),Xrl,Xrl⟩,⟨XiR,(R (zp false [6,29,39] [] 0 0 (by decide)) u30 30),XiR,XiR⟩⟩,⟨⟨XiS,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),XiS,XiS⟩,⟨XiT,(zp true [21,47,59] [] 0 0 (by decide)),XiT,XiT⟩,⟨XiU,XyJ,XiU,XiU⟩,⟨Xrm,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Xrm,Xrm⟩⟩⟩,⟨⟨⟨Xrn,(zb 62 5 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u30 30),Xrn⟩,⟨(R u8 Xro 8),(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),(R u8 Xro 8),(R u8 Xro 8)⟩,⟨Xrp,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u91 91) u102 102),Xrp,Xrp⟩,⟨(R Xrq u128 128),(R (zp false [3,29,33] [] 0 0 (by decide)) u30 30),(R Xrq u128 128),(R Xrq u128 128)⟩⟩,⟨⟨(R u8 XyK 8),(zp true [21,47] [16] 1 0 (by decide)),(R (R (zp false [24,39,63] [] 0 0 (by decide)) u64 64) u128 128),(R u8 XyK 8)⟩,⟨XiV,XyL,XiV,XiV⟩,⟨Xrr,(zp true [31,38,55] [] 0 0 (by decide)),Xrr,Xrr⟩,⟨Xrs,(zp false [5,23,24] [] 0 0 (by decide)),Xrs,Xrs⟩⟩,⟨⟨Xrt,(zp true [35,61] [32] 0 1 (by decide)),Xrt,Xrt⟩,⟨Xru,XyM,Xru,Xru⟩,⟨XiW,XyN,XiW,XiW⟩,⟨XiX,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),XiX,XiX⟩⟩,⟨⟨Xrv,(R (R (R (zp true [13,22,38] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Xrv,Xrv⟩,⟨XiY,(R (R (zp true [22,28,35] [] 0 0 (by decide)) u23 23) u87 87),XiY,XiY⟩,⟨Xrw,(R (R (R XyO u30 30) u64 64) u128 128),Xrw,Xrw⟩,⟨XiZ,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),XiZ,XiZ⟩⟩⟩,⟨⟨⟨(R u76 XyP 76),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R (zp false [20,24,29] [] 0 0 (by decide)) u30 30),(R u76 XyP 76)⟩,⟨Xja,(zp true [14,19,61] [] 0 0 (by decide)),Xja,Xja⟩,⟨Xjb,(R (zp true [26,59,61] [] 0 0 (by decide)) u91 91),Xjb,Xjb⟩,⟨Xrx,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Xrx,Xrx⟩⟩,⟨⟨(R u76 Xry 76),(R (R (zp true [22,41] [32] 0 1 (by decide)) u23 23) u87 87),(R (R (R XyQ u30 30) u64 64) u128 128),(R u76 Xry 76)⟩,⟨Xjc,XyR,Xjc,Xjc⟩,⟨(R u109 Xjd 109),(zp true [31,61,62] [] 0 0 (by decide)),(R u109 Xjd 109),(R u109 Xjd 109)⟩,⟨(R (R Xje u30 30) u64 64),(R XyS u30 30),(R (R Xje u30 30) u64 64),(R (R Xje u30 30) u64 64)⟩⟩,⟨⟨(R u49 Xrz 49),(zp true [47,59] [32] 0 1 (by decide)),(R u49 Xrz 49),(R u49 Xrz 49)⟩,⟨XrA,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u23 23) u87 87),XrA,XrA⟩,⟨Xjf,XyT,Xjf,Xjf⟩,⟨Xjg,(R (R XyU u64 64) u128 128),Xjg,Xjg⟩⟩,⟨⟨(R Xjh u87 87),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u91 91),(R Xjh u87 87),(R Xjh u87 87)⟩,⟨(R u8 XrB 8),(R (R XyV u23 23) u87 87),(R u8 XrB 8),(R u8 XrB 8)⟩,⟨Xji,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Xji,Xji⟩,⟨Xjj,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xjj,Xjj⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,XyX,XyY,bk65.1.1.1.2.2.2⟩,⟨XrC,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),XrC,XrC⟩,⟨(R (R Xjk u72 72) u102 102),(R (R XyZ u23 23) u87 87),(R (R Xjk u72 72) u102 102),(R (R Xjk u72 72) u102 102)⟩,⟨XrD,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),XrD,XrD⟩⟩,⟨⟨(R u8 Xza 8),(zp true [14,41] [16] 1 0 (by decide)),(R Xzb u30 30),(R u8 Xza 8)⟩,⟨(R u92 Xjl 92),(R (R Xzc u23 23) u87 87),(R u92 Xjl 92),(R u92 Xjl 92)⟩,⟨(R u107 (R u76 Xjm 76) 107),(zp true [28,41,55] [] 0 0 (by decide)),(R u107 (R u76 Xjm 76) 107),(R u107 (R u76 Xjm 76) 107)⟩,⟨XrE,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30),XrE,XrE⟩⟩,⟨⟨(R u92 (R u76 XrF 76) 92),(R (zp true [26,62] [32] 0 1 (by decide)) u91 91),(R (R Xzd u64 64) u128 128),(R u92 (R u76 XrF 76) 92)⟩,⟨(R u92 Xjn 92),(R (R Xze u23 23) u87 87),(R u92 Xjn 92),(R u92 Xjn 92)⟩,⟨Xjo,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),Xjo,Xjo⟩,⟨XrG,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),XrG,XrG⟩⟩,⟨⟨(R (R Xjp u87 87) u91 91),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R (R Xjp u87 87) u91 91),(R (R Xjp u87 87) u91 91)⟩,⟨XrH,Xzf,XrH,XrH⟩,⟨XrI,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),XrI,XrI⟩,⟨XrJ,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),XrJ,XrJ⟩⟩⟩,⟨⟨⟨XrK,Xzg,(R (R (zp false [17,30,63] [] 0 0 (by decide)) u64 64) u128 128),XrK⟩,⟨XrL,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),XrL,XrL⟩,⟨Xjq,(R (zp true [26,31,38] [] 0 0 (by decide)) u91 91),Xjq,Xjq⟩,⟨(R Xjr u64 64),(zp false [3,20,53] [] 0 0 (by decide)),(R Xjr u64 64),(R Xjr u64 64)⟩⟩,⟨⟨XrM,(zp true [19,47] [32] 0 1 (by decide)),(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u128 128),XrM⟩,⟨Xjs,(zp true [14,28,47] [] 0 0 (by decide)),Xjs,Xjs⟩,⟨Xjt,(zp true [31,35,55] [] 0 0 (by decide)),Xjt,Xjt⟩,⟨XrN,(zp false [5,18,23] [] 0 0 (by decide)),XrN,XrN⟩⟩,⟨⟨(R (R Xju u16 16) u30 30),(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),(R (R Xju u16 16) u30 30),(R (R Xju u16 16) u30 30)⟩,⟨Xjv,(zp true [19,28,62] [] 0 0 (by decide)),Xjv,Xjv⟩,⟨Xjw,(zp true [41,59,62] [] 0 0 (by decide)),Xjw,Xjw⟩,⟨XrO,(zp false [6,33,39] [] 0 0 (by decide)),XrO,XrO⟩⟩,⟨⟨Xjx,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u91 91),Xjx,Xjx⟩,⟨XrP,(R (R (R (zp true [22,26,28] [] 0 0 (by decide)) u23 23) u87 87) u91 91),XrP,XrP⟩,⟨Xjy,(R (zp false [23,29] [46] 0 1 (by decide)) u30 30),Xjy,Xjy⟩,⟨XrQ,(R (R (R Xzh u16 16) u64 64) u128 128),XrQ,XrQ⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R (R (R Xzj u30 30) u64 64) u128 128),bk65.2.1.2.1.2.1⟩,⟨(R u8 XrR 8),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u8 XrR 8),(R u8 XrR 8)⟩,⟨XrS,(R (zp true [26,38,59] [] 0 0 (by decide)) u91 91),XrS,XrS⟩,⟨(R Xjz u128 128),(zp false [3,30,33] [] 0 0 (by decide)),(R Xjz u128 128),(R Xjz u128 128)⟩⟩,⟨⟨(R (R u8 Xzk 8) u16 16),(R (R (R (zp true [22,26] [16] 0 0 (by decide)) u23 23) u87 87) u91 91),(R (R Xzl u64 64) u128 128),(R (R u8 Xzk 8) u16 16)⟩,⟨(R (R XjA u78 78) u90 90),(zp true [14,35,59] [] 0 0 (by decide)),(R (R XjA u78 78) u90 90),(R (R XjA u78 78) u90 90)⟩,⟨XrT,(zp true [31,41,55] [] 0 0 (by decide)),XrT,XrT⟩,⟨XjB,(zp false [5,23,39] [] 0 0 (by decide)),XjB,XjB⟩⟩,⟨⟨XjC,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),XjC,XjC⟩,⟨XjD,Xzm,XjD,XjD⟩,⟨XjE,Xzn,XjE,XjE⟩,⟨XrU,(zp false [9,17,39] [] 0 0 (by decide)),XrU,XrU⟩⟩,⟨⟨(R u92 XjF 92),(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R u92 XjF 92),(R u92 XjF 92)⟩,⟨XjG,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u23 23) u87 87),XjG,XjG⟩,⟨XjH,(R (R (zp false [30,63] [40] 1 0 (by decide)) u64 64) u128 128),XjH,XjH⟩,⟨XjI,(R Xzo u16 16),XjI,XjI⟩⟩⟩,⟨⟨⟨Xzp,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R (R (R Xzq u30 30) u64 64) u128 128),Xzp⟩,⟨(R (R XjJ u90 90) u91 91),(zp true [14,21,31] [] 0 0 (by decide)),(R (R XjJ u90 90) u91 91),(R (R XjJ u90 90) u91 91)⟩,⟨XjK,(zp true [28,31,41] [] 0 0 (by decide)),XjK,XjK⟩,⟨(R u26 XjL 26),(zp false [5,6,39] [] 0 0 (by decide)),(R u26 XjL 26),(R u26 XjL 26)⟩⟩,⟨⟨(R u107 (R u76 XrV 76) 107),(R (R (zp true [22,61] [16] 1 0 (by decide)) u23 23) u87 87),(R (R (zp false [30,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u107 (R u76 XrV 76) 107)⟩,⟨XjM,Xzr,XjM,XjM⟩,⟨XjN,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),XjN,XjN⟩,⟨XjO,(R (R (zp false [5,30,63] [] 0 0 (by decide)) u64 64) u128 128),XjO,XjO⟩⟩,⟨⟨(R u113 XrW 113),(zp true [55,61] [32] 0 1 (by decide)),(R u113 XrW 113),(R u113 XrW 113)⟩,⟨XrX,(R (R (zp true [21,26,37] [] 0 0 (by decide)) u91 91) u102 102),XrX,XrX⟩,⟨XjP,(R (R (zp false [5,63] [40] 1 0 (by decide)) u64 64) u128 128),XjP,XjP⟩,⟨XjQ,(R (R Xzs u64 64) u128 128),XjQ,XjQ⟩⟩,⟨⟨(R XjR u87 87),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R XjR u87 87),(R XjR u87 87)⟩,⟨XjS,(R (R (R (zp true [22,37,41] [] 0 0 (by decide)) u23 23) u87 87) u102 102),XjS,XjS⟩,⟨(R XrY u102 102),(zp false [3,5,30] [] 0 0 (by decide)),(R XrY u102 102),(R XrY u102 102)⟩,⟨XrZ,(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XrZ,XrZ⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 55 4 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨XjT,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),XjT,XjT⟩,⟨(R u109 XjU 109),(R (R (zp true [22,55,62] [] 0 0 (by decide)) u23 23) u87 87),(R u109 XjU 109),(R u109 XjU 109)⟩,⟨(R XjV u87 87),Xzu,(R XjV u87 87),(R XjV u87 87)⟩⟩,⟨⟨(R u8 Xzv 8),(zp true [14,59] [32] 0 1 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),(R u8 Xzv 8)⟩,⟨Xsa,(R (R (zp true [14,26,37] [] 0 0 (by decide)) u91 91) u102 102),Xsa,Xsa⟩,⟨Xsb,Xzw,Xsb,Xsb⟩,⟨XjW,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),XjW,XjW⟩⟩,⟨⟨Xsc,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Xsc,Xsc⟩,⟨(R u92 XjX 92),(R (zp true [19,26,28] [] 0 0 (by decide)) u91 91),(R u92 XjX 92),(R u92 XjX 92)⟩,⟨Xsd,(R (zp true [37,55,62] [] 0 0 (by decide)) u102 102),Xsd,Xsd⟩,⟨(R XjY u128 128),(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R XjY u128 128),(R XjY u128 128)⟩⟩,⟨⟨(R (R XjZ u87 87) u91 91),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u91 91),(R (R XjZ u87 87) u91 91),(R (R XjZ u87 87) u91 91)⟩,⟨Xse,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Xse,Xse⟩,⟨Xsf,Xzx,Xsf,Xsf⟩,⟨Xsg,(R (R Xzy u16 16) u30 30),Xsg,Xsg⟩⟩⟩,⟨⟨⟨Xsh,Xzz,(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xsh⟩,⟨Xka,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Xka,Xka⟩,⟨Xkb,(R (zp true [26,31,61] [] 0 0 (by decide)) u91 91),Xkb,Xkb⟩,⟨Xkc,XzA,Xkc,Xkc⟩⟩,⟨⟨(R (R Xsi u72 72) u87 87),(R (R (zp true [21,22] [32] 0 1 (by decide)) u23 23) u87 87),(R (zp false [24,29,39] [] 0 0 (by decide)) u30 30),(R (R Xsi u72 72) u87 87)⟩,⟨Xsj,XzB,Xsj,Xsj⟩,⟨Xkd,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),Xkd,Xkd⟩,⟨(R u92 Xsk 92),(zp false [5,20,23] [] 0 0 (by decide)),(R u92 Xsk 92),(R u92 Xsk 92)⟩⟩,⟨⟨(R Xsl u16 16),(zp true [31,55] [32] 0 1 (by decide)),(R Xsl u16 16),(R Xsl u16 16)⟩,⟨Xsm,(zp true [19,31,61] [] 0 0 (by decide)),Xsm,Xsm⟩,⟨Xke,(zp true [47,59,61] [] 0 0 (by decide)),Xke,Xke⟩,⟨Xsn,(R (R (zp false [6,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xsn,Xsn⟩⟩,⟨⟨(R u92 Xso 92),(R (zp true [13,21,55] [] 0 0 (by decide)) u78 78),(R u92 Xso 92),(R u92 Xso 92)⟩,⟨Xsp,(R (R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87) u91 91),Xsp,Xsp⟩,⟨Xsq,(zp false [24,33] [40] 1 0 (by decide)),Xsq,Xsq⟩,⟨Xsr,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Xsr,Xsr⟩⟩⟩,⟨⟨⟨Xss,(R (R (zp true [13,26] [16] 1 0 (by decide)) u78 78) u91 91),(R (R XzC u64 64) u128 128),Xss⟩,⟨Xkf,XzD,Xkf,Xkf⟩,⟨Xkg,(R (zp true [26,41,55] [] 0 0 (by decide)) u91 91),Xkg,Xkg⟩,⟨Xkh,(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xkh,Xkh⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [22,28] [16] 1 0 (by decide)) u23 23) u87 87),(R (zp false [29,33,51] [] 0 0 (by decide)) u30 30),bk1.2.2.2.2.1.2⟩,⟨Xki,(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),Xki,Xki⟩,⟨Xkj,XzF,Xkj,Xkj⟩,⟨Xkk,(R (R XzG u64 64) u128 128),Xkk,Xkk⟩⟩,⟨⟨(R u76 Xkl 76),(R (zp true [37,62] [16] 1 0 (by decide)) u102 102),(R u76 Xkl 76),(R u76 Xkl 76)⟩,⟨Xkm,(R (R XzH u23 23) u87 87),Xkm,Xkm⟩,⟨Xkn,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Xkn,Xkn⟩,⟨Xko,(R (R XzI u64 64) u128 128),Xko,Xko⟩⟩,⟨⟨Xkp,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u91 91),Xkp,Xkp⟩,⟨Xst,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u23 23) u87 87),Xst,Xst⟩,⟨Xsu,(zp false [51,57] [40] 1 0 (by decide)),Xsu,Xsu⟩,⟨Xsv,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30),Xsv,Xsv⟩⟩⟩,⟨⟨⟨Xsw,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),XzJ,Xsw⟩,⟨(R u26 Xkq 26),(zp true [14,21,59] [] 0 0 (by decide)),(R u26 Xkq 26),(R u26 Xkq 26)⟩,⟨Xkr,XzK,Xkr,Xkr⟩,⟨Xks,(zp false [5,9,18] [] 0 0 (by decide)),Xks,Xks⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [26,28] [32] 0 1 (by decide)) u91 91),(R (R (zp false [33,39,63] [] 0 0 (by decide)) u64 64) u128 128),bk107.1.1.1.2.1.2⟩,⟨(R (R Xkt u87 87) u91 91),XzM,(R (R Xkt u87 87) u91 91),(R (R Xkt u87 87) u91 91)⟩,⟨(R (R Xku u16 16) u64 64),(zp true [35,41,47] [] 0 0 (by decide)),(R (R Xku u16 16) u64 64),(R (R Xku u16 16) u64 64)⟩,⟨(R Xkv u128 128),(zp false [5,39,53] [] 0 0 (by decide)),(R Xkv u128 128),(R Xkv u128 128)⟩⟩,⟨⟨Xsx,(zp true [61,62] [32] 0 1 (by decide)),Xsx,Xsx⟩,⟨Xkw,(R (zp true [21,26,55] [] 0 0 (by decide)) u91 91),Xkw,Xkw⟩,⟨Xkx,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Xkx,Xkx⟩,⟨Xsy,(R XzN u30 30),Xsy,Xsy⟩⟩,⟨⟨Xky,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Xky,Xky⟩,⟨(R u8 Xsz 8),(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R u8 Xsz 8),(R u8 Xsz 8)⟩,⟨Xkz,(zp false [3,6,23] [] 0 0 (by decide)),Xkz,Xkz⟩,⟨XkA,(R (R (R XzO u16 16) u64 64) u128 128),XkA,XkA⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=branch1part1) (a:=branch1tab1) (depth:=6) (splice4 (n:=217) (p:=branch1part0) (a:=branch1tab0) (depth:=6) (init4 good) branch1check0) branch1check1) branch1part2 branch1check2)
  · have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
    have u17 := (R (R (R (R (zp true [7,22] [16] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87)
    have u81 := (R (R (R (R (zp true [7,22] [16] 1 0 (by decide)) u8 8) u23 23) u72 72) u87 87)
    have u33 := (R (R (R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87)
    have u97 := (R (R (R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u23 23) u72 72) u87 87)
    have u14 := (R (R (R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u78 78) u87 87)
    have u27 := (R (R (R (R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87) u91 91)
    have u38 := (R (R (R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87) u102 102)
    have u46 := (R u45 (R u38 (R u14 (zu 45 0 [44,37,13] (by decide)) 14) 38) 45)
    have good : Claims4 f s13450 := ⟨⟨⟨⟨⟨XkB,(R u27 Xbk 27),Xil,Xuh⟩,⟨(R (R Xms u72 72) u87 87),XgA,Xhb,Xwi⟩,⟨Xii,Xkd,XbM,(R XuI u30 30)⟩,⟨XfG,XjP,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),(R Xxm u30 30)⟩⟩,⟨⟨Xmp,(R u92 Xjn 92),Xks,Xxw⟩,⟨(R u92 (R u76 XmN 76) 92),Xic,Xab,XtU⟩,⟨(R u92 XdO 92),XjN,XuQ,(R (R XuV u64 64) u128 128)⟩,⟨(R (R XdQ u72 72) u87 87),Xci,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72),(R XuL u30 30)⟩⟩,⟨⟨Xoo,Xkm,XcO,(R (R Xyx u23 23) u87 87)⟩,⟨XiQ,XfP,XhC,(R (R (R XtO u30 30) u64 64) u128 128)⟩,⟨(R (R XbS u81 81) u87 87),Xih,XvW,(R XsG u30 30)⟩,⟨(R u92 (R u76 XgD 76) 92),Xji,(R (R Xvt u23 23) u87 87),Xww⟩⟩,⟨⟨XmM,(R u38 XiT 38),Xbf,Xub⟩,⟨(R XhN u17 17),XiG,Xfx,(R (R XuM u64 64) u128 128)⟩,⟨XgC,Xet,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Xym u16 16) u64 64) u128 128)⟩,⟨Xbe,Xid,Xup,(R (R (R XsU u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨Xne,XbP,(R Xjz u128 128),(zp true [19,38,55] [] 0 0 (by decide))⟩,⟨XkX,(R u38 XhR 38),(R XhM u128 128),XsS⟩,⟨XiS,(R u109 Xin 109),XfY,(R XtL u30 30)⟩,⟨(R Xcj u23 23),Xan,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xwt u64 64) u128 128)⟩⟩,⟨⟨XkP,(R u92 XcP 92),(R XaT u90 90),(R (R Xun u23 23) u87 87)⟩,⟨(R u92 (R u76 XpH 76) 92),XeQ,(zb 6 0 (by decide)),Xzx⟩,⟨XgU,Xfs,XxH,(R (R (R XtN u16 16) u64 64) u128 128)⟩,⟨(R (R (R XgX u81 81) u90 90) u91 91),Xbj,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72),XtR⟩⟩,⟨⟨(R (R (zl 3 0 [2,1,7,11,19] (by decide)) u8 8) u12 12),XeB,(R (R Xgj u28 28) u64 64),(R (R XyZ u23 23) u87 87)⟩,⟨(R XaC u16 16),(R u107 XgY 107),Xiz,(R (R Xwj u64 64) u128 128)⟩,⟨Xcy,Xjw,XwA,(R (R Xvx u64 64) u128 128)⟩,⟨Xaq,XhS,Xxu,(R (R Xxt u64 64) u128 128)⟩⟩,⟨⟨Xpa,XiY,XjB,Xwx⟩,⟨(R XaV u81 81),(R u107 (R u76 Xjm 76) 107),XiL,Xuv⟩,⟨XjT,XhB,(R (R (R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87),(R Xzo u16 16)⟩,⟨XbI,XiM,(R (R Xtd u23 23) u87 87),(R (R (R Xxi u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨Xob,Xfi,XfQ,XxA⟩,⟨(R u76 XpA 76),Xbs,XhX,XtM⟩,⟨Xjx,(R u45 Xiu 45),Xjj,(R XsV u30 30)⟩,⟨(R (zl 23 0 [21,19,31,7,55] (by decide)) u8 8),Xcb,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R XsP u64 64) u128 128)⟩⟩,⟨⟨Xlt,Xjv,(R Xbw u90 90),(R (R Xtu u23 23) u87 87)⟩,⟨Xhi,XcW,XfN,(R (R XwY u64 64) u128 128)⟩,⟨(R u92 XhD 92),(R XiJ u128 128),Xye,XsY⟩,⟨(R u26 XhH 26),(R u38 XjH 38),Xtr,XzJ⟩⟩,⟨⟨(R u76 Xpw 76),Xam,(R (R XgK u28 28) u64 64),(R (R XuA u23 23) u87 87)⟩,⟨Xfa,Xkr,Xgy,XsJ⟩,⟨Xag,Xdb,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xzy u16 16) u30 30)⟩,⟨XiN,XiF,Xxc,(R XuH u30 30)⟩⟩,⟨⟨(R (R (R XqM u72 72) u78 78) u102 102),Xcq,Xkk,XyH⟩,⟨(R (R (R Xjp u81 81) u87 87) u91 91),XdD,XeO,(R XyB u16 16)⟩,⟨Xib,XfU,(R (R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87),(R Xyu u16 16)⟩,⟨(R Xcl u78 78),(R (zl 55 0 [54,53,51,63,23] (by decide)) u64 64),(R (R Xze u23 23) u87 87),(R (R Xwq u64 64) u128 128)⟩⟩⟩,⟨⟨⟨Xpf,(R XcH u91 91),(R u26 XjL 26),(R (R XsW u23 23) u87 87)⟩,⟨(R u107 (R u76 XrV 76) 107),(R u45 Xhf 45),(R Xhk u128 128),XuN⟩,⟨XaE,(R u109 Xjd 109),XkA,(R (R (R XtT u30 30) u64 64) u128 128)⟩,⟨XaF,XbG,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R XvG u64 64) u128 128)⟩⟩,⟨⟨XlT,Xes,(R u43 (R u27 (zu 58 0 [62,42,26] (by decide)) 27) 43),(R (R XtW u23 23) u87 87)⟩,⟨Xig,Xhw,XiX,(R (R XxQ u64 64) u128 128)⟩,⟨(R (R XiA u17 17) u23 23),XbZ,Xac,(R (R XyU u64 64) u128 128)⟩,⟨(R (R (R u26 XhU 26) u28 28) u30 30),XiC,(R (R Xtc u23 23) u87 87),XwO⟩⟩,⟨⟨Xou,XgH,(R u92 XaB 92),XsA⟩,⟨Xdj,XhV,Xcx,XzA⟩,⟨XaP,XdM,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R XvF u16 16) u30 30)⟩,⟨Xaz,(R Xhg u87 87),XyR,(R (R XtJ u64 64) u128 128)⟩⟩,⟨⟨(R (R (R Xrj u72 72) u78 78) u102 102),(R u38 Xdn 38),(R (R (R XdT u30 30) u46 46) u64 64),XzF⟩,⟨(R (R (R XjZ u81 81) u87 87) u91 91),Xek,XfF,(R (R (R Xwy u16 16) u64 64) u128 128)⟩,⟨XeP,Xgx,(R (R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87),Xut⟩,⟨(R u27 XaI 27),Xkc,XyI,(R (R Xzd u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨XmK,XdR,Xbd,XvZ⟩,⟨(R (R Xqs u72 72) u87 87),XbT,XjO,XsF⟩,⟨Xbb,XaA,XgW,XwD⟩,⟨XdI,Xfm,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),XyY⟩⟩,⟨⟨Xoh,XbY,Xaj,(R (R Xxe u23 23) u87 87)⟩,⟨(R u92 (R u76 XqI 76) 92),XdA,(zb 3 0 (by decide)),(R (R Xur u64 64) u128 128)⟩,⟨Xgs,(R (R Xfj u16 16) u46 46),Xvp,(R (R XyE u64 64) u128 128)⟩,⟨Xja,XeW,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72),XwF⟩⟩,⟨⟨Xqy,XfT,XfB,(R (R Xtx u23 23) u87 87)⟩,⟨(R (R (R (R u14 Xju 14) u16 16) u30 30) u46 46),Xis,Xko,(R (R (R XvN u30 30) u64 64) u128 128)⟩,⟨(R (R XeE u81 81) u87 87),(R u113 (R (R XbD u81 81) u97 97) 113),Xzz,(R (R (R Xux u30 30) u64 64) u128 128)⟩,⟨(R u92 Xjl 92),(R XbU u102 102),(R (R Xxp u23 23) u87 87),(R (R XuZ u64 64) u128 128)⟩⟩,⟨⟨XoE,(R (R u38 XbF 38) u46 46),Xgo,Xzw⟩,⟨XcI,(R u107 (R u76 Xbv 76) 107),Xia,(R (R Xts u64 64) u128 128)⟩,⟨XbW,XgS,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),(R XtP u16 16)⟩,⟨XdK,XdB,XzM,(R (R (R Xyp u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨XoX,(R u27 Xey 27),Xkh,Xvh⟩,⟨Xna,XcD,(R Xkv u128 128),Xyk⟩,⟨XbE,Xkj,XiD,Xxz⟩,⟨(R (R (zl 23 0 [22,21,19,7,55] (by decide)) u8 8) u23 23),Xfw,(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),(R XuY u30 30)⟩⟩,⟨⟨XmV,(R u92 XfD 92),(R Xdu u90 90),(R (R Xwg u23 23) u87 87)⟩,⟨(R u92 (R u76 XrF 76) 92),Xhn,(zb 6 4 (by decide)),XsM⟩,⟨(R u92 XjF 92),(R XhW u128 128),Xab,(R XvL u30 30)⟩,⟨(R (R (R XjJ u81 81) u90 90) u91 91),XdP,(R (R Xwb u23 23) u87 87),(R (R XvP u64 64) u128 128)⟩⟩,⟨⟨(R (zl 3 0 [2,1,7,19,35] (by decide)) u8 8),Xcw,(R (R XiP u28 28) u64 64),(R (R XtY u23 23) u87 87)⟩,⟨XgR,XjK,(zb 18 4 (by decide)),(R (R XwN u64 64) u128 128)⟩,⟨Xfo,Xcg,Xyg,(R (R Xxs u64 64) u128 128)⟩,⟨(R XcM u30 30),Xkz,XxO,(R (R Xug u64 64) u128 128)⟩⟩,⟨⟨Xrb,XbL,Xcm,Xtj⟩,⟨(R (R Xdx u81 81) u90 90),XcN,Xbx,(R Xwo u30 30)⟩,⟨Xao,Xkn,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Xwh u16 16) u64 64) u128 128)⟩,⟨Xeq,XbA,XuU,(R (R (R XyQ u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R u65 XoH 65) u81 81) u97 97),XhK,Xit,Xzm⟩,⟨(R u76 Xry 76),(R (R Xea u72 72) u102 102),(R Xdw u64 64),XvK⟩,⟨(R u92 Xch 92),(R u45 Xbl 45),XbV,XwI⟩,⟨XeX,XcT,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R XuE u64 64) u128 128)⟩⟩,⟨⟨Xpo,XfL,Xed,(R (R Xvo u23 23) u87 87)⟩,⟨(R u45 (R u14 (zu 12 0 [13,14,44] (by decide)) 14) 45),Xbc,Xbh,XyJ⟩,⟨Xkp,Xee,Xth,XuO⟩,⟨(R u26 Xkq 26),XhF,Xxg,Xwm⟩⟩,⟨⟨(R u76 XnW 76),Xfv,(R u92 Xce 92),(R (R Xwu u23 23) u87 87)⟩,⟨Xhz,Xai,Xjg,Xwv⟩,⟨XcC,XfM,(R (R (R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87),(R XsN u16 16)⟩,⟨Xej,Xbt,XyL,(R XwC u30 30)⟩⟩,⟨⟨(R (R Xlo u72 72) u102 102),Xff,XaK,XtF⟩,⟨(R (R (R Xca u81 81) u87 87) u91 91),Xgi,Xhm,(R Xvu u16 16)⟩,⟨Xby,Xiy,(R (R (R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87),(R (R (R Xtv u16 16) u64 64) u128 128)⟩,⟨(R (R XeY u78 78) u90 90),(R Xjr u64 64),(R (R Xuc u23 23) u87 87),(R (R Xyb u64 64) u128 128)⟩⟩⟩,⟨⟨⟨Xrg,XaU,Xct,Xzf⟩,⟨(R u107 (R u76 XmG 76) 107),(R u109 XjU 109),(R XjY u128 128),Xvn⟩,⟨Xdd,(R u109 XbQ 109),Xus,(R (R XxU u64 64) u128 128)⟩,⟨(R (R Xdf u72 72) u87 87),Xeo,(R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Xzj u30 30) u64 64) u128 128)⟩⟩,⟨⟨XnO,XjD,Xhh,(R (R Xta u23 23) u87 87)⟩,⟨XaZ,Xkg,XgT,(R (R Xyl u64 64) u128 128)⟩,⟨XdW,XeL,Xvz,(R XtV u30 30)⟩,⟨(R (R (R u26 XaR 26) u28 28) u30 30),Xbp,(R (R XwP u23 23) u87 87),(R (R Xyy u64 64) u128 128)⟩⟩,⟨⟨XqB,(R u45 (R u38 (zu 36 0 [37,38,44] (by decide)) 38) 45),(R Xda u128 128),Xuu⟩,⟨(R u76 XfS 76),XaS,Xfn,XsQ⟩,⟨Xdp,Xgq,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Xzh u16 16) u64 64) u128 128)⟩,⟨XcY,(R XjV u87 87),XtS,(R (R XvI u64 64) u128 128)⟩⟩,⟨⟨(R (R (zl 6 0 [7,4,2,22,38] (by decide)) u8 8) u23 23),(R u38 XfW 38),(R (R (R Xgw u30 30) u46 46) u64 64),XwH⟩,⟨Xau,Xjt,Xik,(R XwW u30 30)⟩,⟨Xka,Xjf,(R (R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87),XxX⟩,⟨Xad,Xay,XtG,Xad⟩⟩⟩⟩,⟨⟨⟨⟨XoB,(R u27 Xgu 27),(R XbH u128 128),XsR⟩,⟨(R (R Xsi u72 72) u87 87),(R u38 XjS 38),Xcv,Xwz⟩,⟨XdG,XcZ,XjI,Xvg⟩,⟨Xep,XhP,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R XvS u64 64) u128 128)⟩⟩,⟨⟨Xqq,(R u92 Xhj 92),XcG,(R (R XvM u23 23) u87 87)⟩,⟨(R u92 (R u76 Xlf 76) 92),(R Xbz u46 46),(zb 3 2 (by decide)),(R (R Xwr u64 64) u128 128)⟩,⟨(R u92 XbK 92),(R (R (R XhL u16 16) u46 46) u64 64),XyX,(R (R (R XtH u30 30) u64 64) u128 128)⟩,⟨(R u27 (R u26 XbN 26) 27),Xht,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u72 72),Xvk⟩⟩,⟨⟨Xss,Xix,(R Xif u91 91),(R (R Xvr u23 23) u87 87)⟩,⟨(R (R (R (R u14 Xcf 14) u16 16) u30 30) u46 46),Xjb,XaN,(R (R XwL u64 64) u128 128)⟩,⟨(R Xhc u81 81),Xem,XsO,(R (R Xtf u64 64) u128 128)⟩,⟨(R u92 (R u76 XbX 76) 92),(R Xhd u102 102),(R (R Xzc u23 23) u87 87),XwT⟩⟩,⟨⟨Xle,XeV,Xer,XsK⟩,⟨(R (R Xfu u81 81) u90 90),Xec,Xdz,(R (R Xxh u64 64) u128 128)⟩,⟨XeG,XjE,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R XvO u16 16) u64 64) u128 128)⟩,⟨Xgn,Xgh,XsE,(R (R (R Xtt u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨XnB,XjM,XaH,XyM⟩,⟨XlD,Xdq,(R Xal u128 128),Xvi⟩,⟨Xen,XaJ,Xbq,XxS⟩,⟨(R (R (zl 23 0 [22,21,31,7,55] (by decide)) u8 8) u23 23),XhZ,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),(R XwS u30 30)⟩⟩,⟨⟨XoO,(R u92 Xba 92),(R Xgb u90 90),(R (R XwK u23 23) u87 87)⟩,⟨(R u92 (R u76 Xmm 76) 92),Xkb,XaD,Xyf⟩,⟨(R u92 Xcp 92),(R Xdv u128 128),Xuz,(R (R Xum u64 64) u128 128)⟩,⟨(R (R Xcr u81 81) u90 90),Xgt,XzD,(R XxD u30 30)⟩⟩,⟨⟨(R (R (zl 3 0 [2,7,11,19,35] (by decide)) u8 8) u12 12),XhO,(R XbC u28 28),(R (R XxJ u23 23) u87 87)⟩,⟨XjC,Xcs,Xbo,(R (R (R XxK u16 16) u64 64) u128 128)⟩,⟨XhQ,Xhr,Xtl,(R Xue u16 16)⟩,⟨XaW,(R XaQ u23 23),XzB,(R XvY u30 30)⟩⟩,⟨⟨(R u38 (R u14 XkJ 14) 38),XgV,XeZ,Xva⟩,⟨(R (R Xge u81 81) u90 90),Xie,Xeh,XuS⟩,⟨XcK,XaM,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R XsZ u16 16) u30 30)⟩,⟨(R (R XgP u78 78) u90 90),Xei,(R (R XtC u23 23) u87 87),(R (R XxT u64 64) u128 128)⟩⟩⟩,⟨⟨⟨XqL,(R (R Xkt u87 87) u91 91),(R u26 XbO 26),Xwf⟩,⟨(R (R Xmd u78 78) u90 90),(R (R Xjk u72 72) u102 102),(R XiK u64 64),Xzn⟩,⟨XeU,(R u45 XdS 45),XeF,(R (R Xyr u64 64) u128 128)⟩,⟨Xhv,Xgm,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72),Xtm⟩⟩,⟨⟨bk1.2.1.2.1.2.2,(R (R XdL u97 97) u102 102),XgF,(R (R Xxl u23 23) u87 87)⟩,⟨(R u45 (R u14 (zu 12 0 [13,28,44] (by decide)) 14) 45),XdJ,XdN,Xui⟩,⟨(R (R Xdm u17 17) u23 23),(R u49 (R (R XgG u17 17) u33 33) 49),XuX,(R (R XwJ u64 64) u128 128)⟩,⟨(R u26 Xah 26),Xdo,(R (R Xwn u23 23) u87 87),(R (R XxZ u64 64) u128 128)⟩⟩,⟨⟨(R Xqd u72 72),Xdy,(R u92 XeS 92),Xuo⟩,⟨(R u76 Xkl 76),XcF,XeD,Xti⟩,⟨Xfp,Xip,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),(R Xtk u16 16)⟩,⟨XgJ,Xeb,XtK,(R (R (R Xyi u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R (R (R Xnk u72 72) u78 78) u102 102),XhE,XfR,Xul⟩,⟨(R (R XeN u81 81) u87 87),XiO,Xav,(R Xxq u16 16)⟩,⟨XgI,Xbn,(R (R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87),(R (R (R Xwk u16 16) u64 64) u128 128)⟩,⟨(R (R Xhx u78 78) u90 90),XeR,(R (R XvU u23 23) u87 87),(R (R XyD u64 64) u128 128)⟩⟩⟩,⟨⟨⟨XpN,(R (R (R Xgc u28 28) u30 30) u64 64),Xfh,Xud⟩,⟨(R u107 (R u76 Xow 76) 107),(R u109 XcL 109),(R Xat u128 128),Xxj⟩,⟨(R u92 Xiq 92),(R u109 Xez 109),Xwl,(R (R Xyc u64 64) u128 128)⟩,⟨(R XfO u87 87),XgN,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R (zp false [18,53,63] [] 0 0 (by decide)) u64 64) u128 128)⟩⟩,⟨⟨XpX,Xfb,XjW,(R (R XuR u23 23) u87 87)⟩,⟨XdE,XaG,Xco,(R (R Xtp u64 64) u128 128)⟩,⟨Xgz,Xas,Xzg,(R (R Xzs u64 64) u128 128)⟩,⟨(R u27 Xds 27),XdY,(R (R Xyz u23 23) u87 87),(R Xzb u30 30)⟩⟩,⟨⟨Xsw,(R u38 Xij 38),XfK,XyA⟩,⟨(R (R Xiw u72 72) u78 78),(R u107 (R u76 Xdt 76) 107),(zb 23 4 (by decide)),(R (R XuF u64 64) u128 128)⟩,⟨XfZ,XiW,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),(R Xuj u16 16)⟩,⟨XfI,(R Xap u87 87),XxF,(R (R Xzl u64 64) u128 128)⟩⟩,⟨⟨XpQ,(R u38 XiB 38),(R (R (R Xje u30 30) u46 46) u64 64),Xvm⟩,⟨XcS,Xcd,Xhu,(R (R XvC u64 64) u128 128)⟩,⟨Xaw,XbR,(R (R (R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87),(R Xyw u30 30)⟩,⟨Xae,XcX,XvD,Xae⟩⟩⟩⟩,⟨⟨⟨⟨Xlc,(R u27 Xjc 27),(R XgO u128 128),(zp true [19,35,55] [] 0 0 (by decide))⟩,⟨(R (R XkQ u72 72) u87 87),(R u38 Xcz 38),(R Xfk u128 128),XwX⟩,⟨Xgl,XfJ,XhG,(R (R Xxd u64 64) u128 128)⟩,⟨(R (R (zl 23 0 [22,21,19,31,7] (by decide)) u8 8) u23 23),Xkx,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72),(R XxI u30 30)⟩⟩,⟨⟨Xsh,(R u92 XjX 92),Xfr,(R (R XxB u23 23) u87 87)⟩,⟨(R u92 (R u76 Xpc 76) 92),Xjq,XiR,(R (R Xyd u64 64) u128 128)⟩,⟨(R u92 Xeu 92),(R (R (R Xku u16 16) u46 46) u64 64),XvR,(R (R Xto u16 16) u30 30)⟩,⟨(R (R (R Xew u81 81) u90 90) u91 91),Xde,(R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xxf u64 64) u128 128)⟩⟩,⟨⟨XkW,Xbm,XaY,(R (R Xxn u23 23) u87 87)⟩,⟨(R (R (R (R u14 XeT 14) u16 16) u30 30) u46 46),Xex,Xdl,(R (R Xyt u64 64) u128 128)⟩,⟨(R (R XjR u81 81) u87 87),XgL,XuD,(R (R XuW u64 64) u128 128)⟩,⟨(R u92 (R u76 XeJ 76) 92),(R XcA u102 102),XwU,XvB⟩⟩,⟨⟨Xnf,(zu 38 0 [39,54,6] (by decide)),XgQ,XuC⟩,⟨(R (R XhY u81 81) u90 90),(R u107 (R u76 XgE 76) 107),Xgg,XsB⟩,⟨Xhe,Xfc,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R XxC u16 16) u30 30)⟩,⟨XiV,(zu 55 0 [54,39,23] (by decide)),Xuw,(R (R (R Xvl u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨XpE,Xcu,Xdh,XvJ⟩,⟨(R u26 (R u14 Xny 14) 26),XiE,(R Xft u128 128),XyN⟩,⟨XgM,Xdi,XdZ,(R (R XzG u64 64) u128 128)⟩,⟨(R (R (zl 23 0 [22,19,31,7,55] (by decide)) u8 8) u23 23),Xgf,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R XyF u30 30) u64 64) u128 128)⟩⟩,⟨⟨XqR,(R XdF u128 128),(R XiH u90 90),(R (R Xys u23 23) u87 87)⟩,⟨(R u76 XeK 76),Xax,Xdc,(R (R Xvb u64 64) u128 128)⟩,⟨Xfe,(R Xgd u128 128),Xws,(R (R XzI u64 64) u128 128)⟩,⟨(R (R Xfg u81 81) u91 91),(R u38 Xev 38),XsT,(R (R (R Xzq u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R (R (zl 3 0 [1,7,11,19,35] (by decide)) u8 8) u12 12),Xkw,(R (R Xel u28 28) u64 64),(R (R XsI u23 23) u87 87)⟩,⟨Xcn,XhI,XdV,Xzu⟩,⟨Xky,Xke,Xxa,(R XvV u16 16)⟩,⟨XdC,Xdr,Xyj,(R XxN u30 30)⟩⟩,⟨⟨(R (R XoI u72 72) u78 78),XjG,Xhy,XwV⟩,⟨(R (R Xef u17 17) u23 23),(R (R u45 XaX 45) u46 46),Xaa,(R (R XwQ u64 64) u128 128)⟩,⟨Xfy,Xdk,(R (R (R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87),(R (R (R (R XuP u16 16) u30 30) u64 64) u128 128)⟩,⟨(R (R XjA u78 78) u90 90),(zu 55 0 [51,39,23] (by decide)),(R (R Xxr u23 23) u87 87),(R (R XsD u64 64) u128 128)⟩⟩⟩,⟨⟨⟨Xni,(R (R Xak u87 87) u91 91),(R u26 XgZ 26),(R (R XzH u23 23) u87 87)⟩,⟨(R u43 (R u27 (zu 10 0 [14,26,42] (by decide)) 27) 43),(R (R XeH u72 72) u102 102),(R XeM u128 128),XsX⟩,⟨Xhs,(R u45 Xgv 45),XcB,(R XyS u30 30)⟩,⟨Xkf,XiU,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72),Xvd⟩⟩,⟨⟨Xrn,(R (R Xgp u97 97) u102 102),(R u43 (R u27 (zu 58 0 [59,42,26] (by decide)) 27) 43),(R (R XyV u23 23) u87 87)⟩,⟨XfC,Xck,Xgr,(R (R Xwa u64 64) u128 128)⟩,⟨(R (R XfV u17 17) u23 23),Xjo,XwR,Xxk⟩,⟨(R u26 XcE 26),XfX,(R (R Xya u23 23) u87 87),(R (R Xtb u64 64) u128 128)⟩⟩,⟨⟨XmF,Xeg,(R u92 Xhq 92),XzK⟩,⟨(R u76 XaL 76),Xfq,XjQ,XyG⟩,⟨XhT,Xbg,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R XwZ u16 16) u64 64) u128 128)⟩,⟨Xjs,(R XeI u87 87),Xyq,(R (R Xvf u64 64) u128 128)⟩⟩,⟨⟨(R (R Xpi u78 78) u102 102),XaO,Xiv,Xwe⟩,⟨(R (R Xhl u81 81) u91 91),XbB,XcU,(R XsL u16 16)⟩,⟨Xcc,XdU,(R (R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87),(R (R (R XzO u16 16) u64 64) u128 128)⟩,⟨Xki,Xho,(R (R XxM u23 23) u87 87),(R (R Xvw u64 64) u128 128)⟩⟩⟩,⟨⟨⟨XrK,(R (R (R (R XiI u16 16) u28 28) u30 30) u64 64),XhJ,XvE⟩,⟨XqC,(R u109 Xfz 109),XcR,XyT⟩,⟨Xbi,(R u109 Xha 109),XxW,Xte⟩,⟨(R (R Xir u72 72) u87 87),Xjy,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R XzC u64 64) u128 128)⟩⟩,⟨⟨Xmy,(R XhA u97 97),Xar,(R (R XwM u23 23) u87 87)⟩,⟨Xgk,Xdg,Xfd,(R (R (R XyO u30 30) u64 64) u128 128)⟩,⟨(R (R Xjh u81 81) u87 87),XcQ,Xuf,(R XzN u30 30)⟩,⟨(R (R u27 Xbu 27) u28 28),XgB,(R (R Xtz u23 23) u87 87),(R (R (R Xua u30 30) u64 64) u128 128)⟩⟩,⟨⟨XkE,(R u38 XdH 38),Xio,XtA⟩,⟨(R u26 Xfl 26),Xga,XcJ,(R (R (R Xxx u30 30) u64 64) u128 128)⟩,⟨Xbr,XbJ,(R (R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u23 23) u72 72) u87 87),(R XuJ u16 16)⟩,⟨Xim,XfA,Xzr,(R (R (R Xwd u30 30) u64 64) u128 128)⟩⟩,⟨⟨XrM,XdX,XeA,Xuq⟩,⟨XfE,Xhp,XiZ,(R (R XxP u64 64) u128 128)⟩,⟨XcV,XeC,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),(R (R Xvq u64 64) u128 128)⟩,⟨(R u27 Xaf 27),XfH,Xxv,(R u27 Xaf 27)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p13450 ok13450)
