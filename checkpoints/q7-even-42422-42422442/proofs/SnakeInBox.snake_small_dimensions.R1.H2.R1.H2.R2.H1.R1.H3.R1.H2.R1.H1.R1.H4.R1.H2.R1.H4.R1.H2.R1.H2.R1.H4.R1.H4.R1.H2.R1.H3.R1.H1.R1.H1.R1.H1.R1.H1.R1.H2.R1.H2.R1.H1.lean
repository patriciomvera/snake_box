import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s25350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 7527091336166825705524) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323533) (lf 1062972121565462608) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 134151156957240) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 110512261243017) (lf 8264916047727113371672) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766697) (lf 1004384089891045384) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023641) (lf 107761266884616) (lf 2023641) (lf 2023641)) (node (lf 139104664461493) (lf 107763145932836) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422724115) (lf 136350046027806) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161174) (lf 950356288330924052) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12986944728738600517712) (lf 1062952875548573708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902529118) (lf 855781789896474674) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191075032088930599054) (lf 109962706092076) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691421873) (lf 1004410480452206634) (lf 106115691421873) (lf 106115691421873)) (node (lf 66528037642313) (lf 7010564470111323176980) (lf 66528037642313) (lf 66528037642313)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 15704883371) (lf 9371954894725486215220) (lf 15704883371) (lf 15704883371)) (node (lf 8781650092566125297862) (lf 15972810835) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788374758) (lf 1062977066146562152) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7453250302387237781643) (lf 100065759117336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 1062972116733624328) (lf 133602945163411) (lf 133602945163411)) (node (lf 8120901705) (lf 801728703997820940) (lf 8120901705) (lf 8120901705)) (node (lf 17114783987) (lf 846773498377797674) (lf 17114783987) (lf 17114783987))) (node (node (lf 98966046916740) (lf 98967321215016) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524279119897) (lf 14161510560) (lf 66524279119897) (lf 66524279119897)) (node (lf 942187) (lf 6493992582353198022670) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 12751192120) (lf 3293443) (lf 3293443))) (node (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (node (lf 112163609419908) (lf 1004417077924724784) (lf 112163609419908) (lf 112163609419908)) (node (lf 136905372803301) (lf 801730904363253796) (lf 136905372803301) (lf 136905372803301)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 131954281152576) (lf 103915460059301) (lf 103915460059301)) (node (lf 132505178595529) (lf 8781316786604770230280) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 7010528450110397169700) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 13892706443) (lf 7600815249972386922526) (lf 13892706443) (lf 13892706443)) (node (lf 64324987297813) (lf 122608164110348) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 9002749775282748817420) (lf 2056413) (lf 2056413)) (node (lf 136905708437720) (lf 855787294702420010) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282159239) (lf 8265060171711282511912) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472877) (lf 122608164306980) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315693605) (lf 1071944682177413140) (lf 7315693605) (lf 7315693605)) (lf 3293455)) (node (node (lf 1324087979945549830) (lf 123158187999296) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 99135754527527676485877828) (lf 14161510456) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 1098969579281874982) (lf 1925227) (lf 1925227)) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 6641539518842936737816) (lf 40134926082057) (lf 40134926082057)) (node (lf 6936768500368374268044) (lf 139651802185806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1990867) (lf 6494001586253917896712) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 8707664933691781955620) (lf 2007157) (lf 2007157))) (node (node (lf 11879424137) (lf 131951999451166) (lf 11879424137) (lf 11879424137)) (node (lf 9002857884217955877012) (lf 122608164126734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369933) (lf 7674638245168773726220) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065756252) (lf 1062946276330897456) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 86871821664394) (lf 9371954888128416448552) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823216672799) (lf 116009617260582) (lf 69823216672799) (lf 69823216672799)) (node (lf 7449944167) (lf 8781397857995132813332) (lf 7449944167) (lf 7449944167)) (lf 3408159)) (node (node (lf 31339370061863) (lf 136353267253326) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893214411) (lf 129757338894444) (lf 13893214411) (lf 13893214411)) (node (lf 68727060930637) (lf 936845490254381104) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)))) (node (node (node (node (lf 1161938600137375748) (lf 3309923) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128104447402121) (lf 8855256909476329340980) (lf 128104447402121) (lf 128104447402121)) (node (lf 8117504253868195217548) (lf 1062977070374420584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167084) (lf 114361827065936) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2885787659) (lf 109961363914776) (lf 2885787659) (lf 2885787659)) (node (lf 132504104607917) (lf 1004396184519131144) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728663) (lf 6051198665889813790732) (lf 1728663) (lf 1728663)) (node (lf 1135041812513980596) (lf 129753378816036) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013756563) (lf 94569274638376) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 950367283447365652) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457315920) (lf 104463000387596) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204578889919) (lf 855787295239290930) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191210140077751713934) (lf 123156845821996) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 869299194305052832) (lf 1099000916034355242) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 108807751488355205487820872) (lf 1071938082557067284) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3326251))) (node (node (node (lf 2483200005) (lf 3195253) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 112162400469046) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 720652915320127496) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 15839002732) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5167751181) (lf 112160387203096) (lf 5167751181) (lf 5167751181)) (node (lf 133052988022930) (lf 1099000913752653832) (lf 133052988022930) (lf 133052988022930)) (node (lf 16711950553) (lf 936836692819181580) (lf 16711950553) (lf 16711950553)) (node (lf 16577781943) (lf 96768432144426) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 100066832859176) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 1310803) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 1071934784022183950) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 15972810808) (lf 3514795) (lf 3514795))) (node (node (lf 10773348923201055662084) (lf 105565330604086) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 5302198343) (lf 1071979318672736304) (lf 5302198343) (lf 5302198343)) (node (lf 136904835899561) (lf 1044925284241702948) (lf 136904835899561) (lf 136904835899561)) (lf 3522871))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884139) (lf 113263120072776) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174948559) (lf 792721504474628104) (lf 16174948559) (lf 16174948559)) (node (lf 132507057856689) (lf 6567833613938326896676) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 927828394254614662) (lf 94568603549726) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702859460787) (lf 1044957718492545036) (lf 134702859460787) (lf 134702859460787)) (node (lf 1826971) (lf 6494019602851450667020) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 9002866885365735079978) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028832560988168) (lf 113260972589096) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138551351550124) (lf 950373881590972452) (lf 138551351550124) (lf 138551351550124)) (node (lf 15906709733) (lf 6493992585651732906004) (lf 15906709733) (lf 15906709733)) (lf 3277077)) (node (node (lf 100616656707719) (lf 139650862661696) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035269) (lf 127557509644344) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 93469226237994) (lf 7449960491) (lf 7449960491)) (lf 3178821))) (node (node (node (lf 79791760605869319544422404) (lf 9150296712871999160344) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488437388) (lf 139653010145376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 974937) (lf 765686707202113544) (lf 974937) (lf 974937)) (node (lf 68727597867061) (lf 855774093315080228) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14027202701) (lf 6715425577628246376478) (lf 14027202701) (lf 14027202701)) (node (lf 31339772796967) (lf 1004417075643023374) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980386013) (lf 801717703244398604) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180221) (lf 936852088397889584) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 19059671060) (lf 105564659515436) (lf 19059671060) (lf 19059671060)) (node (lf 140200551833759) (lf 950367284655325222) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577798375) (lf 846770198366470164) (lf 16577798375) (lf 16577798375)) (lf 3522847)) (node (node (lf 57728185999399) (lf 2064508) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053955576194228362) (lf 1728700) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 110016824881924623630630956) (lf 11812470832) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 792726454291169416) (lf 109963242962996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854109071898083468) (lf 15570108499) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007367613317292) (lf 1540256) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403029131) (lf 131951596797976) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 116007603994632) (lf 16174686377) (lf 16174686377)) (node (lf 2023623) (lf 7010429357724455305228) (lf 2023623) (lf 2023623)) (node (lf 8121147447) (lf 8560081975002093977638) (lf 8121147447) (lf 8121147447))) (node (node (lf 3556974613) (lf 109962437656616) (lf 3556974613) (lf 3556974613)) (node (lf 35737953558553) (lf 1071972719723921428) (lf 35737953558553) (lf 35737953558553)) (node (lf 1013431976714764448) (lf 720657313769357326) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1148555359906676926) (lf 129754318340146) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12953329823) (lf 9150593961442522431532) (lf 12953329823) (lf 12953329823)) (node (lf 106115489988768) (lf 1004400585250062384) (lf 106115489988768) (lf 106115489988768)) (node (lf 108807751488355205487591464) (lf 12617678868) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3326257))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 131953610063926) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 846753704886501384) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856716849) (lf 747687701855387684) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11610988677) (lf 131951596797976) (lf 11610988677) (lf 11610988677)) (node (lf 31339638579221) (lf 1004384090159480844) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711884953) (lf 10738565132) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164312) (lf 8707664936990316838954) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893331) (lf 7527172394363048755240) (lf 10268893331) (lf 10268893331)) (node (lf 4228276267) (lf 1004393987374891044) (lf 4228276267) (lf 4228276267)) (node (lf 133056612319460) (lf 765699907515662356) (lf 133056612319460) (lf 133056612319460)) (node (lf 3293449) (lf 936856487249707076) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 1490998) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893165191) (lf 116010422566962) (lf 13893165191) (lf 13893165191)) (node (lf 132506789159081) (lf 765703206855852070) (lf 132506789159081) (lf 132506789159081)) (lf 3391803))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 139651399532616) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101206733) (lf 936836692550746120) (lf 15101206733) (lf 15101206733)) (node (lf 1085498367650955440) (lf 7231916400593078714404) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14026924173) (lf 98966650126366) (lf 14026924173) (lf 14026924173)) (node (lf 103915996881045) (lf 950340894765252622) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056395) (lf 7010528436916257636364) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 7010564485504485965872) (lf 1040507) (lf 1040507))) (node (node (lf 720660063086346376) (lf 9371873823335123632168) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362592287) (lf 1062972118612672548) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 7010501419716539875348) (lf 16443613413) (lf 16443613413)) (lf 3408153)) (node (node (lf 126455112851590) (lf 123158724870216) (lf 126455112851590) (lf 126455112851590)) (node (lf 128107668971721) (lf 130856044576824) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846266603) (lf 1044928582776586282) (lf 16846266603) (lf 16846266603)) (lf 3293509))) (node (node (node (lf 11342520455) (lf 7379454317788934766616) (lf 11342520455) (lf 11342520455)) (node (lf 62126769446957) (lf 138555109113976) (lf 62126769446957) (lf 62126769446957)) (node (lf 778263) (lf 7010555456314998652936) (lf 778263) (lf 778263)) (node (lf 13724936101522781798452) (lf 1098968476816965668) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14027202721) (lf 8264961087021922041886) (lf 14027202721) (lf 14027202721)) (node (lf 93696104730989123407757334) (lf 1062972117136277518) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 97865930522636) (lf 778319) (lf 778319)) (node (lf 139104127525053) (lf 9002866888664269963312) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1288081172555022350) (lf 138550008840236) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 139650863194270) (lf 1062965521677123622) (lf 139650863194270) (lf 139650863194270)) (node (lf 16040911015) (lf 6567833605142233874452) (lf 16040911015) (lf 16040911015)) (lf 3309861)) (node (node (lf 57727649128485) (lf 138553498501216) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162629) (lf 14966833214) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873069) (lf 1044932980823097394) (lf 132507057873069) (lf 132507057873069)) (lf 3539291)))) (node (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 1044931881915941000) (lf 131953475846196) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100949364644900102929465358) (lf 1099008065611399276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735783) (lf 13154648132) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11476787339) (lf 7527082313574408159256) (lf 11476787339) (lf 11476787339)) (node (lf 7717969971) (lf 950367282642059272) (lf 7717969971) (lf 7717969971)) (node (lf 1777753) (lf 738678309214519308) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 11140530214) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516071190661) (lf 136350717116456) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542185) (lf 122606956314666) (lf 35737953542185) (lf 35737953542185)) (node (lf 876645) (lf 792721504877281294) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 129754989428792) (lf 3187075) (lf 3187075))) (node (node (lf 15100813465) (lf 109963242962996) (lf 15100813465) (lf 15100813465)) (node (lf 1459221259950268420) (lf 122608164405296) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 132506789404841) (lf 134150351650836) (lf 132506789404841) (lf 132506789404841)) (lf 3277107))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 9372026953419035902006) (lf 59926672416805) (lf 59926672416805)) (node (lf 62128917192781) (lf 639585917635510280) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 6494019616045590200356) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 9150593950447406153752) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 1004399483322499084) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696389844770111562) (lf 738667308461096972) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 13872496543862660726840) (lf 855777391849963562) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10671546515) (lf 8855337967672552390696) (lf 10671546515) (lf 10671546515)) (node (lf 172631513350186) (lf 950357388916310052) (lf 172631513350186) (lf 172631513350186)) (node (lf 7047258181) (lf 103364831641620) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 114362363281476) (lf 3244301) (lf 3244301))) (node (node (lf 1026919682631073957) (lf 138550679928886) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729796874309) (lf 1044951123972915250) (lf 57729796874309) (lf 57729796874309)) (node (lf 8855486620552901755048) (lf 103365234393126) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 9298167931624653324364) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948553) (lf 10738532360) (lf 16174948553) (lf 16174948553)) (node (lf 16443662515) (lf 9002803831672416895012) (lf 16443662515) (lf 16443662515))) (node (node (lf 11879587983) (lf 112160789856286) (lf 11879587983) (lf 11879587983)) (node (lf 846776247694688404) (lf 1004396184921784334) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810525) (lf 792710503989641228) (lf 1810525) (lf 1810525)) (node (lf 17114816755) (lf 103365904629808) (lf 17114816755) (lf 17114816755))) (node (node (lf 972865490711134344) (lf 138549740404776) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823350956063) (lf 14966620196) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443547813) (lf 747678905762365460) (lf 16443547813) (lf 16443547813)) (lf 3440925)) (node (node (lf 26940786663461) (lf 131955086458956) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 116012436914256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 801737501433020464) (lf 16040943787) (lf 16040943787)) (lf 3490125))) (node (node (node (lf 92919001325701) (lf 94568200896536) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369155862660481064) (lf 116009617580070) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 103367511432038938879508502) (lf 7010564463514253410312) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664576181) (lf 1098981674178215972) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 936845490254889100) (lf 109961766567966) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 105015642742935) (lf 950349691261059092) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827023) (lf 1071933684510556172) (lf 1827023) (lf 1827023)) (node (lf 1139548160517701820) (lf 129754184122416) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 105014166282395) (lf 9150395803058917769260) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223028280) (lf 1004399485335765034) (lf 175926223028280) (lf 175926223028280)) (node (lf 1908841) (lf 8707655917696434176020) (lf 1908841) (lf 1908841)) (lf 3227943)) (node (node (lf 57728186064937) (lf 138555109113976) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114947084) (lf 1071972722945146948) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 104464342564920) (lf 132507057823949) (lf 132507057823949)) (lf 3440993))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 7600878312461798129716) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886822541) (lf 13959323728) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 1310776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379454317793297612932) (lf 9150359763266782461976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879686313) (lf 950349690455752712) (lf 11879686313) (lf 11879686313)) (node (lf 1777815) (lf 114358336749576) (lf 1777815) (lf 1777815)) (node (lf 1135043461982863588) (lf 114360215797796) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10403094675) (lf 138549069316126) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 950357387842568212) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12986944728738600517712) (lf 12617613324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 1062947375842525234) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140627843104918) (lf 8855337969871575646252) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421857) (lf 1004417077522071594) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642281) (lf 9002812830075578630164) (lf 66528037642281) (lf 66528037642281)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 128654404575370) (lf 105565330604086) (lf 128654404575370) (lf 128654404575370)) (node (lf 8191291231262545068174) (lf 15973638254) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080995317913796814) (lf 1099005863165591656) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1155085) (lf 8264961083723387158552) (lf 1155085) (lf 1155085)) (node (lf 100067639189650) (lf 1071972718918615048) (lf 100067639189650) (lf 100067639189650)) (node (lf 5973286937) (lf 87970325921804) (lf 5973286937) (lf 5973286937)) (node (lf 16577880247) (lf 7010555475006696325162) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966248267908) (lf 9150395800859894513704) (lf 98966248267908) (lf 98966248267908)) (node (lf 35737953443865) (lf 14966816928) (lf 35737953443865) (lf 35737953443865)) (node (lf 1594336947366314084) (lf 6494001589552452780046) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3318163) (lf 13959299128) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 136351522422836) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878649892996) (lf 1044957720908464176) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789388489) (lf 90170691354660) (lf 132506789388489) (lf 132506789388489)) (lf 3408183))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448521) (lf 738678308946083848) (lf 14027448521) (lf 14027448521)) (node (lf 132507192074449) (lf 8707628904894762926116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10671480967) (lf 92369580261406) (lf 10671480967) (lf 10671480967)) (node (lf 11363716797751741530132) (lf 950363984375562252) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810587) (lf 90169349013516) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 1062952877561839658) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1253401) (lf 8855355982071061905448) (lf 1253401) (lf 1253401)) (node (lf 139100905971885) (lf 950363985986175012) (lf 139100905971885) (lf 139100905971885)) (node (lf 7852564549) (lf 1098966279941685268) (lf 7852564549) (lf 7852564549)) (lf 3178773)) (node (node (lf 1324114369164148775) (lf 131954281152576) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 99135754527527676485877768) (lf 116011227922488) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 11141382182) (lf 7449976939) (lf 7449976939)) (lf 3506497))) (node (node (node (lf 9740061028098481635332) (lf 6715326495137909162008) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707709976289488486564) (lf 131956428636256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728659) (lf 747672308692598792) (lf 1728659) (lf 1728659)) (node (lf 68727597867123) (lf 9002812838871671652388) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14026907785) (lf 136350046027806) (lf 14026907785) (lf 14026907785)) (node (lf 1098981675319459988) (lf 1004407180038225934) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761933) (lf 8707655913298387664908) (lf 761933) (lf 761933)) (node (lf 1711436586065690716) (lf 1098975073886732336) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 6241296397) (lf 9372062974519473537064) (lf 6241296397) (lf 6241296397)) (node (lf 106115691372703) (lf 122606687027238) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047274535) (lf 6494019607249497178132) (lf 7047274535) (lf 7047274535)) (lf 3440927)) (node (node (lf 26940786663433) (lf 1835104) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772262603) (lf 130856045215854) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 1044931881311469616) (lf 68727060930605) (lf 68727060930605)) (lf 3490127)))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 9297978767246163886132) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707800064226900869260) (lf 1071984268823871592) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 127555966599272) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5033271307) (lf 112160387203096) (lf 5033271307) (lf 5033271307)) (node (lf 16174686381) (lf 950356287525617672) (lf 16174686381) (lf 16174686381)) (node (lf 1827015) (lf 6124985642184786214924) (lf 1827015) (lf 1827015)) (node (lf 1135043461982748852) (lf 134151425392676) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1220629) (lf 9150359772062875484200) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 1044951121959649300) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622460577) (lf 107761535320076) (lf 123709622460577) (lf 123709622460577)) (node (lf 140204578824383) (lf 12617924658) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10805829785) (lf 131952938975276) (lf 10805829785) (lf 10805829785)) (node (lf 106115624304816) (lf 14161362986) (lf 106115624304816) (lf 106115624304816)) (node (lf 108807751488355205487820840) (lf 1098959680723943444) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 8855355989767643299894) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 6124949611188743929864) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 15973220462) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270128132100) (lf 8265060162915189489688) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 133053122240658) (lf 14161084424) (lf 133053122240658) (lf 133053122240658)) (node (lf 15101272217) (lf 1044923083876270092) (lf 15101272217) (lf 15101272217)) (node (lf 2039929) (lf 801734195918815274) (lf 2039929) (lf 2039929))) (node (node (lf 2080563219) (lf 9150404808059149271080) (lf 2080563219) (lf 2080563219)) (node (lf 94300641436780481776877608) (lf 1728672) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1925351) (lf 9529917454) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 16375513144) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927599370608644) (lf 109963377180726) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 13893181639) (lf 1099000916437008432) (lf 13893181639) (lf 13893181639)) (node (lf 128108474212521) (lf 1062939682751217700) (lf 128108474212521) (lf 128108474212521)) (lf 3178809))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 131954818023496) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178579145) (lf 801728703729385480) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587504) (lf 792723698129174564) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9597722761) (lf 6641602572536254922782) (lf 9597722761) (lf 9597722761)) (node (lf 99517816152213) (lf 1062972117002059788) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728715) (lf 6567806579146423091212) (lf 1728715) (lf 1728715)) (node (lf 8523849851) (lf 9003074050948594499626) (lf 8523849851) (lf 8523849851))) (node (node (lf 84122774184073) (lf 8265069178910537269288) (lf 84122774184073) (lf 84122774184073)) (node (lf 138551150149804) (lf 1044951123033391140) (lf 138551150149804) (lf 138551150149804)) (node (lf 16443580645) (lf 6567779561946705330196) (lf 16443580645) (lf 16443580645)) (lf 3293461)) (node (node (lf 127005875314855) (lf 112163608428616) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455598217) (lf 127558314950712) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255266859) (lf 103365502828586) (lf 8255266859) (lf 8255266859)) (lf 3195205))) (node (node (node (lf 9740205152083657170950) (lf 9371657641756916432920) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1450033) (lf 136355548954736) (lf 1450033) (lf 1450033)) (node (lf 729111) (lf 846770197561163784) (lf 729111) (lf 729111)) (node (lf 66528306044981) (lf 936838887815708708) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 11879587977) (lf 98966650126366) (lf 11879587977) (lf 11879587977)) (node (lf 34638307680295) (lf 1044951121556996110) (lf 34638307680295) (lf 34638307680295)) (node (lf 16980353229) (lf 846774595876175884) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527069) (lf 1062952877964492848) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 19059671052) (lf 1409068) (lf 19059671052) (lf 19059671052)) (node (lf 105565935550622) (lf 1004410480183771174) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638257863) (lf 7010528441314304147476) (lf 15638257863) (lf 15638257863)) (lf 3178789)) (node (node (lf 57727112241161) (lf 2080894) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 1827004) (lf 1679437) (lf 1679437)) (node (lf 110016382146554406048989228) (lf 97867272749106) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 1044931881915957412) (lf 112162266251316) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 61028331806735) (lf 15570985064) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 1062953976402378814) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 138548666662936) (lf 11476770955) (lf 11476770955)) (node (lf 16174817457) (lf 122604673761288) (lf 16174817457) (lf 16174817457)) (node (lf 1630359) (lf 8707529812508821061644) (lf 1630359) (lf 1630359)) (node (lf 8523800691) (lf 96768163708966) (lf 8523800691) (lf 8523800691))) (node (node (lf 3556941829) (lf 112161460944936) (lf 3556941829) (lf 3556941829)) (node (lf 66524816023607) (lf 1098994317488193556) (lf 66524816023607) (lf 66524816023607)) (node (lf 1013431976714698912) (lf 666610813934665742) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1148553160883421374) (lf 134152364916786) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 15100813471) (lf 9150666019036560490540) (lf 15100813471) (lf 15100813471)) (node (lf 1613893) (lf 116010288349232) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 8707718968091217477652) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162419))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 136351656640566) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192783) (lf 720654014831771656) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 7674593222366639472676) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758472325) (lf 136349643374616) (lf 13758472325) (lf 13758472325)) (node (lf 64325255864371) (lf 122606285062156) (lf 64325255864371) (lf 64325255864371)) (node (lf 1117015867454455960) (lf 6272631652368769122316) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543863466164280) (lf 9002812842170206535722) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671562903) (lf 7600959370658021179432) (lf 10671562903) (lf 10671562903)) (node (lf 8254906411) (lf 1004396186398179364) (lf 8254906411) (lf 8254906411)) (node (lf 1876069) (lf 792721505279934484) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 16376103028) (lf 3326217) (lf 3326217))) (node (node (lf 125906229469349) (lf 123157516910646) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035941177416278150) (lf 116011094655026) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835670185) (lf 792724804620124198) (lf 136904835670185) (lf 136904835670185)) (lf 3440955))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511117) (lf 9372026963314640552008) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174948557) (lf 1044923083607834632) (lf 16174948557) (lf 16174948557)) (node (lf 1085497268139327664) (lf 7674638258362913259556) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10805698697) (lf 100066161770526) (lf 10805698697) (lf 10805698697)) (node (lf 134702859460773) (lf 122606285078542) (lf 134702859460773) (lf 134702859460773)) (node (lf 1663131) (lf 8707628891700623392780) (lf 1663131) (lf 1663131)) (node (lf 17114833147) (lf 8707664940288851722288) (lf 17114833147) (lf 17114833147))) (node (node (lf 7969714099905612644488) (lf 123156577386536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8523358271) (lf 1071972720797663268) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 8707601874500905631764) (lf 15906676933) (lf 15906676933)) (lf 3424537)) (node (node (lf 1035927981128999046) (lf 131954818023496) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560262142083443769540) (lf 1728568) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 1062942981286101034) (lf 15906726059) (lf 15906726059)) (lf 3342661))) (node (node (node (lf 10268778629) (lf 92369177608216) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446953) (lf 139654620758136) (lf 62126769446953) (lf 62126769446953)) (node (lf 974919) (lf 8560081958509419560968) (lf 974919) (lf 974919)) (node (lf 13724936103172250566708) (lf 11006312484) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 792721504878035080) (lf 9150404802561591132190) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 105015642841255) (lf 1071972719321268238) (lf 105015642841255) (lf 105015642841255)) (node (lf 1040479) (lf 103363488710668) (lf 1040479) (lf 1040479)) (node (lf 1139548161054703836) (lf 104465416306736) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1288081174635470870) (lf 139649520484396) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 139650796011678) (lf 1062972118746890278) (lf 139650796011678) (lf 139650796011678)) (node (lf 16577781927) (lf 792714902036152340) (lf 16577781927) (lf 16577781927)) (lf 3326245)) (node (node (lf 31338833158153) (lf 139653010145376) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388872717) (lf 1044951125180874820) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 1062947379332612146) (lf 139104127639725) (lf 139104127639725)) (lf 3318163)))) (node (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 15839420524) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 1044949473497514064) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 13624270987) (lf 98966247473176) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158069854226) (lf 1044951121154342920) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 6510288969) (lf 747685508469276684) (lf 6510288969) (lf 6510288969)) (node (lf 17114800375) (lf 12617826342) (lf 17114800375) (lf 17114800375))) (node (node (lf 810731505810817156) (lf 138549740404776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542169) (lf 122607358967856) (lf 35737953542169) (lf 35737953542169)) (node (lf 942181) (lf 87970460139534) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 134153036005432) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454617) (lf 112162266251316) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840344261) (lf 1004407182319927344) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915977) (lf 747687708834709540) (lf 136904835915977) (lf 136904835915977)) (lf 3309875))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 109964048269376) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192777) (lf 720657313366704136) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488242360368) (lf 6567806592340562624548) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1216014781350232070) (lf 92369580261406) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 31339638464533) (lf 1004400582834143244) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827037) (lf 846766899294666764) (lf 1827037) (lf 1827037)) (node (lf 13872496542763149099064) (lf 1062942977796014122) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12282159251) (lf 9371846801737359360040) (lf 12282159251) (lf 12282159251)) (node (lf 172631513251882) (lf 116009483042852) (lf 172631513251882) (lf 172631513251882)) (node (lf 7047258149) (lf 936836693356052500) (lf 7047258149) (lf 7047258149)) (node (lf 3293453) (lf 129755526299716) (lf 3293453) (lf 3293453))) (node (node (lf 1026915284316102788) (lf 139650191573046) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 44535120437257) (lf 1062965522482430002) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 936839992696242214) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 131955220676686) (lf 130304812884133) (lf 130304812884133)) (node (lf 16175079633) (lf 6493992579054663139336) (lf 16175079633) (lf 16175079633)) (node (lf 16577880243) (lf 96768029491236) (lf 16577880243) (lf 16577880243))) (node (node (lf 14027071631) (lf 113260301500446) (lf 14027071631) (lf 14027071631)) (node (lf 1098981675319574692) (lf 1004399483456716814) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510321741) (lf 846773496364531724) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 855780690384846896) (lf 17114816747) (lf 17114816747))) (node (node (lf 972865490711117960) (lf 139649252048936) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228309023) (lf 950356289538883622) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 7010510426915794632724) (lf 15369543845) (lf 15369543845)) (lf 3490077)) (node (node (lf 31338833174565) (lf 136353133035596) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 122609506680912) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 96767761121328) (lf 15772246187) (lf 15772246187)) (lf 3359055))) (node (node (node (lf 11342651529) (lf 6715389545532692463640) (lf 11342651529) (lf 11342651529)) (node (lf 1369155863667154988) (lf 116011228192830) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1777875) (lf 1044909887320424456) (lf 1777875) (lf 1777875)) (node (lf 139104933028069) (lf 12617809956) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 936845490254889096) (lf 113260301500446) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 135802505322663) (lf 1004392886789505044) (lf 135802505322663) (lf 135802505322663)) (node (lf 2089183) (lf 855787292689154060) (lf 2089183) (lf 2089183)) (node (lf 9335178535360133824700) (lf 130853695766576) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357582479) (lf 9371756731943835041836) (lf 88521357582479) (lf 88521357582479)) (node (lf 175926223028272) (lf 122606955462698) (lf 175926223028272) (lf 175926223028272)) (node (lf 66528037642343) (lf 9002803822876323872788) (lf 66528037642343) (lf 66528037642343)) (lf 3260711)) (node (node (lf 57727649128457) (lf 139654620758136) (lf 57727649128457) (lf 57727649128457)) (node (lf 112713566560397) (lf 1098994320709419076) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 114359947362360) (lf 132507057823917) (lf 132507057823917)) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 100067638165556) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306960629901) (lf 14161674320) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 104466222415934) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1138699) (lf 98966247473176) (lf 1138699) (lf 1138699)) (node (lf 132503030833321) (lf 1004392885984198664) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728711) (lf 5460875833932270125068) (lf 1728711) (lf 1728711)) (node (lf 1135043461982863540) (lf 127554355527716) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12013707411) (lf 139648580960286) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 116008409301012) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1585320401457348696) (lf 8707718963693170966540) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 1098976173398360114) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8191210140627843104910) (lf 9150485875051465343020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691323553) (lf 1044957720505810986) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129453998121) (lf 97866467393556) (lf 62129453998121) (lf 62129453998121)) (lf 3260715))) (node (node (node (lf 2483134469) (lf 3506545) (lf 2483134469) (lf 2483134469)) (node (lf 128654404575370) (lf 109963377180726) (lf 128654404575370) (lf 128654404575370)) (node (lf 8781650092566125265038) (lf 15973736558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788374734) (lf 15570567272) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5167489035) (lf 105563317338136) (lf 5167489035) (lf 5167489035)) (node (lf 133053122248883) (lf 1071979315988381704) (lf 133053122248883) (lf 133053122248883)) (node (lf 8120901657) (lf 103364831576076) (lf 8120901657) (lf 8120901657)) (node (lf 17114783975) (lf 8707655929791062081578) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 9371756729744811786280) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 129757338665068) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 747675607227482126) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 15570108472) (lf 3326211) (lf 3326211))) (node (node (lf 10773132750418941878276) (lf 138550545711156) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 125357748953220) (lf 1062965522348212272) (lf 125357748953220) (lf 125357748953220)) (node (lf 132506789388457) (lf 103365100175396) (lf 132506789388457) (lf 132506789388457)) (lf 3424567))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 138551351017536) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353743) (lf 747685508200841224) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074417) (lf 9002776810074652622884) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13892706439) (lf 8264898036627138740254) (lf 13892706439) (lf 13892706439)) (node (lf 103915996995749) (lf 1004407179904008204) (lf 103915996995749) (lf 103915996995749)) (node (lf 1827019) (lf 6494001588452941152268) (lf 1827019) (lf 1827019)) (node (lf 136905708339416) (lf 1098981674580869162) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 31337759285257) (lf 9150503887250951602216) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565801316524) (lf 1004407181514620964) (lf 105565801316524) (lf 105565801316524)) (node (lf 7852564517) (lf 10738630676) (lf 7852564517) (lf 7852564517)) (lf 3195157)) (node (node (lf 1324114368224616454) (lf 136352327729216) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 128106595147973) (lf 122608297689144) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742795) (lf 792727003643379754) (lf 7315742795) (lf 7315742795)) (lf 3522881))) (node (node (node (lf 9740205143286557491204) (lf 7526983234382605828120) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8707655931444491223180) (lf 136354475212896) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 729171) (lf 7010510420318724866056) (lf 729171) (lf 729171)) (node (lf 66528306159669) (lf 97867541135396) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11879587981) (lf 138549069316126) (lf 11879587981) (lf 11879587981)) (node (lf 1499191) (lf 950367283044712462) (lf 1499191) (lf 1499191)) (node (lf 1024093) (lf 9002803818478277361676) (lf 1024093) (lf 1024093)) (node (lf 139105067245805) (lf 11811618864) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 19059081228) (lf 98967589650476) (lf 19059081228) (lf 19059081228)) (node (lf 140200686117047) (lf 116011094556710) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449927719) (lf 6567806583544469602324) (lf 7449927719) (lf 7449927719)) (lf 3473695)) (node (node (lf 57727649128487) (lf 1966192) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758980235) (lf 130856850522222) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 1062946279820984368) (lf 62129722466349) (lf 62129722466349)) (lf 3539279)))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1138821) (lf 1138821)) (node (lf 128104984289445) (lf 9371765743541136310324) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898132620) (lf 1099005866588143720) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368015970476) (lf 129754989854828) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2885804043) (lf 1245208) (lf 2885804043) (lf 2885804043)) (node (lf 12953460905) (lf 1004399483054063624) (lf 12953460905) (lf 12953460905)) (node (lf 2023647) (lf 6493920523659648335884) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 792724797640802342) (lf 2023543) (lf 2023543))) (node (node (lf 1677893651) (lf 98967321215016) (lf 1677893651) (lf 1677893651)) (node (lf 66524279136309) (lf 1044957719029415956) (lf 66524279136309) (lf 66524279136309)) (node (lf 1013431976714764496) (lf 114358605185036) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443678942) (lf 8707718984583891894322) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 106113677910169) (lf 136350985551916) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115624304800) (lf 14966669354) (lf 106115624304800) (lf 106115624304800)) (node (lf 108807456308923179341512744) (lf 9932570644) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 113261912113206) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 6493884492663606050824) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 16375873652) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11610988683) (lf 113259898847256) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 14966390792) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 1062937482385784844) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077753) (lf 846774597889441834) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2080563207) (lf 9297978760649094119464) (lf 2080563207) (lf 2080563207)) (node (lf 94300641405253634983526424) (lf 1826976) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1990887) (lf 738678309751390228) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 1062953978281427006) (lf 3211529) (lf 3211529))) (node (node (lf 99517413531813) (lf 112162400469046) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503794375) (lf 14161412144) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803273) (lf 1098968479770247204) (lf 136905372803273) (lf 136905372803273)) (lf 3227961))) (node (node (node (lf 4764852231) (lf 3539325) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511141) (lf 136352864600136) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027432137) (lf 87970057486344) (lf 14027432137) (lf 14027432137)) (node (lf 8892402629997261095088) (lf 846773497975144484) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805698701) (lf 94568603549726) (lf 10805698701) (lf 10805698701)) (node (lf 134702322573477) (lf 1071979316256817164) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056403) (lf 765688906225369100) (lf 2056403) (lf 2056403)) (node (lf 1024123) (lf 801737494453698608) (lf 1024123) (lf 1024123))) (node (node (lf 119307280490633) (lf 8855364989270316662824) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564735) (lf 1044957720103157796) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 738671706507608084) (lf 15638241477) (lf 15638241477)) (lf 3326229)) (node (node (lf 100066833784966) (lf 113263120072776) (lf 100066833784966) (lf 100066833784966)) (node (lf 128107668906181) (lf 129756532932664) (lf 128107668906181) (lf 128107668906181)) (node (lf 7181262891) (lf 882798996190953514) (lf 7181262891) (lf 7181262891)) (lf 3227973))) (node (node (node (lf 9740205152083657170948) (lf 92369177608216) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35737416605737) (lf 138554572243056) (lf 35737416605737) (lf 35737416605737)) (node (lf 974931) (lf 792708304966385672) (lf 974931) (lf 974931)) (node (lf 112434676557187077582389300) (lf 1044925280483213348) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14027071625) (lf 9150395795362336374814) (lf 14027071625) (lf 14027071625)) (node (lf 30239992635415) (lf 1044957718626762766) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553499295948) (lf 7010564465713276665868) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104664527037) (lf 12617908272) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 156136825323532) (lf 123156845821996) (lf 156136825323532) (lf 156136825323532)) (node (lf 139650863194294) (lf 1004417077253636134) (lf 139650863194294) (lf 139650863194294)) (node (lf 15638257831) (lf 8707628896098669903892) (lf 15638257831) (lf 15638257831)) (lf 3195173)) (node (node (lf 31339370061861) (lf 131956428636256) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921869) (lf 1004417078864248894) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091627) (lf 103366039699506) (lf 139104396091627) (lf 139104396091627)) (lf 3391835)))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 8560081976655523119240) (lf 113261777895476) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100949364644900102929465414) (lf 1071986467847127148) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 12751994942) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13624254603) (lf 139648178307096) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 116011094310920) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 8781316788803793485836) (lf 2023575) (lf 2023575)) (node (lf 8523800679) (lf 936839987327336486) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182836929063844724740) (lf 1376296) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136297) (lf 14161182740) (lf 66524279136297) (lf 66524279136297)) (node (lf 1013431976446263456) (lf 747685508603494414) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 9408965512754617893054) (lf 104466221613112) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123708011454623) (lf 100067638165556) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940561512800755716) (lf 122607358115888) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136905372803303) (lf 104463537258516) (lf 136905372803303) (lf 136905372803303)) (lf 3195187))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 138550679928886) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 6124958618387998687240) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 8560036937906308562980) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13758734477) (lf 138548666662936) (lf 13758734477) (lf 13758734477)) (node (lf 29140480991253) (lf 1004393985764278284) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007709) (lf 6493992581253686394892) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466033208) (lf 97867943788586) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10268893319) (lf 109962437656616) (lf 10268893319) (lf 10268893319)) (node (lf 172627486720042) (lf 950356289404665892) (lf 172627486720042) (lf 172627486720042)) (node (lf 7315726437) (lf 801728704534691860) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 9003074061943710777406) (lf 3178765) (lf 3178765))) (node (node (lf 125906229502117) (lf 131953610063926) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 950367285460631602) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 801732003874881574) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473723))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 130304812916909) (lf 136353133035596) (lf 130304812916909) (lf 130304812916909)) (node (lf 132506252353737) (lf 1062937482117349384) (lf 132506252353737) (lf 132506252353737)) (node (lf 7852679219) (lf 8560081973902582349860) (lf 7852679219) (lf 7852679219))) (node (node (lf 11879440521) (lf 105563719991326) (lf 11879440521) (lf 11879440521)) (node (lf 134702859460757) (lf 950349690858405902) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056347) (lf 9002776796880513089548) (lf 2056347) (lf 2056347)) (node (lf 16980599027) (lf 9002812845468741419056) (lf 16980599027) (lf 16980599027))) (node (node (lf 972865490711134356) (lf 131952670539816) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35738356211743) (lf 1098994318561935396) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676901) (lf 9002749779680795328532) (lf 15906676901) (lf 15906676901)) (lf 3375389)) (node (node (lf 126456052375686) (lf 136352864600136) (lf 126456052375686) (lf 126456052375686)) (node (lf 7969930299079227113608) (lf 1826872) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 1098971778305130538) (lf 16846282987) (lf 16846282987)) (lf 3424585))) (node (node (node (lf 11342520453) (lf 8264898033328603856920) (lf 11342520453) (lf 11342520453)) (node (lf 1369129474381414440) (lf 139654889193596) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 581655) (lf 96766150443016) (lf 581655) (lf 581655)) (node (lf 139104933028083) (lf 936852087592583204) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836692953890952) (lf 105563719991326) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 105015642841239) (lf 14161133582) (lf 105015642841239) (lf 105015642841239)) (node (lf 778271) (lf 855760899175546892) (lf 778271) (lf 778271)) (node (lf 1139548161054703804) (lf 114361021104176) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1288081174635470862) (lf 98967589650476) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1581121) (lf 1071972720931880998) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 846773496901402644) (lf 15503777959) (lf 15503777959)) (lf 3162407)) (node (node (lf 57728185999397) (lf 136355548954736) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162573) (lf 1062965523690389572) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 11946688562) (lf 130307900154029) (lf 130307900154029)) (lf 3375457)))) (node (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966025822218) (lf 138550545711156) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 131405532717199) (lf 15839518828) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 1098992669026058320) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11476885643) (lf 8264952076524132401176) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 1044957718224109576) (lf 100617462112403) (lf 100617462112403)) (node (lf 8120967257) (lf 765699906978791436) (lf 8120967257) (lf 8120967257)) (node (lf 16712130791) (lf 6567833617236861780010) (lf 16712130791) (lf 16712130791))) (node (node (lf 83572884127876) (lf 139649252048936) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023605) (lf 10738098232) (lf 66524816023605) (lf 66524816023605)) (node (lf 876647) (lf 1098966279539032078) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 1540152) (lf 3252619) (lf 3252619))) (node (node (lf 15101075617) (lf 113261777895476) (lf 15101075617) (lf 15101075617)) (node (lf 112713432342661) (lf 950367285326413872) (lf 112713432342661) (lf 112713432342661)) (node (lf 136904835915945) (lf 765702107344224292) (lf 136904835915945) (lf 136904835915945)) (lf 3326259))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 112163071557696) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595533) (lf 6124985639985762959368) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312604388730732592) (lf 765702100364902436) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1216014782356905994) (lf 6641584558137745408030) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 64325255864357) (lf 116007872430092) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810643) (lf 7010501415318493364236) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933528) (lf 1098971775351849002) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671546503) (lf 7600977385056530694184) (lf 10671546503) (lf 10671546503)) (node (lf 106115557138605) (lf 122606552809508) (lf 106115557138605) (lf 106115557138605)) (node (lf 7852630117) (lf 1044923084413141012) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 129756331606096) (lf 3326221) (lf 3326221))) (node (node (lf 1026919682362613892) (lf 112163071557696) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729259970569) (lf 14161428530) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052579047833768) (lf 1044926383753330726) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375425))) (node (node (node (lf 1122313) (lf 6346391613663047041048) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 136353267253326) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609906966728) (lf 7010501413119470108680) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16846315699) (lf 801730897383931940) (lf 16846315699) (lf 16846315699))) (node (node (lf 14027202703) (lf 1294366) (lf 14027202703) (lf 14027202703)) (node (lf 1098981675319574676) (lf 950357387439915022) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389402717) (lf 7010555458514021908492) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 936845484885475376) (lf 2072701) (lf 2072701))) (node (node (lf 10671579283) (lf 8855446054063609479208) (lf 10671579283) (lf 10671579283)) (node (lf 8523341879) (lf 1004399485067329574) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041038983332) (lf 7231871355800711905300) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522845)) (node (node (lf 22542605918217) (lf 138552156323916) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 127557510332520) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9224444023324234301610) (lf 103365905481776) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408207))) (node (node (node (lf 13490135177) (lf 7527046284777389129752) (lf 13490135177) (lf 13490135177)) (node (lf 1369155863667154984) (lf 1004379691844468744) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1827033) (lf 9127264264) (lf 1827033) (lf 1827033)) (node (lf 139104933028021) (lf 8707718976887310499876) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 936845490254872712) (lf 123155906297886) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 855784546461073558) (lf 950350790772703252) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826975) (lf 882808890453426188) (lf 1826975) (lf 1826975)) (node (lf 1139544861982818492) (lf 134152230699056) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 105014166282383) (lf 100067101294636) (lf 105014166282383) (lf 105014166282383)) (node (lf 1441187619047669808) (lf 122608164356138) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 66527500755017) (lf 96766955749396) (lf 66527500755017) (lf 66527500755017)) (lf 3326247)) (node (node (lf 57728185999369) (lf 139654889193596) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871693) (lf 13154017348) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 127554087092280) (lf 139104396091597) (lf 139104396091597)) (lf 3490145))))) (node (node (node (node (node (lf 155655) (lf 3228003) (lf 155655) (lf 155655)) (node (lf 128104984289447) (lf 8264961099116549947444) (lf 128104984289447) (lf 128104984289447)) (node (lf 8707854109071898132676) (lf 1062977069569114216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 107764757299268) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1006739467) (lf 100065759117336) (lf 1006739467) (lf 1006739467)) (node (lf 12953460909) (lf 950350789967396872) (lf 12953460909) (lf 12953460909)) (node (lf 2023635) (lf 720657313635139596) (lf 2023635) (lf 2023635)) (node (lf 1117027414004498612) (lf 9003074047650059616292) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013723795) (lf 9150593953745941037086) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 116011094409236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348688) (lf 9002866868873060663308) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14093884494345342271550) (lf 11945836594) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8191210140627843072142) (lf 112161729380396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557105825) (lf 1062972119015325738) (lf 106115557105825) (lf 106115557105825)) (node (lf 66527500509225) (lf 103364025581588) (lf 66527500509225) (lf 66527500509225)) (lf 3309867))) (node (node (node (lf 4630618117) (lf 3178869) (lf 4630618117) (lf 4630618117)) (node (lf 15704875146) (lf 9371846809433940754486) (lf 15704875146) (lf 15704875146)) (node (lf 8781650092016033906830) (lf 16376291444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788341966) (lf 1099008062188847212) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5167489029) (lf 109961363914776) (lf 5167489029) (lf 5167489029)) (node (lf 1089971177462849682) (lf 1098994316682887176) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 15101272265) (lf 882793497290637324) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 9002803834970951778346) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080579607) (lf 7084369471799921393704) (lf 2080579607) (lf 2080579607)) (node (lf 66524816023577) (lf 130856850292846) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 792711603501269006) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 15838576696) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927599370633253) (lf 139650057355316) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 125358017388676) (lf 1062972119417978928) (lf 125358017388676) (lf 125358017388676)) (node (lf 136904835899593) (lf 936838893184614436) (lf 136904835899593) (lf 136904835899593)) (lf 3506487))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059277) (lf 139650862661696) (lf 103915460059277) (lf 103915460059277)) (node (lf 15101206735) (lf 765699906710355976) (lf 15101206735) (lf 15101206735)) (node (lf 132507057856721) (lf 93469494558756) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892837519) (lf 9371702681051725103134) (lf 13892837519) (lf 13892837519)) (node (lf 103915996995733) (lf 1004410478438940684) (lf 103915996995733) (lf 103915996995733)) (node (lf 2056415) (lf 747674507715854348) (lf 2056415) (lf 2056415)) (node (lf 136905574121688) (lf 12617859114) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10330573028832560988180) (lf 9371864816135868874792) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 138551351550132) (lf 950367284521107492) (lf 138551351550132) (lf 138551351550132)) (node (lf 6778560549) (lf 6272631656766815633428) (lf 6778560549) (lf 6778560549)) (lf 3227925)) (node (node (lf 10847144912192706764806) (lf 138551351017536) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 128107132035271) (lf 116011630624824) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 801734202898137130) (lf 7315742763) (lf 7315742763)) (lf 3547567))) (node (node (node (lf 9740205152082650513412) (lf 86871619387416) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709976289488486540) (lf 138553498501216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 729159) (lf 8560036922513145774088) (lf 729159) (lf 729159)) (node (lf 68727597867109) (lf 103365099323428) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14027071629) (lf 139648580960286) (lf 14027071629) (lf 14027071629)) (node (lf 34638441930803) (lf 1004410478573158414) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101305037) (lf 96766418878476) (lf 15101305037) (lf 15101305037)) (node (lf 139105067245757) (lf 882808892869345328) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 156136825323532) (lf 100067101294636) (lf 156136825323532) (lf 156136825323532)) (node (lf 140200686117023) (lf 1004407181648838694) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040927463) (lf 765693304271880212) (lf 16040927463) (lf 16040927463)) (lf 3490079)) (node (node (lf 31338833174537) (lf 2031736) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 1540179) (lf 13893197963) (lf 13893197963)) (node (lf 68726792233005) (lf 1098975076840013872) (lf 68726792233005) (lf 68726792233005)) (lf 3424599)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 105565196386356) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854107422429315212) (lf 1099005867393450088) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 134153036365940) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722763) (lf 123155503644696) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607913) (lf 950357387037261832) (lf 132504104607913) (lf 132504104607913)) (node (lf 1826967) (lf 846758103201513484) (lf 1826967) (lf 1826967)) (node (lf 8523817079) (lf 7674638259462424887334) (lf 8523817079) (lf 8523817079))) (node (node (lf 1677893637) (lf 100066832859176) (lf 1677893637) (lf 1677893637)) (node (lf 35737953558569) (lf 1062965520469164052) (lf 35737953558569) (lf 35737953558569)) (node (lf 8302034753247350751392) (lf 129751768203276) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1148555360443547838) (lf 114361155321906) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123705863954585) (lf 139649520484396) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115624206496) (lf 950357389721616432) (lf 106115624206496) (lf 106115624206496)) (node (lf 108807751456828358694338600) (lf 1098981673104474132) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 3342709) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416811) (lf 123157516910646) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843434573) (lf 630578718380752904) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913457) (lf 6494001601647080685604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13758472331) (lf 123155503644696) (lf 13758472331) (lf 13758472331)) (node (lf 31339638579237) (lf 1004380791624548364) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564270233) (lf 1098966279404814348) (lf 14564270233) (lf 14564270233)) (node (lf 66528305946681) (lf 7010564482205951082538) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3691241495) (lf 9371765736944066543656) (lf 3691241495) (lf 3691241495)) (node (lf 94300641436780481776779288) (lf 950350791846445092) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1990891) (lf 747685509006147604) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 12752224318) (lf 3227913) (lf 3227913))) (node (node (lf 125905692598437) (lf 113261912113206) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503843527) (lf 14966718512) (lf 15503843527) (lf 15503843527)) (node (lf 136905372803241) (lf 11007164452) (lf 136905372803241) (lf 136905372803241)) (lf 3359035))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 138551887888456) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 103364831543304) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367919390896) (lf 7010555471708161441828) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879440525) (lf 9150359766565317345310) (lf 11879440525) (lf 11879440525)) (node (lf 134702322573461) (lf 14966423564) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728667) (lf 846770197829599244) (lf 1728667) (lf 1728667)) (node (lf 8523833451) (lf 846774598292095024) (lf 8523833451) (lf 8523833451))) (node (node (lf 119307817394313) (lf 9150512894450206359592) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362592311) (lf 1062965521542905892) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 846766899831537684) (lf 15638241445) (lf 15638241445)) (lf 3375385)) (node (node (lf 126456052383911) (lf 1638472) (lf 126456052383911) (lf 126456052383911)) (node (lf 128106595131529) (lf 129757338239032) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 936842191719497770) (lf 16040960235) (lf 16040960235)) (lf 3260741))) (node (node (node (lf 10268778631) (lf 6641584554839210524696) (lf 10268778631) (lf 10268778631)) (node (lf 62125695672361) (lf 139654083887216) (lf 62125695672361) (lf 62125695672361)) (node (lf 679959) (lf 846773496096096264) (lf 679959) (lf 679959)) (node (lf 13724918087124272316468) (lf 1062939679261130788) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14027202697) (lf 100066161770526) (lf 14027202697) (lf 14027202697)) (node (lf 93696104730989123407855638) (lf 1062965520066510862) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 8707664920497642422284) (lf 794719) (lf 794719)) (node (lf 139104664395965) (lf 8707718983484380266544) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1302559) (lf 136350985551916) (lf 1302559) (lf 1302559)) (node (lf 1144019871287656606) (lf 1044957720237375526) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16040911047) (lf 9002776801278559600660) (lf 16040911047) (lf 16040911047)) (lf 3227941)) (node (node (lf 26940786647049) (lf 136354475212896) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 1062972120357503038) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873101) (lf 936846589766008882) (lf 132507057873101) (lf 132507057873101)) (lf 3490139)))) (node (node (node (node (lf 80273610948740) (lf 3195245) (lf 80273610948740) (lf 80273610948740)) (node (lf 1044931881915957384) (lf 123157382692916) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100948774286038799349235726) (lf 1071986468652433516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 1062957274937262148) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403045515) (lf 7379508360984463310872) (lf 10403045515) (lf 10403045515)) (node (lf 3691421747) (lf 122608164077576) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002143725928598) (lf 9002677717688710758412) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800631) (lf 1044926379994841126) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190675) (lf 123156577386536) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136281) (lf 122606553661476) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 765699907113009166) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 107764756545592) (lf 3162371) (lf 3162371))) (node (node (lf 12953329817) (lf 105565196386356) (lf 12953329817) (lf 12953329817)) (node (lf 1459221259681832964) (lf 116011094638640) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 132506789404873) (lf 9003074038853966594068) (lf 132506789404873) (lf 132506789404873)) (lf 3227955))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 139650191573046) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 6493893499862860808200) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 91270471270436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 918828891447050372) (lf 139648178307096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 1004396184787566604) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007699) (lf 6567779557548658819084) (lf 1007699) (lf 1007699)) (node (lf 113643491687329514818043960) (lf 103365501976618) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282175639) (lf 8265042157312772997160) (lf 12282175639) (lf 12282175639)) (node (lf 172631513350194) (lf 1004399484933111844) (lf 172631513350194) (lf 172631513350194)) (node (lf 7852597349) (lf 87970862792724) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 129755123646526) (lf 3195149) (lf 3195149))) (node (node (lf 810742502202318980) (lf 136351656640566) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259986953) (lf 950373882530496562) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 91270202982438) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 130304007577741) (lf 139651667968076) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206729) (lf 1098966279136378888) (lf 15101206729) (lf 15101206729)) (node (lf 8255332403) (lf 8707655926492527198244) (lf 8255332403) (lf 8255332403))) (node (node (lf 14026924169) (lf 109961766567966) (lf 14026924169) (lf 14026924169)) (node (lf 134702322458773) (lf 950350790370050062) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956932425629850) (lf 6567833600744187363340) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599019) (lf 97868346441776) (lf 16980599019) (lf 16980599019))) (node (node (lf 972861642219094152) (lf 136350717116456) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 69823350956087) (lf 14161313828) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547845) (lf 90169885884436) (lf 16443547845) (lf 16443547845)) (lf 3391773)) (node (node (lf 1384489) (lf 1671244) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 122608701374532) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 11409817642) (lf 16040943819) (lf 16040943819)) (lf 3490121))) (node (node (node (lf 13490004101) (lf 9371702677753190219800) (lf 13490004101) (lf 13490004101)) (node (lf 11216124835161333661736) (lf 9372081019704308629600) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 974871) (lf 846774595607740424) (lf 974871) (lf 974871)) (node (lf 136905641320629) (lf 1062952877159186468) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 936845489046913160) (lf 9371810767442782191646) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 135802505322675) (lf 14966439950) (lf 135802505322675) (lf 135802505322675)) (node (lf 1843423) (lf 1062926485121597452) (lf 1843423) (lf 1843423)) (node (lf 1139548161054572732) (lf 9003074054247129382960) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10551960982613777367054) (lf 8264952087519248678956) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356228145) (lf 14161330214) (lf 35738356228145) (lf 35738356228145)) (node (lf 9076870068535266164902) (lf 7010555462912068419604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211559)) (node (node (lf 31339370061833) (lf 138554572243056) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 1062972120760156228) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091621) (lf 12617777208) (lf 139104396091621) (lf 139104396091621)) (lf 3408225)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 11544125578) (lf 139650057355316) (lf 11544125578) (lf 11544125578)) (node (lf 131405532684431) (lf 1099009165123027054) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 13959954512) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13624500363) (lf 7527091320773662916632) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 1062965519663857672) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510288921) (lf 792721504743063564) (lf 6510288921) (lf 6510288921)) (node (lf 16712130743) (lf 792726996664057898) (lf 16712130743) (lf 16712130743))) (node (node (lf 98966248267922) (lf 6715425583125804515368) (lf 98966248267922) (lf 98966248267922)) (node (lf 31339638497305) (lf 14161281080) (lf 31339638497305) (lf 31339638497305)) (node (lf 942183) (lf 10738581518) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 1062953972912341048) (lf 3285391) (lf 3285391))) (node (node (lf 1008911880453079192) (lf 1474612) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125358017413317) (lf 1004410480854859824) (lf 125358017413317) (lf 125358017413317)) (node (lf 128108608430249) (lf 792723705108496420) (lf 128108608430249) (lf 128108608430249)) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511147) (lf 123158187999296) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448525) (lf 666607515399782408) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107241) (lf 846770199440212004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671480971) (lf 7527028273677414498334) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 122604942196748) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810635) (lf 8707601870102859120652) (lf 1810635) (lf 1810635)) (node (lf 136905708437736) (lf 11408965674) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12282224791) (lf 112161460944936) (lf 12282224791) (lf 12282224791)) (node (lf 139101174472885) (lf 116011094540324) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315693637) (lf 1062937482922655764) (lf 7315693637) (lf 7315693637)) (node (lf 3162383) (lf 130857453863016) (lf 3162383) (lf 3162383))) (node (node (lf 1026919682631049348) (lf 1572928) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729796874249) (lf 14966734898) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052578913616040) (lf 1062940782262845478) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408193))) (node (node (node (lf 40134925950983) (lf 86871619387416) (lf 40134925950983) (lf 40134925950983)) (node (lf 130304812884109) (lf 138552290541646) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728595) (lf 90169080578056) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 7010564478907416199204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805682313) (lf 123155906297886) (lf 10805682313) (lf 10805682313)) (node (lf 1098977826827436180) (lf 116008006647822) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794717) (lf 7231916387398939181068) (lf 794717) (lf 794717)) (node (lf 14020088513050675347548) (lf 1044931877552980016) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579275) (lf 9150593959243499175976) (lf 10671579275) (lf 10671579275)) (node (lf 8523341855) (lf 950357389050527782) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 8707610881700160389140) (lf 1892455) (lf 1892455)) (lf 3359007)) (node (node (lf 57727112241189) (lf 1687630) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 129756533588076) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 855780696961564720) (lf 1941613) (lf 1941613)) (lf 3440975))) (node (node (node (lf 13490266249) (lf 94568200896536) (lf 13490266249) (lf 13490266249)) (node (lf 11216124835161333661736) (lf 950340894362599432) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777863) (lf 104462731952136) (lf 1777863) (lf 1777863)) (node (lf 136905641205941) (lf 104464611000356) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1204243) (lf 131951999451166) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 1004396185324437524) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 936852085981970444) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 103366038847538) (lf 2089087) (lf 2089087))) (node (node (lf 105014031999119) (lf 9150404810258172526636) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926222979120) (lf 1004407181917274154) (lf 175926222979120) (lf 175926222979120)) (node (lf 66528037642341) (lf 801722101290909716) (lf 66528037642341) (lf 66528037642341)) (lf 3162411)) (node (node (lf 97318121824421) (lf 7379517383576880857140) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724033677) (lf 14161576004) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091565) (lf 129753110380600) (lf 139104396091565) (lf 139104396091565)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p25350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140283ec56d0b7110962248424a0f71a7c36050258d964092227c4e7089e143283cc5a120ea14c283bc11102d141d62f686d70de541ae2a781b89fcf05a47f3884ea0a71b2c8358f46a047137c811475f8f7a1f0c42887ff0ebe1ff48298172a0e7408c093880102e61da63e38768a0e337dc70782bd1b4941be27384510a1d1e9641c87a4a0db137c24f9023028e1fe43a9c8390ea541ae0ad9024a0d3211c42286e2a0cf1ef4428875f02e540461ab9011204d419627d8367030613543875041a0821d7a831c6db0db214c2830c0370236005405b503388c21b6432f47678ece40cc1bd505f89ba13bc3de87f510860dec28386370dc541760b580a301e5416e3ff87fca0b3041415147518eae1d427f5c1271fd605ca7afcf5f028d415e0939012a003168480050558c2618ea829c46b0a09414614b8f0aa09f19dc33f8530a0931a6c27d86750cf61b4c824504d8a961a22825c6cd0dc13c2614b8f08a0931c34823c6170c3214c2822c4b102a9410e18582eea01713cc805504190a21fd281fc4fd06c640f609f8182a01714143fa88510ebe213c805503b89623ffa7f7c4f31fdd4036272900ca073057c05f81808f531f1c3d4503786f240d63fe90338ffe1f0a818c4ad0b5a1b12817c7f5205b2144427502b8b5a194a814c4eb0bfa1be2813c4f30d2e0d5c381502589e61a5c1b08702a01b0d648065023893e1412810c7032023213c42887bd06f13fbe26e8fef2022211423488470fee141280fc6cd203b13d4097829706b60cdc3d888470ec205ca80dc69706ae4042804c4f7201140661d583daa02f1f8c3705015908e2112809c4f506a205ca803c4b1200d404627986cb1fde1c0c807c845108e214a806c4f30d963fbc42288470ec2214c805c17308ee1c0a804c4a91ff1401e0c6813302a940162b3870ca0071b8428287e38fc62112800c69b09f6165429886db0c2e1c327ffc13702a93ff633a867b0a613fee3ff87668eaf211c3ab4ff989d2144241dc7fd0ffe20ea7fbc3551e920de47fac75f10a21ef27f9c1370d4e0c027f8c355062637e27f7c6cb0dc13fb67a48feb82d23fa63af8fe790a21d527f2c15f03053f8e01681a89fc30c9c25281488eeb024c7bf457580ce1dd441f872a8ae715d42b984969fbf1a9c3874fdd806e02da7edc54d078a16ea7ecc5490c150896049824704493f5e1f585ea9fab174c049824b0449183e37685510c1d3f4e2e982208f0317247e6451780961e040e285170a3a3f460d387d11f991e063ba8777107e21043b58781034e14647e6450b88fe12042854fcf820a0b3c7c14fcd811a08727e5c17d06d53f2634f8fc7895a16cc3614fc58132088a1fdc4d71e8a0fec05b47d18efe1daa202c7f30fa10ff61fe840509ad3f0e2b485309f830d441a788e89f4b1db47d282769ed7152c2dc482f807e0482393c03f1ed51b1e393882e8d7f1afc24086c69f7f014c0ea473790821cda7dec4eb0ded1c5e38b80089f77014c111852b03a93ee62aa86089f6f18bc2c54fb58de21ba47a24829905221044074fb388060e9a7d8c54307313ebe01e82d1037d20b63a388310e711e4e41f87928e471c8c41646fd8f2e20c43c146f58dea130437e405980b2125a7d6c3990ce23eae3e7882b903e20aa38fc5e904ee3e9440b4719820219543e487cf0e321c7c3c9874910560a6c337831702293ea601c8259036d3e2e2e38f8a9f4f014c0e84fa590821e327c5c08907ee3e2a7d1c01302413e2e2f588150e323e2a40ec72710393e8641f87749f3f01042ad81bc90170fdc1cc4779902a17aa38ec71d0ef1107e29187271015015602a841f0ade0eca7cec37704ed3e6e3ba883f0f153e662ac8659037e003c1534f978eee3e5642087809f27174c11147998e3e1e623d5c793107e1eaa39ac77f0e693e46020855b07453e3e0208f8d8ab60e923a5c1150e471c8c3a5477f907e1dfa3cac8410f291046003804305360b940e943dd83d20ba41ee80070535102e20884bf08151cee3f9873a8f9b20c43e64f8b8efe08727c4c0410ab606ea40cc8190edf20c43b74f878a8200a40d54f858bb6027c1124f838cb20aa27c0c5590cb20aa400781be900f1c7440385229eff1764111461185460a940078529037d183630685270c213df602581c49ef721443af4f798cb20b343434f77808e26162b181c49217242c2c289849eeb14c430d860a9ee715c42e786289ee31a3c35c837d106e20e43e0450b89ee142c38684d108413dbe27b84a708ae143a5cfc00b0b7f155c1d245bd8b7e14942de43cd89ee12a428843c5879a0f1424b4b9d8bb2188a562cb9f173a125a561cac3158a125a7b6c15f002d0f762b181c687af0f7423f83d69ed7155c1d345d58bae175426b4f69895e055a2c9c4af02b116462c985170b213d9e3ab87e3908e1fda394c7290fc511c623b84710e053d961f084069ec719741544c6198c231b40f48c728c4f176411346258c4e14ac3124f6182923d7e3af88510e9d3d7635383709eb712c40ac4f5989ea1b440ba8f578e06056e3b387ff10b105460ad848302a1027604e82249eab171c2f44f538a9616d27a8c31d06f13d2627a8f488c0717cc30185309e9f0c241a78f4d852e0bba161c29705853d2e25283170d693d261aa8f47825e05ca7a2c091012a135a7a1c527007a06fa7a0c105054d) (q (ReplayFast.packedGroup 6 0x3dfe04c8f7ea2d31b448b3c68f0e0510762ea841d07d1441618b9104829304a418b8148a2cb1a3c41a47ed8b161fb44075163811e02da8b0c4a90a293d660a08f58a2bf12a4286482580fe20928aed02f0a09209625685b322851ca620a86390e5220928adc10303011a2e36587028d0b1a2c2948684a2b31b441ad8f56a2af15c40ea47ef8e421fba8aac6a70e1d442e272904aa11b1c5c3a1508b8082156c0df483b9076142283cc61d20db1b4c386506787be10527f5c3b70d713f8e26f914e9f5b00fc1d1471b8e3602aa7c5c61508293dde0d981b1074d1c6e38d87389eeb211c32846df8cc2177c36f4f598276005a428c59520f1211e2e78f74908312c489a483fa206442a41cc4ef20d920de2779066906313d47f5475f89de1d7a40fc5431f591c661598718902f1274845481389ca41da405c2351f1520261af8f58884b13e421248058a8e3f8a401c4ef21191ffe29f880a8f8f07ac7bb417589ea05d2284c4ef0a11105e27884168a0f13bc283470389e61c0a0b8c4f502e105de27a81768e0b13cc382470189e61c0220ac4f10829106627884188f731f1c3dc47eb8ffe1faa392c7ff0e491d6e3ff875a8faf1ffc3eb471b90621c6a3a3c8310e8d1cbe418872e8f5b20c43d647ed90821fb23e5c8410f951d1642087448edb21043b647f39082205a23cc83908f11fc641c88368f3f20e43cf47e7908e1f9a3f4c8510fd11ebe42887ae8f771eec40947d38f761f4a3a0c7f30e811cc63f987308e93207c3a44523907e148a38bc83f0e2d1cfe41f873e8a47200c29147ef9012148a3f6c8050a4512e63f884b88fd71fbc25c47e98fd612e23f3c7ed097111e63f384788e4b1fa423c40098e4a002238dc71b0011454e34790ba8a0313bc2805151825e05ce27a8172a29f127c281c4ef0a054536110852f043e0054154514b8266060a383c4f30e0d3d2e3488f4aa00b13ec802506f89ee41ba888c4b12221448e25791229fcb13f47f25149833a429a7fcc4fb1ff13ec60158fb09ef315647bc4f81859a3e027ccc2cd1f31197e230865e8a2713dc289451189ee1442287c4f70a1d143627b850c884713e4211451589ee1452210c4f90841109e27c84268e2b13ec38a470d89f61c32388c4fb0e21451e09b8f5a830f13f40c3418189fa06020c1c4fd0305061627e81848e1f13ec387471389f61c4a865c6d3219542be1b290aea0671a8481950cd8d821afc866869920f1451636d86d90c32400482786be831313f40c443ad875a125a8a1c3ab08860f6a8a0c4ad0d7b16b435e50058d4a401289fc6d31fbd44f62f6909ca27715a42dd4e67857e0b0473351398f621d8281cc4fd207144de27281688fb31ffc3ec444f89ee113a89ac69b0d821b14899c6772001408e2779022817f02fc06180168a0b13bc28250038d9a400a422c127108944c634786cb09ca19a417f86e0a25f13d40938172a25b0d147974f61894601847b0512b8dae1b5429847d590721f52873d0e70d7d44962fb9124a2530c6478e475d8f8e1d72893c4e9210d44962f68530a24704cc0c5807d02a5448633c8681208d42b627986d12159447e35c8833109f2144279884f0e05447627b8ff88f2f20c43cb511b90761ae288cc69f0cfa1b0288bc6d109e60d7434b8702a22b137c889c6d106be402e805846b08d23d5a888c69f0d89443e368835d2105443633e86bea10f13dc0c99086a21713ec30e870d0e221a9c1b55109893a1b441af900aa20f0c54882c6910d713f7e27e83691fbd440e27e861d018e1c342488424a20313dc22d850ca15713d485550ff88ee1ae287ec7570f7d260e2c18587130543ee1d483c2a1f306647b750f7861e09cc1be50f589621b02879c69b0d81438616d90e105b943c615c81688e4300243f98720a1df137c839c4f520e543b62a48530a1d7049c0a350e99e92259a873c63f0de943961928e02a1c7042c0b44f4789ea0d847a350e1807a06ea86fc4af00fa03f407d808f016e00ec01b83d50926054a86ec5bd1c49436e27b84ab0332144286cc74f0fb721443ed50d78cfa1bda86ac4b502d1434e3a987c0904713bc84690351ea10e6e1cd840a9043208c41050d18906125436050cf89d617f437950cd8d3a165435e50cb89f61a6c38750b9826613f40c5818102b2055405f90b898c33a440fe8c60a173045c85247fd8ffa1ffc3e1837e908b1b3434790b885ff1ad417f8844a1930d44863c127218b0de47fa9012a1873d4485890c1a02a1efa85fc4e5022242f683b8751028d42ee36890b986be3d5e2798f56a04313cc81050b78cd2400a85ac3e109ad422608c8016906b13bc26e86cb21110bfe423883485fb0bf424a82fea1671d6c3ff884aa1631b3433486e09eaf3d5c0b950af8d4e424e27d9092a15b1a3c1a99020a15705cc7fa837ca07b130c25d903ca15301f42c950a789ee421a852c07300de005a851c2930721400e277849d09ba400a850c2ef213f0cdc3d1c7a30f63211c3d847a190a21e8284ec6a10d4a14c284dd03506f91f163e387c4a133215c3f0c8230fc1425e2fe909588a61032849c6d30e1d424633082dca0a713d41b090529e9b1a441868f4ca11f0cfc1c8508d893a137c282508b89de1a44368835d21131c0c8178504a10f116c2895085869e0de2841c297066d4206250907f8b021ae2280c49b0876) (ReplayFast.packedGroup 6 0x4a262e785552139487e08f8d6705720ad475e921f1c793c0e11d8f0292db25b47905285845608bc1168e6924b33c7c90e8cf492db0b9c9419279215e0cfc09e834106b64a144b683311d7d25b67558e5d1192259443c8195094a04a492c896c9cbb08ac117822d1cba3c0c90e8ce8a50b1b4c779d11b0e210b9e93c8387215e0cfc09e83410da61c441738ed7a2364a12173d0af067e49e41c39283027a3bcc1738ed6a50f3b5c77282b305620abc77e8d7d2456396a942cecd1db60cc474f5283a4f24a0c857819d13654a0e86590af136e127426f85050fee1d5c941927902d204440cb90af110d4a0e857833f13293a1e7228e87045e396293fce5b198608ec7445279a4f20d04369871122364a0a73fd27f066239fa941ce1525030cc46eb4e7f9e420abc73f527f9d7e0abc723527d9f0a176493dc09d09ad3cde779822b045e08b473f8f37243a342288dc5d904413b4e24e858322361412758d1e120ed398610581b699df23b414b88f299973b5c73282391e2132de6658cb7046608c46774cb79cc208d465b4ccb9d6238ec11e8cca9323220c4c8925b12fd3a7674e927b1da608ac730527b845e08cc7244f05802a048274eceb11d3a08e471d4e639cc60c5c18688849cc7221c19089949a973c1493d8e63057e352a93dc2bd0576360a782cf051afe0b0472e5279a15e0cfc09e8df4a4ef15540dc5275806e04827dfc5711f7d49ce24e8504a4e301d407e526f89b6140a936c367017d476e26d84390a05106e329841b0c953db62da85270c4520ee8ed85048cbb127421d883b20fd04f6152865d0cb61c3a05fc139017e04e40c38185027a3db290ec039243946a62c687bb0ee50ffe07d80f307fe11648d443d98906124c1ec526b880e134486743b18762031421152698a5e1a1a91bc07f246d499e88b8904a4cb1a5c41a5263a2720cda09cc15d0272060a930c45901f9427e366909ea4bf0054111525d80ce1cc4408525b825220e292cc11109be42f220cc3df08313d361348093044d1e9e7a687a722a13e2e21b83df07523e2a923c4e7248d443e88787b110a6445a84fc29706b6427c7a65257888e144a92ac6851b3145ce8b985110902120c8325173898613041b3917324a70d9c387525182223512927c4a708ae1452926c4470c45492e2c08e24a4931fc435c524788a2144a922c5e10d9a1b8a7a6c12f1e99490e297860a8f4f3fec3d352418cd2400a7a6c35b1e9948fe26e82fea47b1fac42547298bc20f7c394523b99aa33941188ea6a473179c37152378b6211641eb42ff8cd20bfa91ac669142d48ce2ff8268a45b48b491a92331d4148d61158237199d48ce1188cdaa45b39349168e3ea46308ac11c8ec2a45f08cc775522d845a32ea66ac22b046e3352915c03d245315640df43d1893a0f42913c5ff04c53d7e0938f5f225d489601f83a6a44712d428243d1894a22ba1e3c3d1078e125a2b4c56b0ad2125a910c8b3093e299290fc5590d0d47ae2a591eaa3ff47fc281521d8aaa09740df521b818e060290cc4fd09f60dca90bc129028d48563478691146d484e0068222a423111428947a98f52216a907c3bd1c310bfe17f90b08f4704a414b835d0d2e443c3d182eea41b3e543c6520b89ca05aa220c3ab08820f6a8dcc49d2371482626f8168906f0d54097883706f147de26f91f71005481e0409205826e164a41cc1111071480e34086f4a3bb04448ee4f658bfa3d92900c6cb06be442c8078702a3ff213c3fa51fd8b2a1afa091c75b0f6d047e091800f023d47ee8169168a28b1a6c38791450e2547e62b681d4a3ef1fdc3ab8168a3eb114c07b51f3a21647c680a8760a3df1a3c09390baa3db12a483d40098fa600224b7c967062e25ba7ddc0991f7547ae2a486f4a3d3152435f4fb98ba63ee28f3c7f70eae44da8f2c0f10811478e89b91e19ece408a324c33f0cfa0e2c32486f4a3bf196434351dd8616051a8edcf470fe9192632486bea3b300d41d351d7851e0e2a8eac34d0715474e34f90f306ca1b1438787130cfe159c83151d18e1e1c4c87986c50db61b648e7c5670a9614c22d5c039037d167e2cf85ab0a6147362a891cb8b9e14c28e4c36520c61c3a8e3c1bb001607428e2c1ef1dc9470e3e98772a383154c1d151b38b02128434784f307be0ea430a84150fbe1f848d98857096e1c028dfc3b3092d45660979158a3671f5423c83c3024a46ca8dec557073d46ee19b87b98f72213241ec769107946e67b38504a36f416c28251b58fe21ad28d9c05d02b146c609b8158a35f212c8d6d05b0a0d44f62fb913ca35717f42298652a35300ec1d051a7892a0552886c5af2219433625890cca34b0ea483351a3896246862d786c4a33f16bc35f519d8d5a37fa8cdc587220d3d9621e8f648ef3148c3bc51998d361b128cbc80d0b15465603d8150a3271b4c8c8c69b0e19463e03d8158a31b11fc2498156a3171a5c34545a98b5214c28c4cffd0d85461e2588156a30b156c1d35183892a05628c0c13302b145fe2169066a2fb06c400b515186b645428bdc369030545e63f088570e0d45de1af912e8e4b13cc09486970e4a21643805175882a42643805173892a060a2bbc1cb0d5215da8b8c6a706d21c528b6c68f22d945be23b86b4a2db1854380429f8d460a7c32f4f479ef63d1a898c4a5064244c28b5c0150235))) (q (ReplayFast.packedGroup 6 0x714021804b155e026406443a380062544135893d04ba08a41568269079e1db43c683a2880313e427e804f01910f3e0d3854117c10e8e114827925122a9406f8b26800708a449e8951159e0ab400183a304960f3c2008a968a8b15044a5440181c610021e7c24b055a000c11483cf080309e4318862d18010f3e1568229003e06943b887310496000c1e783b501a209e4033862d008a2bc21e7c229016a25b21d1c2ad127a2544567800304d60974114826307461dac3b88fa10efe10143988545079e151c01685530e4e2a041dd8aa9080225b2554c4f909fa2e0c2e48781043a2ba40428005128a2f2c5b64a81872a0fac4b6827900ce18c40028b83130b172410e496d89f213dc22e862b04f11c9e02e848b08fa0ed41ea80e701a2019c0228ad28aa708a45be878115c2032c54b43cf879e17245c043a3855a06941d181a68a8b154c01d8fb2880714ec31785612352069a1e7c4f909fa2e043c0821d15ce0214002894517962daa1d1c5450a76151c2998019003e00a45eb840307460f3c3938c0f12da2aa21e7ca81079e2c32001c2290f1e1e2c3b7877f100a06940d38003003e00a429985190a7615044a5824b043a2e0457f84032449252e4a58c08929b06940d3853b1592151c563801f1299257e025894492a32ebc4a88bf1050e257627d84fd06e125465d7894f8506251e27d84fd123a0d7c45d4257845220140d281a7003e14ec2a089471296095c563894d9de629f24a5caa11de62fda4a3cc0904ae2b224a2c5650389250e27c84fb0c7e18924a0c62b1e0124f612e8b58926f012c4c248c589f213ec2ec9290918313e427d85d90ace18a245fc0990c4d097612e8243159d059e26f816684bb0974567480982ae067a12ec259049e2e6459181ad17b6231445f88c104ba1a3c404425d835a097449e80b5126d24f627c848d129e039c05a80cd127a2bc45748637086a253249bc48b08fa037c07380cd15e22ba431b8431085a24c44a289430b5a0f6a460c4f909f6254407380b5019a24dc4a348bf89f213f446080e7016a033445f8937885a2ba2462cbdb164606b427c848b09f613dc23e89611296037c07380b5019a2504574842b085e24dc4ae83db0b5a257c34784fd09ee231427d880912c125364a6903112652f6e59180df171a023412e8b23045213e427d8bdb06ea44f413a85c10a3a171c2e4878f182e1c747be8b73252315c43144bdb84b209740d681b509ee13f407380b5033e122c247847d02ae48941ea8be1152e2f6c5eb83bb07e224c2947c58d251b1eec3be528b89f613dc27e928aa27b44f413a4b2395660964591528b923a22ec88a8916a51313e427d92858c561892941c5711f4d49f615687d1045245e260ec02503491f46114862d183a097c124825b159e2e345ac80250b9202240d287d1043949e627c84fd01322f2e02980c8969b2d345e58b9503e22cf2288c4ab0a2139e625886c497470aec73c4b4d969a2e8c0fa8b36969b07b40fc8b4c8353007c0d4521f8a82483440c85eaa2f302248bc520d804a06a28bcc5c904f244f6906821ca127012c2b1906f84f23e6c0e24f4d811208723d1c30b0f453c0e255819920dd0a9e255819b02a905fe32c82a682f705fc0bd838e9c930aec1588e489e03173c303461b8c360ebc2104ef3879e153401a83a4812f040c04b80169daf126c284446788ce11d4769c503208205ca760c13f06c606440c3441590ae21643f0905b082a119c2814eb98c2a3e2c34b91789b53137c81b8504996f126c21d91fe9327336c726823d1dd5260e7a6822092db00d42a683cf0745182e2e98555048a182a485c243007202da173c0df01da102209ec2e7071604f476941dd98a636f40ee8da8910724244c1890b132504f6441852705ce424c35284910da61c4409e913d0aa21bdc25f8eb905ce04f42aa8cb712da39ea67ac105055532de36982291de504f6114852719ea0b9c3698711215e1be437a84bf0d021564760911b027a32da760d0930d4a1244369871105263ae675c8622910733d417390930da61c44865909d0b9e176437a8ec1071a03947698ed71106333c1198cba910708d44414ed79a0239dc1188ec29da70a1c4b54ec19ef23c2a75cc0cf01d2108a67dcf2d1d8208d467d4cf599ea0b9c7974cf585ce33d41988ec69cbb06340c14cf585ce0e2c3698711050e446a4c8c3151da525e6143838a92db340c1188ec691db066c88e48cf8ab206e2441c23d1c7d0b9e865833f12da268c9418297119e25b49418341067e432c72e82e712f20c2c44142e79cba0b9c467896d250649e4857833f027a0d0484986d30e22432c4c8819111d9264624386d309f6264467a87751d5d2646115822f1cbe4a2478648ed932223b272ec19724f133d66768eaf047649f43788f0c93230c2c1ad886891db0d6c47648cf92da4a0c93c90af067e04f41a086d30e22432c4678cf5070e3b5a467c979052e3c041ad88cf032a06344c84cf592da49e4857833f027a0d0484986a1090e1b4c38890cb09f6397467a8eb9031a446c198921f14353ae684986d30e220cfc1a08cf509f6121c857813d1cba25b494190cb06b633ba67ad2851d7233d4755c5d9044925b693c819712d933d667a8237047639a49448f1e9cc70d6c468496d867e42bc731896c9cbb397475585d9044a49f467486f11e05) (q (ReplayFast.packedGroup 6 0xafc5d14b0d845648ba1e8c3d124412bfe2529104829312940a44af7867e2b0a578c6cb204d2bb60998e5c9217024c4854ae980663982573c099043d2b8e25490f295c304fc8bd47ff804e1ffa476c4ab11d92b6e0ca917295b30b5c9154ad389d2457a567c6d106a6459a566c2950676086c13382c504c90a9e09b82a695970c4c7fb4ac9866e1edc3d88ffb10a62a92388c76702e91a86410863c88df1a943509063208e1c4220ecf7b09ea1b34809846f0fd1026e26b809b08391ade34883170d6d2b1e0c5813302b240e48524ac59e3233cc1fb8f16958719f437a4abb892a1b0a55cc48106052ade03d85b8956b0a1c19e839095671a6c73c4aaf9a96362c1578d54955b082c0dd4aa989aa1be21ecc3d90b252a961af870308ee05ca550c341050e0e4254eca971d7608e474f4a97845608cc7704a818d4e2a02549ccd919ee08bc6664a8d89624462544c20d21c12a16106848e950304dc24b4a7d9fc63d9c83b496d827e0c124aec1ad050208624a8c67d0c0f12c487945d1835a0b6a1f3c0c107ce108a2d4cf010c0e1744386459d8b3a16a24a7c4a90d3647424a6c4ab1ff1252e811902f222d251e283904102e9251625a907290172e644058b7c9287002c00680c8927b15b40ff854f238d231610681ba91831774298480b84562d02393c727162d2026049821e8e4f2c6c1158b18891f153c246c0390375122e5a2848b091a123c23e872715851f465ca823b179d1e062a7820f006606ea12ac20904a91c9e11e8bee8c6308b48bc453b8ada074a22ec2f305bd095e29f880a84ab15b402881d284a7171c10e400389fa13ec5f5833d06e2000c11482ad09161234247847d0c6214ec12b823f049a094c12a8b7f168a2b0c5f780890b8e009410e87830ede15040d54257891a123c22e8257058a0c02318c4fb09ee13f44e0861f9392445446a4553a22a23922a2c571039d14ee27d84fd06a20d4c473425783ae2e6c5e281e103ee07e412b8b6688bb2d342a2853b172a076c0f9845c8a8b2d340eb8b37167a07840fb8b3104962a1229dc1d703b207b40f78b6304962a4a22ec1d7169a2d741258a8c879f01440e84257839e07342b680511539092e028856d03a1085602280628007000c5f541a78d2e4562001c003035a4a2a025c3510da21374805401f86e20c02001cb59067a000c0518229055a06840128c1d0ee21cc41258215003e069c13285df0096151456d41a7803e085412582ad0452000c60e87710e621cec012833d04aa069c04480a3045213ec27e8283051602ac1b883eb04ae01144a38ae284af017427c84f709fa019c03183b5028611740cf80f4834f08a427c84f7170e2b6404380450156019c1f583f5076a2e0c145845c803f08541568229000630743b8873b004a0cf400f8255034e13ec27e828306e2251c5bf41a78112253c11484fb09fa03740558371079d007e10a824b0006068419e80a304ca095c00f81a6879f2fbc1fa8bec84af017427b848f09fa11f45bc853b04ae202458d421584960ab41148003183a1dc4398876b1f4200940d0833d047e0f3c10a8ba908022d742a2927915b5151627b84fd008a018c0a1819f163510060238944842b13ec27e821506e22e6a10ac05d128e23044628214879f0ab41148003079e3072125c003055a08a460e824b079f1db43c683ce8497000c01282ad045230743b8873b049615142a98a8d080202ac1fa8ba101da2c6a200c085010e100456d4553847e2a240758b188a8b08a460e876b0efe171c7a6425f840a0976028857103a1092e025824b174e2a840758b248497000c025824b01120ab41148c1d0ee21cec012833d0916123427b848f09fa11f412a8a8d01560fac58d819f00e601f40768ba107e647045624257858e0cc45c8424b8496092412a8b7884972e9c11f8b8680970ab41148003183a007c0d3876d0f1a08a4025824b182d069e1248b8c803f09ac1568229000630743b6878d0ee21cec3b5877f004a06841a180a304360224132927d043a170427c84fb04f202ac31583eb0c0e149430f8c24800708a4156893d00060cf400f825704a6097c12381a704b914ee4ae8b9a84bb13ec27e8552834f0ab412e8b8d055a069c3b5877f0a76032c556453b8c622bda0d3c805034e14ec2a24631855a145c27c84fb1f9a1e042e085190b8e069c60b8b730eda15c43c6861f179e18ac7ce425d951a2e9c5bc80cb0a82171c7e88ada84af08a453e8257157225343b6878d0452012c1258acc809708a40254257845208fc12b8255156e1dac565877f0b8e3f3406a8aae803f000c19e848b091a13ec24784fd08fa18c412e86310006007c55c823f156e0cf402e84f7091e13f423e833115760b1c0ab819f156518c600f800304a62eba00fc93d0452000c19e84fb09fa007c2a9c37117e1007e156801f034a1db43c6827506ee2f521e7c22909f213ec13c862b0fa21894612425d86e22b0a025c7d104f1000e11489510006012c156893d003e06943b6878d04b90e8e02381c684bb09e49448c248097000c4a8826b127a0974156804b04c609841148be512860e8c5c28a9d079e032c57643cf928613e427d85171ee62dba1d1c53b034e1db43c6824b89f213ec94282788097000c49e8229055a0e8c1258acd12862b2429d81a70ed63e8402588c51569012e27c84fd0ac6) (ReplayFast.packedGroup 6 0x1c3a930c7f70eae4822924c601051609a2922c0a302d9481603e9204a487042c8ca523980a6074a045c08b137d48d60d6828304d142ce27285e71f6642cc371507386b641ca917d22f087610c452d522f949610cc524522b86ca2faa911c07b244502762e9809ca4470a4407e52078bbe2a4c11a823b1d3d2dbe03f85b1246e0a445b751c19096416c280507389ba41ca89cd1390671466e250919aa353114c07e50fd86f643f40b54949a446459a045c9490116380c18989b89293380c4a4808b235212ac8d8832500f6246a8d4ce03064e022c449407980f2455608c8150a1570d5409790aa8a47148c4134fb389c602a40b54949811627c47d989489fff0dc470a4fb3893a022c26f88030fee1d5c6fc8169064a042c8ca891a9ea30a5419b4949811625244494df986a236a24a4c803105b1fd47bd90568e3720b4055441d88a6102a1fccacb1365022e0458b91083a0fe415689490e360c948ca89168e3713940a182ad06ea34dc38d834d218a0de4095812d0f7a1efc7bd875702ea1d2e0b580870046423238dcfb31bf11bf6080874a883b2e441568acb08391abe0938fe100ba455220ec49d237620043e287f7202a1fd43d78f7b09ba1aba045c50b0dfa0dd41fc8e11069208a427283eb111e12748dd91f70fea1fdc7bd875702d6008c20e9013011604ac096871a94530f8421f840c8dfb0fe45c882ad09ca2ca47ce86fd02d6222c7ce86cd09ea28a48e8888e94531fd43fb90151ea10fe61fc863d2449252608591370dfb1d7442687570f7e1d543d78f7b09ca2b2c357c3510d9a412c20e9013067205d41bd83370dc6198c2e2812b011a0a6c11786fc8c7b12ac8e043f9a44a3c0c35784e515960fe4514863d14610fe622b8447145228c451283f914591abe91284ab23623ffc08591370eb21d5c3ae87d50f7e213428a86af240e48ac59291a9127d1abe885842900ba12ac3558b4d088e03bc2de922b1aaa378c6fe82730d5e24d487d8948a45725548d4c32523511d2e3a5879aa44b3e74446522184d603e2846d08d0229487e1a8837aa4233d141f4476784e20dfa285c3271c0511163b381728843142c30e8445097e130421084910e1918f627283510c7a4914135884310963dec3ad817502d602e405180f8a3bb0c9c44851a5885646928e8c49d237545560b5817106fe028c8aa51c7821647da8ddc4dd0a091bf637e821c9ea313843f483ef0dc52e6e23b924897230dd43ebc3471c211b3e22c86528cd711ac3eb466584e60dfa089c4e3063a1a3c1ac8b9b17223d4481086650cd604ac09687bd0f7e1f04367902d0eae1fc4383816902d61ae42b081132375470622d8514a37702943f751b58c3a277a8d4c35106f1469e1a88f5087f31784250858107f249126aac5811aa90b860d682e0a30b06b410c517b88ea05ca1d6c6a90759455605c9154a2f31b4c8b9c36b0e1d3fae23c87f11fd545be09b915f81023da28acd23514cd42ee34086790a612e6e3478acf2176215423591b490930d6444a47d99ef63d223ebc7f122dd18f61a88b9a882f11dc80943f987520f7c21b8843109621243ed87d90fae208420b83f921f618f405c80a300ba455613580f2a20b160457f43b7876e11e284cc669143d142e30e84452422142c28650938d4e1c3283fc7e70ec1409e2d8864c9cf708ac73d46b58d220c4c35a45b58a9216d26ffc1ad050637fa5d4c4e1175115d63e380470ae9402e0d692329fc70d644f94fd18d2212943de87c10f421fc43a982ef1e960ae40a34fb386a227027cec32721913dde8dd904a884f07541d78571084d3dce2b882169ee30f3c0ac4f4d80fa49821e5c3cb0792086478bc04123090e861d0839f1f2200d42a682189def00f40de4ee1807a2fb2753c1ad05c53a1e08282a8839b07340e780570ae5027e04f82269cc314a49214e5d9f0a135a6ffc0710392084218ac31506520c5c4944d558b0624d2350c6a1109133de1af89ea992715540de431590e60c544504bcf890612045e78302984b0d948aa4c17982e37fa246c5270a5e1a0a127c559049e123260bcd3f028a3152607c2f30555302617e830502760aa2600c52f04410bde17b82f5092d2fde353871297e311f426b4bef885a49ba5f6c555037d2fae149838e97cb177c1334be18ab206f25edc3170d221fc43d28f4b05de2f5e330829505b91be636986f8979f072400b4bcb85120e2a5e2c66914092ea636692388be317c429847b98f720ce25d3c35f22d10f9e1b2838c87570eac1f34ba38a4e49a25d0c27110f12e6e270924521820dea5c6c359171a11ac7b84b879ef62e1a5c8c35921892e361ac90aa970f0d648974b859ef605d25a0c3df07522d025c1c5990b4a418a5c0ca450cd2283a5bfc1ad04212de61118527037d2dce05680b1002d2dbe7bb821896db3a1c5b6823904563b2a5b6cef704663a9a5b5c5270a5616ea5b3c47b091205525b1c481234d2d766498c890472323255cc48708c21aee154830280db04dc55c815880d7214c3d88336800301ac000806c8d671acc23486ba88331a3c30a8707213210625a6c137231d2d0634786d10c2a45d259ec4470a1e11fc241842309a60602201c1f108052cc611e921e964f0794849483b89be20ea4c8c69113212c962709244964704a48ee4b1b893641fa35bc4a50d6d2c661168f4c962f)))) (q (q (ReplayFast.packedGroup 6 0x141a513c59d0431282636586e2873711341cd437d861e0df2503c9f50c2a278241bc311106d280e34b8f56940346b442c49458b421afa221c945024e1a3c7ab43ab88860eaa2cbc5a30b2d274e26e90b08b2f165c298493b942a10cc50c401f826e007a49cc7e30dc524c65e28a348e931d243e748498d9a1d8e2f186e28e9713e485a47118f96203a357c05d12b9197635383650e25039607380e50ca510961d784248c7713ac84b45b58fee1d5c871815089eb0d1423c44b78902460a250c583220d054e098811702a511e6369902888eb1b4c93c91210e1911be30280b5068648d2233c35b14450ffe21b8b4087f30d0c75343b78da620fa0b8cf45016d015602a89be822710dc7c5861507be0ea43ef9175096e11e2045c46f0e1d01fe6d781d91b85015603f81130b0205c402a83f90942022c5658467076e0ffc2748f030956143c214844708ea0d64498831d140246cc5014475959628da089c17100aa0fe403f84a101162b2c23383b707fe3c0c8538a2b1472044c50443ff959611d41ff8acb12910ede1fc8055169a465425583b688eb0c748ca91c7140d0ffe1bc87c320b6200c51743b7821647dc4f1417180fe05c423383f900aa01ec1db91950216022c8fb83ff04d611d42558b4d02b204944a4844488eb05bc7f18ffe87ff05bc1ff816f06a20dbc7028ddf068609c44be417188ce01fc1fc805500f60edc8ca810b011647dc0b88475214e28c223ad1f7145d05c68ca810b00f62d34255847504d63f8c0b8447582de0ffe1ff893b1bed119e02a808b07f2465408591f7129a278a1dbc4a109ea04bc34883131e92313458e8feb0ec505c61bd87110f7e02e43ab8165014603cc1488a6280ab0edc18e8327110a119c02a83b7064e21240b8837b0f7a0f0e8168ace82e3022c02a8171076e0f0c193884902de0dc45d083431c09119e02a83b7064e22521e1c327214e22421dbc08b02e2015403f84a106a20edc2c08930876f429c44883b714dd07167d081c482e305c4193888f00aa05c4193884910061fd47bd8173025604b41938b850fee1d5c26f831d0e9605a20b8c05502e23f8c863888e82e3200c40087c506f2212440188010f8a1fe43a987f70eae1fd47bd84df0d5d015603f83b501161aac36980550c5616040b884e91c4a0f0680285b51ea61bca0b8c63b00fe01542c083f903ae12840b8831d064e274c26f880308761fd43fb87f91ef61d5c3ea927d08ce05cc0ba83c3078204b4095802100c61cac39687170e8a021c08a816682e318ec03f805501161b4c23a865d0d1a05c231dc07f00aa1604315808b0da60ed435586a70c7613a42898e250e1a111c8028f6c8c77015404586d300fe18ec193888f0d4e160425084df100610ec3fa87f70ff220043fd8f7b0eae1f543e288211272119c0ba83c3017201749424939869a0ddc82a87148c7701fc02a85810942289a0b8c5810942137c401843b0cba1fd43fb87f90ff624e423b84731ef61d5c3ea8821069a05c41e1871501720174309905d0c7501560458055214e3e7444849d386260c9c4514475a1922b2c4514055a522015440187f51ef63d247018327110d015603f805523ba274a02ac6a7100620043e287f70eae1fd47bd84df01161b4c27d83f900fe1aac41f870f0e1a0d3430c817302ea049405c84750c8601547124ed7807e16fa5cdc27106f52e1e11e8de494a71d7c1bd4a298876142249dc3ff25120dc470243ff969a120409b9195058e007a1d9c217042216940df40718862184c49d405596560a441da84b3092e0ecc02a807107fe483c62c43f980fe0fe48728a290b022552514c3b50d564372513c35112610fe604590a721ca245c87283f90afb44544ad447582d60dec051922087f3022c40187f70eae137c1fc816f08ea45e40b4810b16c511d604586d300fe439440188010f8a1fe43ea87f70eae1fd47bd84df0c560fe425086a706a205a4809870d02ea05ac1bd810b08ea04b430c80b9014609ac0a880f900ba01bc214864107860744714857d1b8608ec83749d3894237e249dc3a91dae1fd43ed917e92731fd43fc8f7b0fe243fc0b9493192620de2499d1b70f8524c68628b9b0f812226347911e8e9f13ac05a860514510ede1938127094213d43478b8706b23d5c419874f225e12dc35c8fe1076e1d8a1fcce03064a0c9c436407f811601fc1fc84ab129a13a47b7888900f62d340b7836f02b23fc40929153144d22261fc808b09d201fc255850f088e10a47b790a7129a3c0c49883251e06253485384e91ede12ac2878429088e24c427484ab0a1e3dbc853894d111124c649d8933126224e434783590c2a1c1c42b88590fc23fec8bd9066911312ac44491b101de274c772488994a622245254a5394a6289c13990aa93a709cc4e9529581e603f422180c892930d644dd450b893a1ef43e1902d20b625221fcc07f0a164a5490283f8a52b142c03f90a9024a244480952938ebe0de25c6d0411e9124468208802911309cc2c18b8c8a17380c4e8807f064a47dc0859195122101fe045807f09d23dbc2858888a14f13a4853407f80fe4a46285888ea517078c200528986ee377293ec355110d01fe285927d093a200c3fa87f710023dec3ab87c506a205d405c8df9064a21b403f928589be0dec82ec26b20b949f67ce8888a4f31b4c86752698982) (q (ReplayFast.packedGroup 6 0xb4c91452fda5fa08ec11a8dc4a5fb374c1168de4a5f7327c656822f19394be603d8f5aa5ef066402a4fd182523f4297ac31b10714bce42987610da211c480951c3a38620128b8cae109aa45c2978c69f096244447b586c0a5df1a9c18252ed851a01ec07952eb862642125adcb93171e0ba45ad4c0b8c5a18d460552e98daa0a7a973c19723294b961ac90eea5c706741e651e1a3c248227e3c69b1f8d4b860ca911ca5bf1d543ab902d0fee1c0c23485049587066480446038c062b0a84bc4b1212d4b761ac816b0eaa3dec816847782e611dc34547fd90060c943fe523f8266062c81c923f21494b6e1a186faa5b301ec0ab52d78bae0fa21cec4d3098611341ce80b3081149a625683da85af156416b50b18d3649a41e645398a7242c27e6cfa10efe3df428e8fcc865b0acc1964ba18d3e12c488886c10a962e8296ac0810b254b4e0988117208949ee7c285d324f540de81b90228f671184154466b8d9a19a418e82970d220cdc850866b0f654b46480866912054b3e1a8834f11a501963e9873300c92a0627d8a80a423484426b515ba2b6367a918c2351c71456e6e28231193d2e065c08a42a1bb119c46a4f1b826e04cc1b54e7786b21b2c81084772189393605c90dc9c7f12ac0cc8b4c8a17142c1bd4b0d9c7e48c45868ea09c7f393473b822f1c7d399e0638ec081ab04cc0ac8ac701aa456a1c2c381070a38426c3cd871cce3c6a966c20d20d53fae1b286a71fd63fca901c5f724054b2e73c854b0c0d4b261848ff68f57063c7d5432d865a1eac94b52c7803a14dc1de83970e231c442c752c5849a2ba2906c541047a4832961c7db205a11ce83384730e014b0634f8300a57f179c2f0898a8ec713943b1526fa076451c0188120a01f403c59251dd862e4202832d01524160ce411a86e28fc70d9c0c6813315da061c8328481009d13de3f1926e878f47740c342a7896204dc34f84f723da066c15385111f5639e48a38fcf097a0f1c2a58569060608242dc51e38222478a95ec12102ad2f2e1a08bca80d70a5c0359116a5771b3419b52b99e420e0477252b786120de295ac5ff1585459624e9164a36f11a48db45238636148c33752b3a216042c14a866105bd4ab636592aca563099c1688264a55f1b449565291a0021b648c8493389ba127c4999290a0bb1a4482e4665863219927bbc6cd1eed457624e915d159d051e0948317028d4ab61889010a5571a3c1939020a15b0c9c85650bd82220c6c85e5289891211ec0ab45f98bf214c28f4c67f23d1381670292891bed1c4e34d8712a55315b47d348c188c2132c26688c0a54f34e470782bf1bed19ce2a18672874b15341d252a587e20eec1ca439f87920e7a7d5c4ab0a2919ce1cb8fab0ce54a8e1cb8fab0cdd4a8615a82b91b594a7e300840aa53b1b1c337529b990e1c8c65052998202045294bc6550535479e17491e69c2b384470a9295870237a2948c3112109485e1889216a50f064c92752858a9a16ea22bc457094e143201fc03f08110d861b08eb8a5030d9c09e527d82660564563923f81ae05740c052358bc213943658f8b20d21f72288c19b0a2112fe22384be9e8338549408df484b3096424747238202195408a87230ce11d2608a87490731207e32a881e9b0b361415d82b51e0d36166c682af1b090b3e1678f40883310bc20c41038206058287fc287032e01f42c98131026a2dcc87f8151252a003455a812094b3138c2728a58a41f065c03e81509edf064c7b751e79f421e4c1d1851f0535324e6498267036d471e1b391c70dfe483c91a922113461274272818d16c6042c8f38504a46b06340999064a4430634099869b20c9483e4d08adb134d4776258804f82b205540278031012d4726019854f0379471e09e89a4a37f465403d8faf042146ce2318120a363465403d8faf0431460e32c82a4a2ff02fc85280b301f90b5e16b8ef6a17314d42b183bf0c661632518c5390f8e0e543e58776813302641134993932628c2427c6cb06b211141bd8477109d3c8e1ac86cb0e0a056c897494586c60e3234cc69d0d3214c47fe89449deb18748c94e839dea3c8c0f68e8296f30b1412090b9055200545bc517b80a208040414e6d9c9639b40f28e30a2eb353415c8e70932745d44c982371a0145d611e823919b528c673b8a31132544862b991bea23f1a5c1785107822220c287fc133031a164a561c343158536666cc8f2b05763a2a872c4610d1143761b690c68e2b0dd402a46318d4e1c522edd02310021f143fb87570fea40b43d784df093e1b441a98705067236a41bd816b064618c225fc0c70bb6064c25f84c30846124c0c043c387861fd2863c133031e061a85cc00f001a0904111852f055142d600d853507ee42c61de8394a157116c8b05097a1720574563506f8d36468a82ec49d247d41560cb8b4ca083454482091d09fff137c40b4ff189be14127f5cf630e1d3f8e0a083009edb0d440ba4f5386d6432a2d3d04924f1166e2d3859b20c53d1e26e8506967b137442445db83262cf204fc5db013d3a9e21791b29bbf0ab49434cbb8d4e47225e2c3e30bb92e8632c86889273137449c4aa5a05a3dec3688aa4940704bc5014b4186b227aa4a4c355129128ae7a38a2a963b3bcc01a83a50aae1b0a565c5f90ca5213e42787bc94731b2c1849010946308ec65d4a2b8fea) (ReplayFast.packedGroup 6 0x4a347be40ff9c22000411a822f182e08a42c5851f0ac603fc6cf8c9f1b6600e410092ff1bb631246f38259055a0afc1598d330b1a376207fc58b0ac6147c7088001046a305c114820501fe07fc6db8c9b00724bfc6e08259055a0afc1598d2f1b6a1636082812081ff305c000822f046a38442c5858d0ac60814022808d0a3e075c29f8c990e5a03fc95280e91b4d03fe3e487d30e2e1ccc07f806902860514696803702360ab416a82591b5916362c68daf0ac61c422c6c5630a3e08a46cf8c9f1a3216246d98039011e014c29c92ff1bb6379c12c82bf056634cc6ec8105002d162e0eb8e110a7e000411a822f182e08a42c6858b1b3e327c2c480390a724bfc6ed8de70d5a4b1c2c78d33101e0b44653458b8b1a162c00082350ce61c460ff8c9b019e3452339cc171b5d16360eb858d1c22000411a822f182e3df433988110e621c44102804500cd1c46000822f1bd119ce0eb853f0452163c3398d9f193e00e497f8ddb0d5a379a339cdaf0cdb07fc6db8c9b0d5a00e497f8dc0840b081462281ff18850816102820b1b35163629f87770f761df22c5c1d70746000411a822f182e14e42c4820b01c232622c4cc9f0196346229ccc491852033c61943a38ac60ef4010853f14621f1c2f2928e805700ac29f83970ce64a8c20285e30a3e20442c442598d5a14fc01081fd04b20e542f385e50cda20a42c842598f9e101441588110cda178c2c840019b9200046e6853f04b20ed460b8d9d0bbe08a429c83a31baa372c2c581b7037200f4019854f1a62311c1ec8dd1057e07f40a2886e874708a41d185590b1606ec01c8ca48a73372c0eb80011b9a14fc12c83b5182e36742ef82290b1614e41d192cd258a07fc6ea8dd1188e36c435685630e22163c9638c9d101e34c401c8ca68a73305c6ce80011b9a14fc12c83b50b16075c2ef822925fa371497d803925fe37542d5854f1ba218d43568591101e1f2c1cb8d310a72311c040811e872f00ac1cb458b8ffe0b440158d30800309641da8c171b3a08a42ad80411f1206fc0eb82ad1b9200046238781155a08046e88dc51b6214d431a85630b1a372c40692ff058a3e843c98dd51b8e19541ee40019b92305c6ce8041045200046ea92ff1b95000660b8d9d0452156c7c481d704b20ed42c58db103fe080c6e28dd10c6a1ab46e585911f5e20446988731028a00022c5cc171b3a0104114855b037e0ab47c481d704b20ed4023858b1a6200740a280690e562ba46e382c51b952ba608091e68b17305c6ce82290ab6162a12ccc171b3a09647c78dcc8b173ebc6e5425984b2305c6ce8ae9041a37440ff8db10ac6162c29a81d70bbe372c62383bd00420e4c6e482290ffe0e8c6ea8c550d5a00f4713858f193a203c653c7cb0a711ffe1688d310ffe0e5a574c2590b16311c60b8d9d0bbe08a47c48dcd0a7e00845748dd10a9e4b3424781bb194a327401e82d307ee34c46ea87ff1f612ba660b8d9d04522ba401e81b705a2372a574c58b188e305c6ce82291f1237341de80210a7e09642ef8d3115d2329464e90b50ffe233c6ea8c559a62311c6e48151028a0afc44b47ff85a61ffc6ea4ae99f12373429f8039049e06dc6ea83971b961ffe1628dc70e32372212cc58b188e305c6ce85df04524bf46e292fb0072372c3ff82591f1206dc6e88dcd05a20ef40fd8d311b9205440a288708fff08a460b8d9d0bbe4bf497d80391b8a372c97f8dd50b16311c0eb87ff1f5e0b442a7855b1ba237341de86350a721014408919d0b2114e6010853907d6048400a8fdc8fff305c6ce85df25fa4bec01c858b188e34c43ff8f8d1b991ffe00e81d70452305c6ce85df25fa4bec01c8dcb25fe375429e87ff0fa61ccc6e481450e3200046e383bd058a37442a785aa8fff00741148c171b3a177c97e92fb0072372c97f8dd50a7a0e5c7d883bd0bce37442a781bf1b920ab416281450e46371a2c5cc171b3a177c11480330f02374429a87ff25fa371497d86351b964bfc6ea8ae903ae08046d88dc90ac61ab42c5880d1f423df40658d1695d308a401992ff1baa4bf497d87811ba23e240db8dcd055a0b141688dc71a62372432a802b0d5a4a8c1dc80e31b9d1ffe60b8d9d04521e046e885350bbe2ba455685590ab637546e680e1194a327416282d10ffd081e103907c982f08cc6eb472d9b4608cc6e443a38452233c56c8559245216ac0eb8019008200cc39692fd18aa4b340ff8ca71ba634fc70b8e21182e36fc0448563008e01a43958fa10e2e0e8c08082e51f3237ca653c2351a6237346e88dc91b620ef485a8145008e1f4c39980688e5b075c1148c8725f632b46538c29259a07fc29f8cab1936328c1de8563008e0514034872d0e661eee3e587bb072a17942c64ca59c1a32923ffcd311b8e372401387190ffd315662a8235188d2ab60198aac9c4f08a456c8faf05a214cc2aa8e26a51b4a342c7525d87ee22a2713c229259a006c01e8e27036e075c0ff8711046a388470b8dbf0ac6011c92e858e8e23374c6e88dcd1b6242d41de85630e21385e71083bd1c2d389e114803d260a389c7068555037608346fb8e0b0d5a383a713cfaf0a9e15547135305845208d49828dd51f5e153c6e8919d8d5a3722713ce27233a3882706ce0d260b08d46e55303857e05144425301a60232741158c98a60308dc1168d9ca5ff))) (q (q (ReplayFast.packedGroup 6 0x214c60187e68b030d8c4d884a70f5606441b3834d0b0227ac8c58853202a279c3d18857133d16064f58317094a0d3436588890b02231242bd2e309b22ad4424896a894f0d9c4f587ab0a7206441b1834d094e215c80489e890af26cc4f8873305b62682253c7ab0a7206441b1834d094e26cc1c289f10e66423c4d044a7894e1c9689389e8894f12fc36887ab03220d8c1b38625094e215c4f244a786ce18941b189b713f2278450392e11842126425387250752275242bc34d22ce215442b87f10fc2493c92388cf112226b488289ca919f26bc88289cc912318547c589ab062e3ca23d5c7ab1119222e3b1896a8a7314e446787ab06ce0d34445889500d62212445c539119e0d9c4a58129134e0c2c41c455b8616044469b4539919e1eac1b3834d0a720e0419f8945067a222c26e855b12e61b3481187f50fee1ebc3ab90649117137444a88790d9a462c42987b1202a0cdc19c86e317522cf42ef8235045e08cc445889119ce4ae472d84530ca60ba424782031d252516449894b13f9156e24f92648a730644708407780ee06ea16dc33f0cfa2bdc8518ab507221afc8f485390ab60b6a467c36313611eae438819102660d8c1b3834d0f56233c24d89b113d61a5c36884df23fd233e85489ce918b493c4e7487193c6064409984ab02b248fc034486f93f627cc80489fc9057159420f47ab8f56064409990a91056277c21889ce905710a40998191018e0604269815d084611fc56347ab93c610a43d542db8cfa2bdc19f86bf23d20b6c1c8482983da3a4a407c21123f208623ffc13325f11f4e1888e0280d71b4403547338d2e1ccc88b47cf8fc246921e0c6d307811f2e25491188f8f076c76f47bb8cf24ba23d4c33f12891cae34f872a8e931a7c8d04745801a06fa399c7a902520a5c821472d8a0a11ac809472b89524682391c42f0bc21b2c50486152586210a388d23d164919ce255867321e511560c990aa87a712a422a85ad20621afc24883d324d2155c8ec469d80b24482339c19b22c22acc28884c12322190c802869b259623b492784470b72188c14691950a5e0e4416a86888cdb48247f481728c6702cc1d245dd86060826104824a8b4713ac7b2459b826e3f3c18142cf8cb20b3a2c8c1371ee1163e34e85950d8916362c68edd1d2a0764735458d8b1a394c0f08e328b1b076c0f68e8e8b171e847a745898616496a2adccf505560b8c00788c485b72a2416d45398daa3ef473043fb852606441c743d986be441a1dfc19721450ef61858dea8773065c8c743a38c2e177212cc36517ee186465d424f8b462b2a105c3650609081634d84ad0b361b120ffce9703e23a320fec19717d5071e226840c81ff1a6c9488e7881c300dc7d140cf833242aa046d277119e1bd2036c19d24ad01a60cc8faa80cb0d3c7844041824e42fa01dc469214100ae2a4863f0c1100761599296801300ec1fd4001982e36bc0048e1900d200041178c171bd20104114855b037e0b147c481d725fe3ebc11a8aad041a07fc00e806501d230a46518cab195e321c650802b1935019670d8dfb1bde38746418d3b1b7600ae17486ad028a0404196401d84523e240ff820d0ab62ab402081bf058a0ab40eb8faf005634f46f88c531bfa36f40a2801d15d2011c3958062805708a47c481ff0ab62ab402081bf058a0ab40eb92ff1f5e08d4319802b040a19b46978db51b6e0efc2c88145003a04044078745022900ae319853503ae158c0328c4d18ae312c356802b232d019603290b880d30024000822f0bbe08a46528e071bba37dc2ad8f89155a16ac0eb820d03fe313c7058db90ac6011c0748e09077e42e440688111f421cc40e382e91bda0b2c69c8145003a01a2032c80d1f421f1a010c045004214fc1dd80652549002660b8daf011a00247088001046a08bc11480cf1bc632ac01c92ff01c23ebc16885291f5207fc743811f1b7a37f46f882e91c460acc02e839307b201b44ff83bb01d2386a070c22900724bfc7118dfd0042017469e8151028a0afc0708df1058a226a070c53f01c1033e04680211c2214fc0008235045e177c114854f1f5e03fc97d8ca3190e4b340a282ad05a60b146578ca12536040406740ff8452153c7d780210a7e00e424785ab25fe083415682c51bb634cc6f38dd9028a03860808723019f179c3a4408d8012000411a822f045219cc0468c4918522a14629408d84521e046f180e1195500ae7d081d7040a158c00cc2e90385002600483b9077a000411a8019005630a40778ca8805703840748c50803300241dc83bd000208d41178c9f1892038c6f040099c22000411a822f182e08a400c80091b3e327c01c8fa925fe0ab41688de71a66082c6ed4009803238440008673046a08a4004802b036e4b140dc800b185214940e880ff193500ae15682d105a6321c657820b194500262bc853f07263ea412782ad05a20b1407080cf01d205441d183d7005602346268dfb1a6e37ac0108045254a0404004402b8056350c62b814503fa21c2015c6ad005630ec69a865504b10e8e68e8d111a36082e356802a81ff07ac1d140199c22000411a8c1701fe00640108589041632640708c4284171624102856303ae14fc11a822f0452082c97f8c4d0a72315c7be86ad251916260eb853f046a08bc1148d9f18924bfc10085891bce36cc6ed86ad0ac6) (ReplayFast.packedGroup 6 0x2c6489e87830e3a1cbc0e0831100c50e5605184bd0726132c207822d04af326c54f4067971608b403381ad12d5092e10181d7171608b4044824b05a22c4453f8c5115f9092e10181d7171608b40448be30b9226143c4824b14fe2a1c165882b0caa2a3a125c22d011231445b24067971608b41078257072a2f041078b8b045a095c1ca806705962c1a033c20f19322e2c12b822d072a17c454a8909004e02241568be304962ecc4c28c5107e619543c18b6517b21e5c397856d082232741da80668be307dc54a439585a2096c5828a7f03ee242212bc22d04ae096c4b54257821611ec244815717822a5463d81f710e5092e64c82290a86153c2308b0717c60b2c2e48bb3043a19543c187cd100e0e542af83b50be216e2107cbe9041e1e041c980a3099612f412682d1058a096c19e840f0496095c5d88bbb16be2e3c1fb81e1127d095e05184bd0726132c20787810452083c0138b8b0112329449f8a3d0f922c04587827304ad3296107848709120fdc5d28bcd04960c0c5b881e119470ba4494424b841e092a3e4c5431f621f2438c877f04a62f322dbc6c10b6d328607780e304c932762a486470b7132662b38c9899370fdc4c34c9988c215248e54c87806e46ca641c46108c60b241544c7b960e051454a4c73950e051457e4c6d960205145454bf188f62fc2633ceeb19b608d47504a93a40e2a4c1168eba98c7318c11b823b045a390a631cc63197e08ac6694c63845e08e46594c61846e08ec5a74bf587ea2fd262bc4af010240621f8c3f11a163ce41fa8f3a86e305f41b843f187e23cf41f98d0e87e30fc41fb8d0c98ab2874475884f143d2c5e6c38b171a9e0af46c74c539eba0daa628c5c908023e5c10e4c4f8d463f0a49cc1050239142649c85088cc7198c6278e4b045a38f2627c23704623a7a626d30122b5312e1ac875e98934b3c86e481f832249b215cc2b9103d085600d8214828f12940a34c4789ca28221d1c6db0745311609b92ee9887065c9764c3b861a4172529c46314a500b62a3802c986709147dc402b8b9e00aa1cbc543072d30a6019917a94b3137c52c409d8492027260bcfa70a563f125edc12917b5044e279811289eb42bc27a4ab9861a3f421e5c3cb0741294e2448ab8945302d49244399893628a202cc49f21d500b6016839880af48640ea805700b11f1e292852d0d110bae7018de903ee0bac12a8c5885d737a470181e11b8509de26f8ed283ff137452941f584fa0dca084c2c902123e0a0f5c239047632620f4c1e903d631840fc81f718cd07ae0f48c631d1a07ec74b41e983d207ac0f181e518f507ae0f48c6d03d63b7a0f4c1e103d2079c63941df83ea077c73681e103d239520fac27703fe07b40fa8e9084ef38c471781f91c69077e0ec81df0f8d091e275834a847f06e40db8527242506165738184805300a4573823e835315040d4423f84fa00a40c2c18502bf057c10f4029805209f445f818502be189a014c23f067a092412082470452370c13e813900520bac6d7837503b2305c64382771a81305e13e8139056a0b0415d8deb1f063802175cd331b3e0aec6ed40299bd238ac1ba8daf03b200a464382779a7e48343168fa4805315940ec8029034a1dac3b68fa10f1a070c13b82e50c5a0a8c70982eb1be5251e26f894697df01ec8c34aed833218f2248c49124d112d6258818d230100ee14b835b025e0c2c8838f5f096a00ea565c26d0ff92abe5f78f671f652ab6240906c93db067485544e789ce064c1e647db80fa3da2380c1112411136e24d91a50fb627b220ac4db07be105496187010fea11a42814aa9a0b6476a544c10b0cc227fa542c36307f529f60cb922a94630d9c576419b833618f2503c18b140304cc85449ff89ca44dc3ae884d209527f614183488e231b3427883df0e2127d622980b5253d27c6314864a93df0d9c1fd47a98f52352c15982b722e927b63fa8bee8f471e8c7278e41045a32f24e8ca01222d166e258869f207616442cd907a939b042c4e5c199232926be27384510a19251657188cf8cc2442a462c6cd09ca482c89b86e300460224448c0ab0e6a094a3ffc18b0ffd22261a98888911713a42549100889f12a422748898da2185438248578cc22b8a40cc4a525d6434c90b47a99a962abc15882b51ce1131e10791c885b706443d482da892f133426384968f5712ec25e85688f4b170c2a085e9103206a23d1c7a3046e08c475147a399ba08ac668479189862aa22fdc4df14f901062528321008117c62fd85f08e6700f416881b68dbf171c58c46cf93ea40244fb466399b232e41158ccc8b031b448b3902f24e514e618b8e02894f46ec234868a870b1afc36f864a84fb0d8c1b3834d032214e43d584a70b0226cc4f983850f4609f44f786d10e66445c4d088530f62405455a896b09ca442c37183390cc208bc11982350d7e467c673848f1cb509f63d183670a7216044f986d10f560d8c4d98129070a129c0c8834d094a0c5c8b3888910a621543d890150fe21e947a5911f0cce198c2b184e50dc60ce42ef85c7083e1e442bc83170c560dd4367839113a24ae48cd827c8f470d9c29c858113e61b441b189b3094e1eac0c8834d13da1ccc88b89a110a6405455a888a8b03160425f84a703220d8c1b389b113ca116c92384e5118a277c4f589d70da2445c27883df0856)) (q (ReplayFast.packedGroup 6 0x1cfc1a682e50c26040414d86570e420ce402680490f6a1edc3f08ffb20ce05cc05e420d804a2be45a78b3916962d1c080863507ee02ac39c873d0f2e207414d85210bd5070e003911b1715058e23091ce8143084c0ef8908800f2f4c050800717d22c541628b57045a0224156846108c6009c0f6876b0eda3e843bf878d043a14742e585cd05560b940e1827508be0ddc0b183370f6e1fac53c801d14f50096012802315f106d60fc8b3a81e30fcc5fa40a1800e2ef2031c5f10ed5010e1f583f307ee2eec5db85510dda1904780401d88c2118c60740198ac207e43568fb6800f2c540038025045a02241568101003200744c287830f0e1dbc3cb81a50356075c0f881d90a360a6c39082e500862d8429d8bc8803b0064003801d06620a54243848901422f045e18b1f15be0c0c03140a1814207645b040a1845a0ab428b8b60803b00641988bc30032040400382ad09962f4407880a117822c7c00e8ade81e315c40eb81ef079e2a42050c0b90ae200941168089183a1dac3b6877f0f261e3410e82790b82148431587170536188c02182e5084d00660808007004a068414a822d01120ab4230848708f607b401382d905be1dac3b8876d1f421dfc3c9873b0f1a261400c8253043a170429087170536010c1729157182a154437686830a6215b4362405188c2473200ec17d0706122425e847b01a6036c0ab850d033d0066044822d130a094c10e851d00322dd45b885510dda08b404480ab04f20fac4a0400796ae2f4c14a822d043609ac0518461091211ec00e800700a20b745f185590ae214c402f85cf02ae31ec133887880a32f4c00e8007091211ec611857100be055c028405f84020f3a028c2ad05a6308c02882e50ae208b402f80a101e2051458a40f1845a02245538a7f0caa040414d879d0f261e64363878b0f0a09d410e83270a3219ba050c2d301120ab40eb81f703a22a9c53f80430caa008c080829b0e421e6a02fc879035a21b40fb8aaa80a308b410d80a3091211ec02f805102ae121c23d8545040606b4361896f10f1018e1c18fca800f2f4c14a848709120c0c00e82ad16ee07841748063014203c43cc9297000e04040e08b0f0eee3e5436f40f18ef61e1400c851d1631028603182e9045a086c13580a3055a0284169826712cd02861748b131832040436f87830f2e1c7414d851f0031018e1748295045a0ab4230855500c602842e785310abe00643bb87951f2a2c64290829b02022c1c1698b1281432f8c1698c1e80c7198416e825b00c632643c08b1125122a8c0a2887a80c71984243847b0d8625fc3568c12803b2f4c1168089130a1e0c38e801d16ee078417480618aca070a00cc1e100310076044822d130a1e1c3098063003a06d4050856d17d20b4c12d80f1011208b44c28789103a1e1c3c185c900c230346038f170a7a18b47eb40f18c2609ac0fc862f0c962552050c0890436230412d8b0700460404390804303a100760318089045a26143c387830b92086c4848f8903f207dc0308781152a2a64169801d154d018604482ad16162f745f9802302020b4c0308c0c80c706b4116896a80c319543cb85430e42201c2af841080bf133c26584630ae23efc0e980a122f9009e01281ed034900762a7820f00c600741068203035a009c7d78b96804f2e4c243848908f6055c5cb8c6d058a2d6c18188a0803b018c1078661171602242a7848708f6018411481bb007a009c00e85670c8a16da013c47b0912055c2a18027055a2a2c5c98b97160205141628873171e040438c9299072e1d0c02f8716803b11ec244854f045206ec01e81570a86009c1c9808901460ab426584bd01e200741628bc118f602a459091e51151007623d84890a9e06ec01e8157090e24f4181801d16c231cc5af83152532195494e874c803b00745488bd11762011c2e485650caa04043f7401d849a079c5518a8f0b92159432a810105d2107c3ce801c849b21cc494814505d22a3a078c54f037600f453f8b0516222c1c2e482c51606195449e8afd008e0ba40f3882b0efa0702030c063041e19841c9854f049a09440dd8909007a095c23d848902ae121443f8395152201844c08b1f01e20f521cac47b0912055c43f848706521b044c6425788f612240ab8b9318da21fa128c25b04a22e5a126c063041e095c1ca8a8b049a2a521cac20f00c6095c05184bd0726132c207848908f61cbc0ab83950e6a2e4c5d28c6d24b91cd605184bd0726132c207824d17be49740a28bc08e5f0b445f443959602093458342578a9e122423d81bb121200f40ab806704962c1458081e7127a2bf2125c0a3097a0e4c265840f10fe261c0a283f71799019e05184bd0726132c207825680c7083c1c980a31716132c25e826b045a019c207806304962a7c1fb8987153e0fdc05180271716022413392b1058a29fc3e48a8e8497028c5c5822d04d6122423d824b04ce4ac41628157072a07dc3978b0f028a21ca397c22d004e02241fb88908be31dfc1294395804e02245e68b0517620fdc3e4424b814612f41c984cb081e24240fb8c9b1799018e0338b8b045a009c0448063179a0fdc36f87350155018e5c5820f00ce06b41ca822d091211ec031810b028a055c43f40639716153c10181ad072a075c2a1802708c2092c2b385310b82018c57e8faf16c9018e1168089008e) (ReplayFast.packedGroup 6 0x1b0c0ab84c7162d06d633489e683571b64353818f026e133427d84b11812055c2b9807b079d063e09b8e87060103c609b86a7069a0c02032c6d306ea0d1c36c82a5069a01944d840bd8266063c0c1401d817a00743698375068e23941a880f10da623941a881ab1e2a0c245fb89b883571b4c472835106ea1b6436d870906d606ac4fc804d0b3a224c362831b022212647af41ab863a3c720d2c6c51cf212a40cf40f18e163cba05ec6d306ea0d1c3699129123500763698375068e1b6436d84d500be0074353813f06d2062404c80cd01b203c405e8c93001e0aa41838163a5062fda05ec6d30d4e1b6436d80bc81e309849168970817b0c1418081cb1d0e14c405d826712e233ec6338377152502ee2aa8551162d007636980bb06121b641528375068e007205dc6d31371017e3698b9080a31ebc3de404d8db21b6c26684fb026e12c4888820501fe16742b492f08093118c3d940458bc21a84592404386b211da012c62d188d007614b8efe80331b441a98379204246dc3e1400797d2001c5c5801904923f4a00cc051003a0ab40218019004a012402681a50ee6207460d805f1816150413582ad1826308c20185c3008a0ed45988bff07d60e82028c2ad008600640128049009a06943b9881d003a001c5c589090492014402fcc231836150431685c3008a17ac5ff83eb07ea15341cf8c0480a309ac3258c13184618bc4aa404d80322d5a024c019046e2d5a00ccbe90092001c5c5824105a6013400c8fd300a2301a00cc47b00920b4c24386c30086255c02682d308c2001c5c58b7904820124021801d055a017c6038b0f182a2eec60c8bcd0202195429b8019101a20447d087930e624a5c1ee82e516e23eec1008aef153e051410a405f800e2e2c1208fd280a330643568bcc809b028c26584bd0bbe013478b81c71f1d013611d85df00920b4c230800717162de41208043003a028c26584bd081e261c1fb80bb17f22fcc5da8bfb178e170c2b085350caa1ab43f64049808600740038b8b01460ab42658461091212f423d804901e2103c5f4824116f21e040ab80bd047624241018051162229fc584804d0c5a170c02f816280a3121c244830319362a645da8bc700a22da205ec47b0912055c5878a9f17762f340118145253221cc3a1820315d22dc205dc3f70c5a2fe2033c53f0089017e00d881510363e8439d928b01562bf404382030ada3e9c56840498a9e001c5c580bd048a01242cc81bb001a3e4a028c14505d221ea024c0071716182c1f58c330dba09142e9854f08c22fa45bc82d31f2600340dd859f1f1e2c540118bff184e0ae45de4043808607640f08b3b008607940f181e1000e2e2c5488bc104821e045e4404380862dda022c62d0b860fdc2f5404383ae00740038b8b055a0124011805100be019c954856d0086318402281ed03de2a447798bcd1f0e02ec3b88af317f21cec04383f7015502ee77982ad0a823e1c31685c30ee620742f583f7178d01162b6804318c2075c9548b5315aa011440d8b4f0c5a170c05d8b471de62a0c0fb8b3a817702ec0b1c53f0bd5010e2308042808b021c01184610e7610140228b4701763ec40558b5518c215442e9853081770fac1f983f716922d3c32385d304923f62022c7410e76021c2308ef30a9a2a0c29880450ba602ec630841301562d241f5839e80cf014403381ed03e22f22033c1b51695017e028805f0ada2cfc0f88bdc80bf01440eb83cf167e07bc54a405180a2017c0038b8b00a202f40eb8163152a2a7c120823b1f12019c54c4163800e2e2c02880bd0092075c244847b03ee2f041208f8902ae2f345e3823b049503c626584bd1e2e3e3c1e4840c817b11842e985550a6101462b6805103ee07ec5e440518ada014454d81f9152101460eb80071716149401981bb048215b45ee81d7000e2e2c2928033037609040fc8bc0809301242b68b0b03f22c12024c2ad000e2e2c024805f14fe07dc582404983ae11840128af9046e07c40f78b0b14fe4aa42b68ef315a22c24043854703561dc439d80ab009a010e2e990ec804f0034113401d97a600740038b8b17d2090488d401d84d6001c5c585d9003a0b8c0b181c3014609a4028857103be157c11482ad117e2cfc013876b1f422bd47be8b64803b00740eb81e103ee07b4597825d150500760038b8b0386245423088bf0bb209ac2658485003a084c5bf85670a6216945ce842301da2caa00ec1c3000e2e2c124804305be24542ec826b08c215c400e85310092157426684870e1e18843148653087a0f2a024c5d908c215c429884cd090e169438786208087001c5c581c3117e0cf41a18249045200942ec826b055a0b240b180430426077c0248ad5165e2d3c5a58635164d0126243848906062e2c2ec81630cc222fc013876b0ee23e8439d8049010e02ac27180bd01e22d7c49b8bb881e30fac1748b7107ee2da43138557001a0e9a05ec927125a0ddc36687b920950126243848906062b746518ad68087001c5c585d902c60b240e188bf049208a401282ad08c215c429886270a66155c008808503a207540eb82e5041a009c3b5879300862b745688aef15d62b94080863507ee0a6c2908b308087009c3b8873b090e12241808b8b0bb211842988557015603c4026804900862ed2026cb0f07ee2c22024c0270ee21cec055876b0f26))))) (q (q (q (ReplayFast.packedGroup 6 0xc1418182e70006132c17b404386b21a2c349869508da1b2c27984e5201a213c02192dd0ec240543f38c470b8a14f411d83ef0ef10f2e807911687930f241ea83c7069a0f2a1eac92b221e248a1e5c4dd200e042c96f9136879324bc4b18925052e401c08583c7069a02621e3c18d02660f1c8a543b589ba2c9421c91ae80a30d3c8418051256d0ea62b187ee820304bc1ad866d22a21d843d892bb02021d5c90580230d9a0ce47bd87f5202a1394499905f1e8e412c37183f5022a14f42e385eb103a1d321d3c35b1e921d843d892bb052a40542728fed02164244825439f895e450a1cac19700f60a348df82110a9e085a10ec4530526065c099827d02723f948bf415393ea3e3c5144135854a460c32d90f4817b0e5c0cc84ab1c7e02f403d918106d502f60cc84ab223a0e5c0a980bd1c7e06647818c49072a033c09a89bd1352271c4e489c30da21a5c8078702826b066471f80bd02a60e5410e8e05232a01ec7ad8135101e0b441a3439598920e5447189b713f61b445014395874e1c5446e4153817a087471f819900f612ac858839f232a054c0ac8135101e0e541688e05074f235402a89c4873f066485880bd1c7e0e9c1cf92f7138a26dc96489a2874f06640c7439f9892235446988e511c619ac46840bd817a130c86d421d833212ac10e80bd218e130c06e850e843b0a0c4b58291051a38fc0cc8f03095631241cf86dd201213a44a6821d21f2143c22383a725ee235c47088db1d4e239a1d3c4ff0d9e21bc4db89d51d7227821cfc291050618341cf8f2d074e27742f189d8874f179c2f289f6873f0a344fe43979c7e0664255807b07720a344e581350262203c1cac03d02420b441c840f5801603d21c9c293235103d614681b1101d00d626984c3016610fc0638409006a03d21c2c27d07f50cc60c99008862b412412d4307a5220e1216cc69f21e90b0e6318e571d4a08c467142b986f61ef43e1902d20b6129a0a3c75317b6042c0a3429b8d3a0c0a147ccf11cca08c475a4281855e0acc74542798e2a23f213ac381027909861c1813c84a34bf497d41dd8b7a0944484888303b9097e7a28fdc81b30d3c06c425d86a24a4a12dc4ad0d361af20bed1f501fa05f4064425389d6103200dc01b0ae909460008cad1ba608c46d5421d93b626f438a88d8841f12b41ea420d8aaa096c7d741af8cc2412a00ec01d133e02ec10691e31119007605d899f041a007410e888d0082278c10789e6803b02ec00e8251003a06bc05d811f133e1b4c08889e315b6083c9689254835f02ec4cf801d04a2278c36c82a50176047c00e820d0da62b6c0d7825311dd09663d7833a84a3223c56d88668493231419d42459bd20e0c77642419cc62652015c5670a9200ac14085b8843b087401dc111007626c210ed01f110d06be34292d110ce04446c18d8b064233ba0a7c8b3248222ba05dc14f133e090405d84d5003a28c410681af043a30ec12488e2843b06bc26a8a310db2091412e41af8d92407485b8249136d053e00e80bb0da6133427d86a706ca04dc32e8feb04b2071c6228ff30c3218740098105043a074414791d722de0d2c34e81af029e0862120c2410039092636c82448177007405d8241898214444f140bb933e135400e8a31041a0944470820d003a267c128819709aa28c436480bb04be090425788f90492240212fc25d1876238a12ed24111e5095e73982b11cc909460cb84e50db2094430384b10cc20904701910b054a212c6fa875b056205a2128c6c9216e407c5198365038d070e21c84f7164901363169068803b070c12b801d04a201345114215964a2312026c215009a1c2c7f94257803a283c00e88a5003a095c4e091e30419095e0e1820d04ae204c3ae884d1289095e00e88a484a7044418588130eb21e7c1298ae284a3094436c82e5054a1b4c1a3905084a719841614251803a265a126c00d22d5070e3698347003a2e040e1424b9d0e0c0a124c66909ba405c2804245a0022aca0e3c1c70cb9090636c8365026e3fcc7438154843b2e0c0e842158db21b4c5d082a4841f1b6436991ed02c61a22106c6d313d10816085926083f70aec72f41c7988a3fac7f9838f020a06d612f81508357297c30e8a6c834b137c758418f871a0e3c143834a8313065c9024123893e0c441a78da8820f062c70840d9862612746d4401d803a267a032c10100461bf494b405f87521614394401d8da60dd41a3806500be007405d869b0db21b6c26684fb01b20a947b181071e5e0da40cf81a5024612a42b4853081b31b4c1ba8347003a02ec08f80d882c71a6c2548ae30a961b12091c69b033e06942a58ae281b33c2c78e80d38562364205dc6d90d361b4c303904d1cf1026689b8123257501961ba80650da61f5a032c0650d4e0d343698375068e1b6436d84d502c6063c09f8189003a0264604830103963a1c831859d0176036406680d304ce289c7c086be803b00743698375068e1a140da8f32831f0d34032816306ea063c0cf81ab0da60d1c3428f3306a24b420d5c6db0da6130439584a915c62fdc28687c72499058e1a881630356063c08f41ab86ea1b4c1a38d9082c7063c088885f069a1354032813f03121a9c36c81631811063e032801d0da60dd41a3818f0356070e3428f3283570d340d58064831f1b641a686a7031e04dc33081b50962) (q (ReplayFast.packedGroup 6 0x964157c19711410a3e7868f1f05663cd212fc22d046a14643768eee84b31b4408891770ec21ec419c822d1aee2b6428c4233867e08cc502423d8eaa1ebc79b833884670cfc130800906820e0c11889a3134e08cc4d084df221214d2119c8ed032a22148f788d0846308cc28b82fd1f0208c2119c69f0d7e1b147c08483258108c634f90d1060907be19f899e80130cfc004899e83470b0c0d1823d2461068e65a82331991018e54e81ee80130d044b5843d070e00240d1806304b2198c5ca8e4b0462155a12cc06303460e1c15e8e5a80c7068c00486e90dda1bc419f806300920e1c7718e591756117c2a841a380121bb421e838704b208ac0d18ebd171215441188cd48347096411b822b00121ba437686f105820af412f81a284b3002437682590a922d641184259887a0e1c1fe409d998208b47224009867e018c024843d013a0e1c1a0800918c600840f7810303420afc5b686ef0dce19647c181092306005400780b701be084410c81cb0a9614c41f184d704732d441178b3283df38f41178e6e834311dc1178d528207041493a402184562a7411c82bd03423b2a004c063087a0e1c0048a9d09ee0af47e78b6c8013018c14a843d070e0e0c19f8e4f1c96395c71c8235066607bc0cb802100121b9c36a8b6d1d0e0962010c063052a10f41c38341067e13ac377906104b22db2004c387166e395c19f806300920d043798fcf02123524004811101be03340738e5118b634840108e5280c7018c21e83870706095c73f8e9d177a2efc14786f10205018e21e809d03ae0e1c1c1834106ea1b746ef8e7f1cca3c1c75a82bd1e261bb415785c70a821c7c31b8f0f00c6039c67840638112018c906443d86820cfc10f8221002a14bc1548257032e093212bcd8504ae355a157cf27055e3c4219bc11f0f510ad6368835f24c645da0d1c38706820cfc37886ed0dd21ea402482b5046e08ac0d18fd5156249ea0d1cd67057a35ba04ec261067e027450f809d04c2068c0cb8877022206748f089608347065c28e809d068225ac13081a3116e044429b431f8ae615a40ef42b59ae60af46bd41fb83f60c7c6b982b51d990c7e15d82af1ae107ee7258e491a9107be65a8cd9055e0af415d8cd719ca3f3c646409d870e027472d81fb067e243419f8341070607ec04e896503de0d7c73481f718ba037c1c18b4516860e1c1a08cbd0f460c7c2a341ef867e07ec29a409d868225ac0fd809d067e248204ec43d013a3f5419b81ed045607bc06f8c68866f027419b81f3070e14ca118c6f1067e321c081409d887a1ba43788387068202742b0866303da3aa41188ce68ac315845d68baf24f515860f68237157e2af493d409d8dd21bb437881fb0da20e1c1c18341067e064445e835f0f46086c7c2809d0a860ce45f8891f0f6241ec4298ba7124514ce06f8c74887b07ec1c38383067e14cc2b0892103da07cc7778c71047a037c21e8cdc8ac30cfc1af8535832223aa299c3870ac107ee0fd851d867e065c08f448b801a3c12049c0931fb9117e379838706821ba493d810324750ff66618e5b045a391a081c6e90682040a12fc33f07fa1bcc12f8abf1faa2dea1fecc871579097e1c3834124f6198c081cfb504be040c1fe4337870e0d045e98e731dca2f5411585331d7e0c7e37886e924f507ee1a0896b066e152437686e70dde0e1c1c18341067e0c7c0fd8f20863f0cdc2a486ed0dce1bbc1c38341067e117c18f86631f0a14d4242c04909090c7e1af831e88bf0e1c2a486ed066e117c1af831f0fa1117e5ae927f057614cc66c431f832e0644461831f10cd07ee0fd87a3091601242b243378a921bb4368838707060d04051856308be14740cb819d0322037c4b5859311860cdc3db875b1ff645dc43a84df02d5164e0d18e4f03ee31722bac21b045613da22fc35f068215243768563032e0644461831f10ba068c1a085490dde1b9c3768563070e2d5c22f8d571d122d64158822f1996391c2b2c1091cb9158e1c38e730ac2242477281ef01be31f22b0c5331dc9096615e82bf1a92354c0b2822f04b21d522afc2bd057e352457d8c8924f608b46a34557858235cc1158d668aa30aec6bd8237047208ac64b8d971faa35ba2a4cd990a92153615e82bf1aad15266c682c11ce5151e11b823b1cf9150e89c91508a77153c7d745198a323b6a081c191020514de18f8d4c8a6b377c299cf27047239ca290c5590b55147e5d1822083f714740fd8d808a3b0abc1588d508a372b646b545199de20acc7684517840641aa288c2a5054614bc92f41a183423aec15d82af08ee3f3c74e44f7899a0aec6b182331af1133654b8e9e8913392c59a8d49166e3924242c10909ad11de6b68d630472351a236c6d106be365456482b11e41117e6be8ddf05760afc72d8f811df910f668282391979109e1ee833d0719104e2b683cf0825108e556911c84ef049c24f8276883f042c5eb4413826e451c2c985bc839f0bf42b881ce882345c494181868807051c42a42cf88120b3c20192a7001e05fa167c4091d0e0b3c2948ef720e110266fb8ded055e0acc1588e0f1b4a0b5c69c4403a54e2f84201440585ae131c35f44039bee369415d8d38839f073c0e886a71fc50fee00e8c2487bb1a6c00e870e87ab065c039815085cf1134302840a800704dc2a485b90a5615b43d5856b0c12) (ReplayFast.packedGroup 6 0x2fb40a080331dc248742fe91d702361bac12281df834231ac75b8d6926063b120d0c22d1a050506268861b2255046e157908b0dee3e04084c109028208b46798ceb191e33fc618811b19f905066358eb71ad23ab40a282b1110904260848cd919ae33846168c8d19be046e15881450776225a084ced918de35d47738ecf1dd2051415883f3113103062f685f70bfa0b94010816523ae0a4c224864707d2085c17d82f30396449489584610cbe1bac26b896b17322df41168ac0811f1bd4290808392d600be633802f010608b468040839d8600be11d822f199d00868578293211e00848518341005e0f1c024808300ea1e040df86530c96149429384490c51020e02480fb01e611242d585250a4e153c4f84049a43a097c5f6402fa1460d044b5808317d6428c1a08293211e07bc04786f10dda1ba42fe8fd3018241843d4804905e60844393802e8183047c04d408fa14607bc04183410526423c047914d22360cdc32585af0a3d023e0418beb21460a4c847811f0526068c03181ef018a133415d82b10dde1b9c74e8c8305e6042432c82110426038c2d285990c9e14c42eb85d504721222041d0a306820a4c8478021010610f40f7808f01f603cc22990610182018c26680c505623a747c180d1802a032e00780b6818b11dc2ba81a11a910306149908f0042023c07d845321460d040799061214e2fac1b181ef069a42bc37686470f521afc17981df006d023e8518293068210f40f78083211e023c11e85fd0e4e313483087a9009200be37886e90bfa026c7a2802f016d023e8518293068210f404186ed047900de48b891d123221b422188ba80430a4c1c88beb06c600844a1845f04520a3c57390af052607bc04780c90026014c0a0811b0182068c06886530c9e159c01b86290d3e14bc35d40c184521bc437686e90bfa458c04d408f811e09340d186f10dda0276374809a806f117c5f583630042250c114828f15ce42bc149809d0346034401b409d845217f415040378452194c0d1856722c618a412385270a5e1a1c83a402197d6117c114828f15ce0a4c01085f70479008622484f917d6117c114828f15ce0a4c1c881ef006e02748b182470bfa0f84031861b023e44ac8678485004207ea04ec03708be0a4c1c881ef018203142248beb04520a3c57381a301fa1bc437686e90bfa079404d8e871eb2449442386a90bba194204dc1a30cc608a404d403788be0a4c1c881ef17d608a41478ae7006e032c018866303461bc437686e901371ea420d80490abe027201bc29317d6117c1148ae7051e11241c881ef043e03041b1800f02c203f4059803701361bb427b8da30aae3af41158ee289ef106c69682bf1b59106e15e8550813713e4031841b0c9e159c941912b14a6026c37784cd8a9a2db210fc075042203f417d82f3039600dc10f84b783f6018c010ce9d00420ac40d0428f86c642bc1498391067e12dc0e48449051e16ac93881be851f153c2aa841a8393250c0df8bed0a9e12dc325865301ae085c0e481cb01920a3c31444b7a4ee41ac0dc864b08361494293862888bf2a844b5443d921236bc6f481ed1c050a868b18c4c83cb1a8c00b82a10cbd01fe4848de91b8601fc0f2906b1c4901fe03f8de887fb25dc4bd911511950f1e7d481b704bf00cc079421f8dda1ba412f40839012087c57380f901e60044006845901050e1e22c90de813b027472c43338bee1ba43768009068201ec1ca91b10b3212dc179825f8cbe4492031c06304bd0bf6258858f1ffa1a6487a42c38de21bb48664261852606245738fd322362024110864b188614ac2cd8b6a81c342bc0048341067e465403d8395096e41b47df915701c2310a12fc4cd1c9509660db873307a908f60008259047a379212cc0011ba508f61158daa846f23ac50f9109142d07ae11e81eb1b5608dc656423d9b3e2e1c64f423392962812118c27d0461068e63181a28463401c25a803102720482100c27d078d00260cb816504660d7411e8233067e0d044b5816500120e1c1c1820104621b442a185348403096411e833f023e05941728341001218441c183170402097c0a28a1b04c231941748c7884c300cc3c092290d7d097e6c082e91ab5080612c833f0706047c10081451b29080619f8341001208041c18c7e84b308f4119834112d6059419f838707061b441ae8f370a860644430423d8466443c0b2423384c20594172833f0682287c106811f0012184414b8d7f061622520b2c34112d6059413089ea841b044445b4201806608040db4165846608340b242319db608bc1169258841b08c4004838707060d0419f82af041a0b0c12f8259047a3c841fe82b10a4233b2106c2af070e0e0c7c0833307fa10f417e820c887b10f479043fd855e3c841fe843d9d920afc6b543fd85fa08f2199cfaf0a523a1a106c22d046a35dc1068eee85fb0bf41168edb057e3bc217ecf21057e3bc4683822f243a3cd2161cf211d5e0acc158851b1d910abe110821f051f149c3a2423183220cfc1a08009070608c41af8197033a0a3c48381a510d10a3e1af885f033a0d7c46f84df237241da0b2c165032e06441af823310c606740d288f084b32b641068519045e0a3a11ecd77192208bc90e8d9282cb0abc3688259067e08cc1c38383022208f40b2425983220e0c1c3823306820cfc004861111de))) (q (ReplayFast.packedGroup 6 0x1e048f58029000a06e40df85ab211616c4007803d005e17f408481df1dd904260bf8108823b068476340919d7e3b946958e9904fe3f343c540838122020c12a811b1dca076474c411b83b620a2048ce731cb607dc0f08c5f04aa38da030c029052601844b54085810639cc72d81f718bd020e0418c7d03da31d2041c1f3238901de2b68255247203ea030cec71cf63bb2024c2930092039c1c840498526191c04180298052047402480610526039c3ba864e80530124004806112d604740ce8029000a0a4c04288af145e0c2c03b8af7142d021676c8cf304763c62024d0a7023a0184014813b000a0a4c1c8833f0a222b9c88d811f0c9607bc02485af078e0e4412b81ee80ef0c5c5324049809214444d982970779012628888a3110222ac44e88b9052e02a4186880919d100a60148077067e01840028511001204ec149911b15ce0214024890b0c96131c0794085867e0cdc0f7402980c2446c14980770dda192c0308c0100ee0a4c004854b071e0cfc08f8029000a1a1c824837280ef0184149811d0dea01dc04280910c9647ac1c8896b01ce264c046811b0b5e1a1a048c0612235021603082930c9e3dfc3ba80f701f20214048407789fe047457b83d100ee018409d80050526446c32784290722137c0c8896b0a061fd43fb8f7b0eae3ecc4329151113d04ee14984530bfa3e1432787750c75047603085ed0441046e2978679242648a206dc1eb00fd01de0308fd300ed032e50a842d142501de26f849f00c20a4c03b8009015a10a428187f70eae1c040f740ad8c9e3dfc75580f880ef01dc03082932236193c21491d504ed02464c9896a80ef018414980772236192a03bc0770dea0cfc08f80050052023e477858911d500a60048061000a0a4c573802904aa2024079407789be127c00282930cc201dc2ec864f0c9610a42bc85030ff21fc43a9838511de2c8c35b88eb15ee240203bc0610441019e30988f909b623ea030c00506820a4c1c88191071617fc37a837320920184121855900ce089c84e8011001a41b48ab8619217602140de80c10c86085a033c3410bfe1bd42ac82930c2e2e8c327864b20da06b422c913a80c30d042ff82932466260c07386170c9d00de32785670ca5008607380e50ace193a002c00505ca00840b28293006e25ac2ff923304c602b407386270c9d00de002802105ca05941498229006e264c4048b0c806f008401b8061023e0b940b2869f000a064485780670daa19d432f8b17052a23ac50f82b51135019e2fe822905263f4c916880b0322023c2f685f700ee44942ca858f0d7e11ec37286eb242101863dd8af700c2449201bc03700ce0082047c2290986133c26484d50f2249ec91680910196058203bc5fd0bda3f4c91680cd108e10942984037806e0082002c021000a00de0ce89e2800b0084002803715ee019e172816505260e2c1a690af09be279c2c089ea806f0a4c172802102ca00141c5834d0f76480c0c8819d215e17fc2fe85ed12d614c403083d1006e1984166807700ce278c0478a55155e2972047c4df0b02295c5578a6080ef1aa42bc87810c8e16642b6848f060603dc09280b907a201dc53284df0a0a1fd47bd8177120101de03b8a6909be14143fa87f91ef61fc40bb86b310d60ca446340778d1e1ac48fd8832806f00143dd82e50042059490185ed052606741c5853100c21aa42ff8077006e165c2b584b3011d01de35490e105ba06c40e5811d02760c0a01bc29305ca00840b2800524061eec2ff85fd033a06441c585ed0a6201843548f17069a42bc17980370ca215bc04784b316de01dc1eb403781da085c01b408f85ea125c37b84bb097a0bda01bc1bb006607a401b406788923dd2030c67d23f90016172802102ca023c2ff86f50ab2001407280ad016206f42d78559037a080c5d18f791eb2313c18140058526008404785ff010a0b940b286f504ce019c7cf82d717c2002c006800f0236036c22c8f83000a189c325400585ca05942ff826704520dd43158643044e14ac5b581d10d5607240028061028207040438c2d03ce33120e0cd2303ce30da0a0cd27010e3362030c0610282021c67941419872078c692406183ee0784615808718690016486814104fe01843c7871d0f5a079400281fb010e070466341fb987234949458d28839307ec10f81c900c309fc3c7878d0e3a1fcc1098061045d087e0e4821f187e078c6ac421f83ee078461e41c9839235ca0fdc21f03f605044cf41fb933e08e413d878d0e6e07ec6794239856207dc63b421f921a050413f8f9b043d05060a08ed8843f09fc3c7878d0f5a1cdc10f832b03cb0444197411b85260302042c0ed098e194a033c2e500420594149808f0bfe099c04f863b03ae1bd411490af06ea18ac06080db08b211247c8811b0c96080c2d7811f17463de4113808503ca09fc3c7878d0e3a1cdc3f9821f045e01844cf8111111901860308d5f1aba019c6b0406180c207040238c40845f047c1178c851916257c64a422f933e0ac4675421f842607ec6638cf9080230ba109cd131ab2257c6c441fb80462b1405541e59db2072608f899f028335d41588ece823717643218f730c51030607b88bf0c9d023e010819105ca059485782932116023491b82af011e48745f6800d001e00cc0b080c101ee07244b582e502ca0234157808f0bee) (q (ReplayFast.packedGroup 6 0x17642b7862881a327d47cf8a28819b1d5c80a816b0dc6028c5f240c98896409a062d0ff02a502de1cc8f4714a210a42198a61241e0f841d583b121110236258819716562cb41c88e03051a02340e682cf1b5e370c0ed89208163214435f40af8fee3fc2056ca1d14e204441908d8c81430ca478e4091867e19f48688090813b240c7a48a44813723bc59188ea812f1d4490440958c2e18643158903035609dc827843104b6293a049c11f146622cc2ad8a1a81231a7c88c86490cfa2bdc35f838b060a12b48f4820680d70d7c0354083959a0b7203bd14507b90196184834f1b52421423584690b161ef2031c5ad00fa0e7a030c15b0085014e95d84e5221644dc90590f100c9012636592ab09ba127c7f791bb106a1fd43fb88010d261a5481690150f8a1c1450483790a7a170c291402d805a39d201ec4e90a2500e61b180be80670be417d869c805b470c016402f8786200a010c3190031003e00283bf052600140cb908f0682003c01784eb08a646ac2fe864f006e14ec1c78021006601ec1ca92230b4a03ec05980af190e44ac7df805306c6025c3a580c880430d04017813b0526003c8d5853b0bfa00140cb908f0346040c74e81ef08a600dc32784eb0042018c1598b6d1dae101c2d183e305fa00f4014402f801e0d040108293000a065c84786dd005e012401c823d012607aa024c293000a065c017800f0682423c29d8faf04b23d0c329864b0a4a112401ec0e10c5100e614983750c5600cc0eb807b043216947d680391d023a2472d853f04fe1e343f98f550bd2391c2e08220807300e413f878f0ede201464081a91e7500e677c8c750a8206a43d287731df6207488d8f551d5100ce1498197071e0d34484808500e601bc0a5814d236600cc01c92b9175e046c18f859103a500e6019808503da07640f88bd51d323c9418f859104a900ce0428e731cb607e40f08e85041238da017c5ed0682183c00280210526065c847800f1dc217dc1c782c3006607bc01790591d0e0ccc179852d0b760282017c02f1e0e399415e8f1280670a4c0028197211e003c1a08ee10bda122c1118fdd1899003e1a08293000a065c84788ed25ce00cc2fe85ed0c1e1bc43749277001e42bc1308137071e2d9c1ea815506c611f40b8803d013607ba007c0330bfa17b41a0860f000a4b9c1498197211e49dc0308225001e00e43d4804880730d049738197211e49dc0f7807725ce49dc0cb8039010608ac6b882c11da9020e93b8da080c300cc2f685fd0682183c00292e70526065c847927703de01843d44077a54234b415b8d4280c301840198341000a4b9c1498197211e49dc2888c4c80c300cc1a0800525ce0a4c0cb908f24ee17b42fe860f0a9201261a089748067001497383410526065c84780490c9601840198eab047e151406d403380c20a4c024864b006600141a08197211e4b9c0cb825902a2151407181a3014101860248033000a4b9c1a08293032e423c47690af04c209641c7815106c6038c0d183fd01420bcc12b40498066001497383410526065c84788ed20d601248578261026e40ec1c7815116c60d8c071820903460c0c1fe85490a96477a024c293000a00cc3218197071e05445b1923f023900ce00292e70682008414981970ca600dc0568049005216ec294854b211e0d0483588ed071e05445b18209006642bc09b836306060aa406881a3007b15241fe4033868241ac01982a500790126847834120d640ec09a8033007b12dc0f7403381062422014c4eb0b764a142a5926a8043001414981971e9a008405a908f08b2093c2d5813b0bfa06248d585b100ee08f403f4021800a065c14990ff070d003626d84350bf622b2002c293001a0d0401492270bfe099c05886f5000a00cc0c880e70042193c5e5803d17c242ec30b8372807b003414983410052489c2ff826700661bd406680e5045200141ba862b03ae06b41019183023e02444cf80d31e1500ce550800d801a25aa017c2811ce60adc795400d805e07bc006833f00520014149803d0dda460c74e803300c60ac4062403d805e0cfc08f802f03de003419f8029000a0a4c01e87a9001f003c152403d83461bc404e40399c763acc1608d64801f0a8c36a8015001e433c05b4033805e0cfc08f400d805e0cfc0148293211600e4006906b036e49dc39991ab00660182006c02f067e422c91b8039000a0024853802905260e3c024800b001a00cc01e80fd072603cc22480610bda191c30782170d7e12cc90c80c903aa05ec595857280c300240848d451c5232c462c8e031c320fdc0a2887c809300bc19f908b246e00e4002800900520a4c0df8bed0a9e192c32980491852035c004862b00c2042404a8e248213002412840959a3e2c9c6e1406180124a541c7404981e63efc1d94039805e0cfc002829300723ea42d5921d0a9e192c32991ab01c602dc0089157076500be0028293005e46ac02480610072042490181bb0722039c06f809482132fb491486f4812b00e41498651016e085c0089156805f0a4c0308391032247ac002838b005e025456c82cb0dea43842cc912520660dca04ac02f05260e2c0308391032247ac01480050092123c01c8599225640a405b809502121bd416e863f224a196c08ed06d06e5042685d85ed07460dca024c29312d600a408e8eec805f0a4c024806112d6) (ReplayFast.packedGroup 6 0x14c371810b01460d3400092e716c603e460b83048167445446e403f832e0d8c81f80bf207a134c1ea80b3007d024619e80c480df275c01d8031001e0874048806f120a29d48208a7280df44541ae814480bb3e3c132403983b22372018c1cb02b2065c02e9007096a00c401c8159039601bc02ec19702ca12c426f80b70d3e062482a914720762c7402e810b01aa44545378a7514a244dc7b38500816f065c0b288dd222a29bc53a8a3722a240747bd8a1f0fea4b4c05b40d589be240c47f88f91186126c280858508761fdc3fc8757202a1f540b686e321f6028c2ef88fb087e102a037c4b500de401c0188197026640e4258812101aa4b4c00b40d5832e0d2c06a8390824312d480380310ffe065c500813302ca12c43558287156a0484202815d24fa0604063922f1d0607220e5c159032e2a840e581db03be2414477910f03de38420efc197222a29bc51b898f06b604bc70a866d04de042c973895a83b7065c16d8230839712c4546907b0cea072a0ecd11513d505660cb8beb038207d2098c4530c0227d47798652805712c40cb843f03ae05640a88493026220bc93a840b041e00ac07e41d780fa2ada0e9c1970df209d40708259047907361df81a90695072e34f9111026e12c40cb9055208a104c12541c9879225620e0d1110b5e12c42c7859a837f05ec88a88ea819b0cf406641bd946a454448140cda02a1d5c36680cc837328cc8a88900836f26d48a888fe819b44dc370841f019a0cea050c2350675023e047809191de445451b40499ea20b7201dc9d70076028404880490d4e22340d290230fea20047bd87c5137e27944cf905711ba04fc1b481b913d206dc18041bb84e624520dbc6cd20461fdc80a84df10921d5c3fa87af036d06e686589e7064e1d9c1bf896b04e611bc48a4049911a408c3fa8801205a1f144df89e513d60d4c44480491736277c4f4874f12d50246050803b09be0244857888d13ca27a40d290230d9a267c3fa87f70f5e1d5c80a91370dc22124085866112d60cf416e81b7852a09220d5c7f50fee1ebc3ab81a3a02a014a048c88d13ca27ac81186d1222a1fd446e902d0122279c8b68e6713bd024609f827d20461fdc80a87570fea1ebc0d2899f09be024496089e9052a212412441658da21b3453a415f87ba0cf44bc40a18076137c4eb80a102be1a9c44681a520461fd43fb88011ef61ebc3ab90150f8a05944df89e7133e415c23a832702d623744f4837f014604fc1b486cd0dc609ac11d85df12d605be566830082cb26fc4cf905702ca23720afc15f02de26fc4f38185a15a27aa0b7c4df114a22dc8ae88b282bf06844eb888d016226fc4f589e9029b0d4c02440b189d602c2050c15f01421a9c85783650cba1c3c30c84c109a21b640a6888d20461fdc3ab89e92416028c84a40a189be068444690230fea1fdc3d7902d0eae40544f389eb22d22e9c368834d11ba02844f49003226e482c37186610216028c2ef816f030a25aa050c33f23ae028448a4185852606440c2825082df0a243008083867a020a0afc15f13d644541c288dc82cb0da48a240b18f7619f4058415f86ca01da01dc9d7007605944d8815f111905964d8816502de223481187f90ea61fc43fb90150fea3dec0d284df22a2267c4f389e511ba2bfc0a48991250215e402e891513d2257459e896a82df05bc0bfc095136105be45088b71ffe22ca0b2c9b102de1a6c44681a520461fd43fb8f7b202a45440b2817f13d2279446e8b3d06ce25ac0c8842682cb00740b240cd843603320bfc4eb0da60cfc86b417189d60d0430286f88077275c01d89b102e205fc0afc123137d022e23c834324f219e434086d309f617f427584750116411c243909d18a60f8c5e2815f09ad05fe45980d9114905c64d8817102fe068c0d5888c82ff05fc44d8065114906ae4df893313d106a6229860113ea02d4145902b0ca63e3c77980c104c9068e33e9278807700ec4eb41a1911a05fe0d2899e82f7287c0d288b6807713fc01d83d102e226c426f85050fea3dec4f78177a2a223720b8c9b102df223404ac94b13d5023e26f85050fea3dec816915124cd00ee1498453000a00ec04a89eb13de023a04ac9b11296223201dc0950076226c5028a1f143a1a6c00e907302cb494c4754095812a069411940959142443c44d408f9362237434d903109be45441ad8761011e4054366888d139e09dc18384312369023e45a80952522194201dc165114228dc01d869b003a494c04741658b1222d445b901f0d360074929886681af1a7c81882fd01ae44420b0c01d2321056e0c5914b09aa1c3a0aac3650962474c1ee414d8bde17e2040c4df11de240c4828af106ae1b2c808885924ca0c3c82d849b1186141c47c85af085240c4040849082970c741bf400b8962163c8d1800a828b24144819165120105064758823120104ee52d85b318ad04d6219882511f5047613682b88237241447788eb1472240a084c3571361040e8d687c281af0f8c06b40fba5923d244888a1a81e74b2450f9053143903964da92c91431038e2378a2913ea0b5c06dc7db1f1d027626f875f02de28d4536809d21ee3dec4ac87f50a0e14042198a4f104a297a06bc5fd09d6114c31d8633080d002e0e883cf00164af2069c4530962180406889f5145202d42d7807b1f1e099c93484410c9a)))) (q (q (ReplayFast.packedGroup 6 0x44442d380ff21e640c489a85a10c3a43945d0829a804f00a401581a90122009c05d409f8eaa1d5c7bd87f70e59009e30082e502860a2c05a80d1004e24040648902804f04dc26f825d004e1f6c08591f713cd009e4fa828b08a6180405a8f8f04ca027c20684c1004e028403d821101ee086445f83a50c62046422e40a193ce200c8fb83250fea042c4ac87af05be1b345664027891a009c2df405d851642a4050805c81a30b940a18a451486032636688030fea1fdc3d78757202a2b34078805281770d1c3008453051602d4068815304ce01ec06488bf01ed024601580290d4e04dc27d92790da641e401bc0370e1d00a601589b1012202ec01a80290692034c06c8901074e29c2014c5fd24f211e48bc82d509021254352815716c6114c96c87db01d600a432940bb89621a6c8b980bb21e6163c33f9062812326c40158229035200d4156809101a60364480810114e1034e47a8a452082290a048c34308f100d601a834f01f6050201bc60108a60a2c05a89f504a604c432984cb07ca05f41e28b9e806b23d450787a7148500ae01580350c3e23741a884df222a1d7c5378b9b131d00d626f861f01a600dc06d915d10060c9448287f50fee00d41a8875f1ef61d5c1bd817502d609ac05c80a3010301ec8fa4037806e00ac30f80d70062020401a8091120a23341a9811c812344541a881ff04da263a040c69f096216bc00f807b0d860a447c08218806f00ac26f89b106de00dc30f809101a60c3c01a8081221a44b2040c0910c3e26c4018808106920e9c07940358afa230a015c02b006a137c060813709be187c34f8083006243d4330904b1086212c7bd905b0eb6141489b846b0936042c80987db11f1020e34f84b1016a04dc302874f010611341738253099613141f183ad078a4622041c69f096204dc26f922f0a0e1fdc3ab8169021640ec0ab80ed163a102a01ac61f136200d426f80d3061e01940488229010603740188101122a04d447f40dd816a10a427586050e9e094c49d84d10cfa4b6a041c61f006a0194114922f0e9e00c40808083087623fa01ac4df0a0e27443fa87d9120900ae01a802a81b729cc88a890081a7097400c8904818327ac4f3915d137d00d609b860108a60a2c05a89f5006a04c4060826704ca0d1c16880da806b02d422981370c0213ac12984d1006a0d0c07186fa806b114c05a860104a60f8c26284cb0e9e00d4145813701a612bc03e839b075a03dc06e8629019103761f184c5099627d405a828b08a618047cf82650a6222fc3518fdb0c99034e4fa80b5051618047c7809f04c9028607e80f91de6034a01ac0b50516114c09b8601006a028403e87db0b5a03dc95880d3917e1932050c69f096227d405a828b08a604dc7c78b1d1452451c8c380f7058e0dc4180403786ba0d3c523402b936208a426f8091096200ac0188035055a00dc3aa87f5108605a4282910b0216126c33080830fb616b455d40839476040447c4037812226c47bd902d22a2445c04088f6806b00ac145834701a500c62a98a74805702d414584530c021d3c31d864f006e0f8c31440018076275c018802b006a020c099818d06ce061c940922109be2b9c4f389e910061b344b587f7000241a2041c133031a0d9c0c392812442137c06390ff050e02d491789e70a0e12743fa87f70f5e1d5c80a89e913a6442c3668509226e471c33085df0216020a046d0af13d100ae4eb803b006200d401583651fe642bc0aa829509be065c0c480dd011a038440187f50fee1ebc3ab901502d605a408592e70b7a03d436680a10dc503d65368d551c4903865358a71149a1b342f1849b08761422046c98d12e2200c366808c81bb00ec4eb8031005606240cb803506ca3fcc8578155052a04dc353820b09be08a41438389067a0074318857101ba200c3fb875702d2042c97383cf02a1037626f8a6b14e229343668501011b1fd43fb87af0eae4054124402b8056279c40187f51ef605dc4d8407f807e212c26f807f10061fd47bd81b7109206f203fca6b109229c201fd05b1ff6200c0dc402b806a137c303866100fe00fc282849b0056181c33b8ab3032e2ad496982ab011a1c4c88d8f40811b065c708838105aa0bac973920f126900ae3038ab30a9600743449191200a14bc015862280ff13ac0b8919322362acc3699005027a2544303869b0962065c0468b2b04ea1bb402b80e103a601fa01ac7e314fa00d2037c2c7036900d601a8143001e07f41a689e710061fd43fb8f7b0f5e1d5c80a81bd02ee014a01ac5a7006900fe3fa87f71ef6405488581bc807341bc899801d122a464432282ea806b21040e6403193ae00ec018806f0072063409984df207200fc0908a6f146e29cc24e9215006a140c3fb87f90eae1fc4250895b00f64b9c96a810b14a22c6c1868a1f01ea045c00b80c3248a310a01aca6f085210cc01a8a60807f06341b1803f1d8203741c74121831a04cc26f80c5093a035442c905b0a0610a401a8a07245d00d681c83e1018e0ec40c0815d006a005a06ad11713610316368818d09be28cc535835d0d2e32dc5008a4c812302444828a3714e602de48891508123137c88a88ef102e2402037c9d7007600c40a184df09fe065c229800f0526059403782e5026e00fc0598a7514e649048e882370fea1fdc04887af0eae40544c791372416) (q (ReplayFast.packedGroup 6 0xf7c0419177165241fa041c8ff12020ffc47c402989d201b40ce924f25c600a452e8a6114b62924020c3c1249500a60ce84e9249e4b8c4f58423215e04f4309834d139e46943ef87e50fe21da489789b111fe44144804009801200a40038195210e116c2618515090609f40c140298052223201bc3cb136100264468007001227b4014c9e9000e00ac0ce8091156a047c0418d44801300ac4eb84e3000e023437f808500521b2c85980410142002401b40418056275c046808509c600a4003808f00810236003809d011a00ac4eb819d08b6493c0498e1f13d610840508a5f0856293a050c6cd1c2242cc19e897d0a72263204ec08d000e00ac0ce924f012602745368a71146a293c0de8691107a477204ecab50121024e34280931c5a380c18b89308123275c30692bf1c51023e0ce8293156a0e3c1a688dd0d96049c8598f570d1e2632046c041000e45242608c2513d50106020808511ba21144f340298dfe00a442283d91435021648191ef14e1010600389eb033a0f9c0ce802b13d619741fd8c2506ca0e3c927833d09821b6c14681cf0c1a446c03685130c460b1407780e90ae20772011c7571f65001e44689e300820694003802305b6267a011c02b010a27a2003c02b010a275c81187f70eae3ecc3fa8f7b034a001c01181bf11d642bc12090ee8047408c3fd88210fea3dec24f867d15ee0cfc35f85df0af2008c04791930c26439c0db84390c71008e8578022810b069424f89d7038602440428a18800f06f44b88007006101064f180410341022e45a81a514390106020808b000a27a2020c88d13c6022c046817f011a27a419f802b13ae408c3fb87571f6625ac0118191050e0102011c02321de2372046c02b13ae408c3fb87571f661fe43a987f10fea3dec1e8808d013a0cfc940813d03720d34877814711dd02765388a6d12e228d457f84a1029215e435789588117278c1e8802b01160274042814f1135021614986cd09de275c27091e320461fdc3ab901524161b8c1fa83f707de1f9c6018b2917fa116407683a11e2e0214490409d8056275c44680918d9a13bc270902321661fd43fb8757202a482c37183ef0fd22f9c19e896a811700ac4eb808b038622c48f18a188117138436681c31162408c85987f50fee262c3d782870199021e5288a4f20a62892041c111133d01fe82988b680bb0b74133810b2489013e3aa88430f62014a020c36307110026004838312d6065419e811f0052013c02088b708da226a020c0410159013e539846d143500a601488ea808321140208a1e807f28bc50b910f14d20a5c53384e50d22456484f830d1eee23f417f834d0266063451881870932013a015c02b006900ee6aa89e6806f00dc0d3812722a628ca01bc8ef004e24041ae8402806b0fac016c00113c500ae0ce92468053219c482890322622402013d26711dd008e67b88dc800f0d940af40038d4e13ec369927920f200dc045400193ae00ec0008003004e001c009802309be062c7088347212e0302011c02306d204cc26f818b20722b840c38139018e02fc852839d245e16d4283402389be008c060818b0962425c3ff903b158e0d144cf81050811008e26f80830181002e57084d51fbd001e013803b000600044eb80070015004e1b486a702b5002e011913f026613f426f80c1016213ac258869f05fa163c8d190f50dae0f8c81484850606002c00981d0804f00044d889bf01b20194001803b133e425c4f340238692041a003c9d70076000c300813308a627d405a818b00b9000e000803b09be275c01380290046000c01a813709be291452089690d9a1d8c425905b0eb614142809137093228ec085807d02ad000e46e800300760004014802301a226fa001c8dd007600a44eb8001005613ec2588023137e08a401386a7026e137c12e8351013e1d7c1bd816902d609ac05a810b20761f6c0ab8b1d00f603b420585f5007e001c0018a810d86413c2b983af060648bc16482cd1e621634016403f86f606ec50c831912a9008e4eb803b0002009c26f8023137e00d646e83510ebe0dec4f2827112d5008e4eb803b000200ac0138029137e00d446e8229026e050c26f89d704ba0d4404f816902d6042c011874f0fb648bc28389470fea021c7bd80ab20261ce40958747022a0c744f340358c0a13ac09b84b1232643cc8cc85670cf63ff405a81d707c6094c2078157089a3b5a014c9d700760004013814309be26c40148035045201fc1a4803f069e0194048809d11fe240c5cd86cd21821d8a04ec9b1069e0e9c04e409191d628643af8b9a807f23d45228a4122a21b348f88762806b26c401a82ad007e237406c810114e226c41a78101013900fe4d88035055a137c47a8a4508ce454409786cd0ec219b42a187570f6205ac95d802301121c6c94c4035806a01944758101143900d647a8a0f203e2912014c9b1004e00ac01a8f53007e00a43e1834f01b20dec5358271131900d64d88f53007e00d43e1802901b24214187846f12ad00a647a80b71485009e0158029026e009c048808b0692028405d88dd01a30b940a184df06a2027c4f388030fea1fdc064c7af202a014c4f440bb89be291452186cd2006200c33087f70eae40540b581690dc6028c08585df0fb60b8c7c7841c8143267c4f3924113d1022e04584f481231a9c09b84fb0962) (ReplayFast.packedGroup 6 0x16a041c26d06f901e6240806f892a4b62036c6a706d225b202ec69b0b5e1b1423f90470aee0172035c6bf0b2a16848009063053d01a61b4807680bf0dd434d84b10d8a058c0cc90db2162130480281d7228e0daa02ed0632321016e80a802880571d5c3d890150055015e87488c880ab0d44366837b0f7a1efc3d78757202a0ce44248214808f0da44a74045973a015c1418ca1042101060d88a26807f432c1ba836a80771d543ab875d0f5e1efc42692bb06f20dec01d904a807b0d440b489ff01321d543ab8f7b0f7e404c1bc837b025600ee139832c806f19f4571402b835a00a695d92b3226d006e4f3802b13ce223401b8327000e006c01489e30002137c401903701b206943fa87f710020d344d8899f0f5e1d5c80a87c5027e1a9c89f816b1f660dfc4f480a312d609ac36686e30bbe05ba014c725007a26c47ef84c1210d006e0c2888c80170d0c805400793ca279c0058005006e006c00392f70956066401d803f097e111c01484e90a1d00fe97b803b1e06275c4f589df11ba04247268418807700fc25581991ff23c0c4eb89df13d210bc05e891504e6160c02240078016006c01b800525ee12ac0cc8e3f007644740cc8029249e12fc6aa85bd0c4a001c79f403b807600fe25f88dc807738fc78189d7033225344f4891513be09cc2c1842f008900a64828f0313ae138c48180690e46111c47d401b805200dc00589e310061fdc3ab84df0076006c48a403b91ba062c9218168802f062c5a6847f232a01ec09b903900f2045c05f8bcf002e0bcc061805a805300dc005814313c6000426f88030fea1fdc4008f7b0eae1f14809816b02d2469c095812d014a029c846401b84e61ff2005c9e5111a279c014803700161b7400d4029911a279c01b8029001600ac2748f6f032600fc01d8041144900fe89f81848057001401588dc8053279444689e7005200dc01683d10016048c34883110252138c975834f103242f43de87bf0f82042c50b87a10eae1fc41778fb31e96128414a89890cc2254c1a182e0805322344f3803700160c9c014803f204620043e28767064e42b40bd898f06863c7201fd0ad14d100a64d88029227e002a014c005033e00dc01490230fea3dec01f9057120100fe002805511b9002e4f3888d0016279201ec6910252139419386cd210a0d3c40c90a10f7a1efc3e0810f021a0a643d087af0eae40543f8875305e20ce4905910b0dc62bfc0a480470112199c2e383a88017002c4f4401b8d2204a419384a5069e4bac55c87bd0f821e843f8875305e20bbc25086b515fe052402382990af615fc33881c5104d002e01b800b003500ee8568a36803726c43488129064e1294842834f0f7a1efc3e087a10eae1fc43a982f1241642042508aff00363f82005c9e9001627941da80008017279c4f48005001626fc17290ad06a62b3c429875700731ec40d1400b93ce00144df89eb000a00e44f18193001500e601c802b10cd00e67ce88dc806f00144df402ba44a26fa014c005147e29940cf8278804f10e421a8a4a800b00a4007802700560804002402b806e00ac00280270fc600ec01c89b1221e267a01dc18d007609f405f403b82320f5201cca75146e29cc61d8a1e806f00144388026805700a45428027804e003c0144027805200140cd80370dfe00ec01480050056275c0cb8039038200f488a88ef004e443c42988eb202a2ad45d488cc807b23f4517806b204a285c4298ab5202a2ea44c4403b8062299a01cc2930056275c05986d109c623f4532835f0d1e2e9c90088530cc245643ab87b1202a4aec19c8ba90dc60a5410d89890bbe0cf402e4037805200140cb863d00520a4c00281970056275c2718037120a059453a8a692166263c01c8ab50382287c80f8a36807329cc40190030fea1fdc84c87af019900de0028197005229f401b84b121e600e45594037800a29f44f188dd13d226c482089e6805327940028037005200ec01589d7007a10e40ed803f01aa031442c849d155100fe36886ff13ae399c003841513bd00f647689e2806f00a4002803b0056275c01e803713d100a6014803b250227aa014c03b000a04cc0c6802b13ae00a4255924f15b612fc1dc8a5114ea001c530895b086e017a014c0050076063401589d709c600fc9108a01005229d201fc005007600f401589d7007e279c03689e8807f00140c68a6914ca207c01f807322a900f60c68363017e0f5408c818e80772374002803d11da01bc01d403d93ca00ec46e8005032e00ac4eb806f249e00f44f486d109c617843718843205a2e9c4f3406fa22a278a01ed161054e111c01e83cb149e0d8452f403d946a289491a8a2c807723744f58005007600ac4eb90af032e26c48a887610eae3ecc22f403b93d627940028197005600f49278673072e3eac22389e90b7a275c271803b18221c444ef406d893a070a01ec005032e001401e802b13ae138c4f184390a0e1fd43fb8f7b202a2c940de403d826e1a9c1b2820b1fe62fdc0e3838f00de0e32014ca6914a247045924009885a10bc531400793d600a44ef4005801200140039127000e00ac4eb84e3032a2b6c25f862513be00f421484f107be27ac368802918421f9c3ee885308e500a630a89e4800b0024002888d000e00ac4eb84e9033a4b8c927806d0052020c52e91ef11f5020e36884f309c6))) (q (q (ReplayFast.packedGroup 6 0x278c013800109be015407240278002137c47788ff11d610e408192b68013002454680268093000426f8a6f12b610e41398507007320043e2921e804f009c4f18009009200e4027805ba5ca223201cc04911fe2414461886706a600e2013c9e300122a3402484df000219f47e480270a0e20043e287f70eae1fd43d78f7b00b6444c82b88b680b719f447f890506a62e6c03a88cc80931eec26f867d0da643cc35f8499095a000480280270a061fdc3ab8fb30c0625aa01cd02304e60c8c84d40098072278c26f80010012012402d89e4809323bc47f8905118610e41ab810321ed00264f180390002137c46e894921de012402d89b514de28ac21480090276009a02dc4df0002015621c85070fea012e7bd8f491361012645b88b1114210e4515403986ea25440cf90cb069a278c26f80010072012426f90ef0ebe22c445090f710e5012647788ff1186219c21c90f7206a453a01cc00121960d344a884df0cfa3f1c87980270932140c3fa8f7b007223bc3e98866807309dc7a488a08067049c18d90c4805b137c04f920880330afc0448168802b004400c802d0066137c1ba80150072012c02a8049222629d202ac13709621a7c1a384fb003a0152025c375033e2e4201cc03d13624b247fb830f143a2454025906f143d00561ba8347120623ac00a8065034a1a7c01c886709f600741ee84b11e3601565d0903117d220fc14d4045a41219b43ab846b015d005600084df11de23ac08d816107ba18741a6801511f500c645b8031143d010e08f88eb24a2219a01ec03d008a2284964889a807b23bc475809110cd00ce50b8a6711fa18ac1ba80230d3e00f453484fb00ee00741a38b91107e2fa40cf84b1026e2e840498033060500f62728e77201a010c15f8fe6805b0064008802d007a278a023c10b17dd00c609392f4805b00c401680e4808b20dc09392f5140900c601688fe804723f451792c9142d00660088019004601140238841006201260a182e50072012c1a880930356294424d8ff0807300e44824047808a00641ba819f008e240c01488b4808f011c0258049009f00a445b404986ea01ac7088e030cee19fc1a482d300ba0a2c6d78de903da0ddc8778872808f219c811814d0fee241480a88cf00d5011600c82e511fa299c1a88045115e21045348aa5009e4bca022c35109ca18ac89787610ed2405442d804314d206bc035402380220064011803d800200f4014809d13d204dc172800109be027c89b83510356042c28387db004d00f60248902805320b481140238022006417288fd14ce298c2728023115e00f409b810b17de254c139805480470d44897812721920c8c3b0844512a6016c13881ad131100664d880450052000426f80470046025400c88b6808f000426f84ef06ea1a6c8b986c9008e3d243b08f7b0ed21d5c3fa816b1fe2141c23283ed0971011e48188411266219a014c045136223f40148355008e29a2024c3b511fd011e47e8a2f025e21048628311115d008e258800109be008c7f68f4902163dec3fa8ff10a0e126c214808700fa16b48c683da8047240c4828af10092214c4618023011a2332022c9e5005b00b44f489e31362237421c8b8d1e8d01061888ff6806b22840888a048053299c2729117009228e442989530052285a008c011006a139c1988455097e275c4f484e313ca1c8c4ef4035806a004201cc6cb09be0d4c0d592df094e00e44294035806a1bfc1ba8073111900d64f19023006a20043e2835306f20c6c4cf403593c6408c40087c50fee40543ab8001028600d44d8835306f20c8c2ed8fb3164a25ac4f489150686010201ad2af008a0b941ba86ff06da000426f80190962062c09c8ac68033274400c8435085a0c3c01a4045a55e22bc84b86d10131005600a92b6806b22b44398825114d0046008803513d6064c25f833108aa011c943869b079a130438684bd0952145485883751722384457183490cfe0b4c36285a90ace01140364015885a040a008c9eb002a0042006cef52326184c0068315114d014677a91930c26285418a84db142100568658369136200544f18065133d00564d889510115004601a84fd06ea014403480a1003a0f745c891912206062c0bc8619068e2fa427689b109ae4b5c008801503aa0a8c74d8f0b05da0ba44f1888d1072267a050c06913622104045c88d0246278a028c03514b2275c0528051014e004c04e90230fee4054050808a814f26c40328a19076a2872028ca63142e299c59286cd109601443ad89b120ee004c45740a593ae278c84b809d20461fdc80a89e901432c944f2409d91620ed445a403589ce00d204cc051142d01be258806f2345024e09b869f22822a243ed408d851616bc03d918481073d247fa808280e7062c046807280531d5c1a98375222e406c42986610f624054014408f86ae43f2024c6cb011d00a60248029035a0d22048c31b24b5023609984fd0962062c563808d02ba486a03ac34300931b441a9804902d1010633e87bb012237fc14181ad07f20a7449c8b7300ea01042f982688093042c024409186861742044c6cb0eaa1d74044407389624604039836d017d023e1879010811b04cc258869f212e40ec9378a0708c6041414d4089a05a2134012870480db1b047b586c4802f04dc1b4806d0316005c2084085861e3fda02dc7570f62) (ReplayFast.packedGroup 6 0x202001c001000e006c0108011026e005c014801d0fee1d5c0068375002a25ac5658fb312264454001891c802b004400780210f760d0c00a86a70da600643864015802e00a426f800d002a0c948ae891c804300a400e87f51ef6005c7a487f7202a1d5c3d7800d00420c94013891a804300a400b8015801a12746fc4011805200743fa8f7b002e3d24006849d0046243a005c00f003600a400e87f90fe21fdc3ab800d093a06b4142800b0146059c08583f90cc21ac42bc807b0431003e0008007002e00840128015002200a400e87f70eae1fd47bd84df003600ac88a816b02d23db44d380a3021602e403d86a7001e47d48b7906d133a266c03889988057005c010801105ca00a400e87f7202a1d5c3fa87af134a009e1a88052804b00a400b8021121a003424e8023864a37e2010c0170052007440087c5234e003200bc00911b900561358015005200e400e4015801a00a400e88010f8a052c0124011805200743fb87570fea3dec26f800900360dd40088f49004200547e0911502d2404c01180170216049403d8157090245e2010c029003a1fd47bd80111e921fdc80a87570f5e002400a8fc100a6282a00ac02900124b3c01040118052007440087c5001a002400a8010804b00244684023803a20043e2800d00420de4192891e80271b4c84986170c321eec85d9047224a004a00cd203208d004e0d985a50ab900260048029005e0032004c01b001227ac009801d0fee1d5c26f801b02d2042c00680230ff21fc424e818b224626ac8ca890f064a161c6d486b9069a1a340ad401780462832004c02b005a006c0158009002e009a004c02b001200940068019144229dc27290c2805b009489f89f2805700944d9801b001a0c4c0c58e02805300944f1402793e60096000801b15da001a00dc0010035003e00783b68047036400640219046003200ec80300190006355800080330d4c4f9401586260c744744011a59e0de2006c00113cd002600e8fde800300440008009019e113c254888b002a003434f874907a61b0433088dd06b2008a006c0151116003400c8661201a27a200cc6ff003227a200ac9eb004a237425491010982008422789d708420d448c886130c2e186482783d3002a2232012cae313d5008e80688b512b2293c093912f06463d8200cce77005222848cf8323125100364778867255a240a004c0010022002400684a90f962b0c01088dd111a0d44883899e801b00040048ac30019005689791070eca28443e78a14801b00440008009003212a41ba9009135e275c56980e7004200544a4836f1a1202a44b5800d06863cba00ac03706a2003600a80350019006625489af13ae2b4c22384e908ae23bc47f886711f223ec09484a30032241434b8112803323e42519193006e184c04d90d9234900264f480010012004400c88dd004627940a182e5000200941398e3f12290096272844506f604ac3de87bf00761ebc0d14023869a0d644a789ea803323740118b4113d2009c016801904e609c40128873116e21fc01592f2804b09c4139912f0ec2405401880251e4500c64ad802b131d00b64588a6f00c244ba013c84f088a049c45b401989ca006462a884f220e22da00cc4e5004e226c45b8e7700324032013c033225e287c3b086cb009a3c8a011c8dd10ae27a41a880271119002600080110012237402f8949004628d44da8a3709ca213c044816904e6042c4e58928804727a404284e520a63fb44e6895a8013008c0044029808201fc45a4027a3e644ba011c0151361008626c84e30a1a11444eb401580822232006cfed10622282004c01111b9000600a8009002200c434f89e300020fac010800d096204dc16c858f206219d48de802900460d64022810b2076055c07680df224a0fc2011c031001a009c34f90312346278c00084df00460dd44ad8a5105fa0c6424d84350a06081401e4029802a00240088031001a009c01089e309be008c8898a1e804f412416c400d8042278c26f8023001a009c88988b7041a025c014402791364b9450f400d8002137c865834d00a2441c006402193c6000426f80310d3e008c475802d120a009c8d18021118500f62f6869f2062444409b84b12076055c07580ed01be2c7426380d70c9e275c2ec8ac504ca0d12018c02313c6137c01e8031007e2524021804718964b24022837902160c640378928808f008c4f1803d006200fc02192c9146d010e00083eb09be281450f883b1456126c0658063142100c600084df11de23ac184802d120a1a5c1ab83790f7a1efc3e1902d0eae416c3838fb30a0e184c4668429051617fc327402da3263bd418a806680474ad44b580230162446454689d70932138c7d987550eae3dec3fb850511fa415c457402386ea4ad4886896b004600047a9802d1f66012c3aa402d800202a426f88ef118609b40478904804723f4517895306aa020a004c01500220024011402986360162004c9e50012278c46e8029005a04dc00084df0872141c3fb87572412042c5f79113009100b602d803080531b4c014888d096204dc16c91110cf640140eb8157021600b2013c375033e010a011c011002a0024027802309be00040138949007a03943af84390a0e1fd43fb8f7b205a1d5c7a48173140a28dc09284710cca43540238928804f23bc4828357004d013e00490cb069a)) (q (ReplayFast.packedGroup 3 0x1d5c00484df02d2042c00b87f51ef605cc092915f02ea02e403c816b014600441ba91f50742002c0099178801700a400b801d0fee1d5c00687f509be05ac00d800310021f141bd9115001205a408580790f5e0dd4005801f052a0cd41168972801b00a400e87f51ef6005c20b800f0036000c03d81ad050608642bc8011005200743fc87f10fee1d5c00684df093a1ac433090e307f1002e0088029003a1fd47bd80171e92002c4dd4011802e0d44014801d0fee1d5c3fa8f7b002e3d24064400b8052003400e87f5002e0d645c280b90d1e000c7bd8f490fee1d5c26f80090036002c02b8fb302d6142c4d680a304d6) (ReplayFast.packedGroup 1 0xa26fc00081430035000600b83510002001c007801b000601ec014801d10021f141bd826b0fee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25350 : (runProg 6 (evenMask 217) (s25350,get4 s25350 0) p25350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h42 h64 h72 h78 h87 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4397 u23 23) u42 42) u87 87) u106 106)
  have u81 := (R (R (R (R Z4398 u23 23) u42 42) u87 87) u106 106)
  have u33 := (R (R (R (R Z4399 u23 23) u42 42) u87 87) u106 106)
  have u97 := (R (R (R (R Z4400 u23 23) u42 42) u87 87) u106 106)
  have u14 := (R (R (R (R (R Z5109 u23 23) u42 42) u78 78) u87 87) u106 106)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,Z5590,Z1018,Z1018⟩,⟨Z1985,Z6660,Z1985,Z1985⟩,⟨Z2776,(R (R Z7360 u16 16) u92 92),Z2776,Z2776⟩⟩,⟨⟨Z187,Z4961,Z187,Z187⟩,⟨Z1238,Z5964,Z1238,Z1238⟩,⟨(R u107 Z2229 107),(R (R Z6868 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2990,(R (R Z7473 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5300 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1409 u92 92),Z6186,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2456 u64 64),(R Z7005 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3232 u64 64),(R Z7689 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z772,(R (R Z5475 u42 42) u106 106),Z772,Z772⟩,⟨Z1653,Z6424,Z1653,Z1653⟩,⟨Z2645,Z7240,Z2645,Z2645⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),Z5646,(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z2043,(R (R Z6705 u64 64) u128 128),Z2043,Z2043⟩,⟨(R Z2835 u87 87),(R Z7388 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z244,(R (R Z4996 u42 42) u106 106),Z244,Z244⟩,⟨Z1296,Z6016,Z1296,Z1296⟩,⟨(R u43 Z2250 43),(R Z6921 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3037 107),(R Z7569 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5346 u42 42) u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1429,(R (R Z6258 u16 16) u30 30),Z1429,Z1429⟩,⟨(R u49 Z2499 49),Z7070,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3325,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z883,(R (R Z5516 u23 23) u87 87),Z883,Z883⟩,⟨(R (R Z1779 u97 97) u106 106),Z6472,(R (R Z1779 u97 97) u106 106),(R (R Z1779 u97 97) u106 106)⟩,⟨Z2665,(R Z7296 u16 16),Z2665,Z2665⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,(R (R Z5775 u42 42) u106 106),Z1126,Z1126⟩,⟨Z2081,Z6761,Z2081,Z2081⟩,⟨Z2869,Z7415,Z2869,Z2869⟩⟩,⟨⟨(R u72 Z330 72),Z5201,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1327,(R Z6068 u30 30),Z1327,Z1327⟩,⟨(R u109 Z2316 109),Z6944,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7597 u30 30),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z5392,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1560,(R Z6316 u30 30),Z1560,Z1560⟩,⟨(R u49 Z2529 49),(R Z7185 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3388⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z5546 u23 23) u87 87),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1858,(R (R Z6534 u30 30) u92 92),Z1858,Z1858⟩,⟨Z2681,(R Z7318 u16 16),Z2681,Z2681⟩,Z3616⟩⟩,⟨⟨⟨Z161,Z4924,Z161,Z161⟩,⟨Z1142,(R (R Z5842 u42 42) u106 106),Z1142,Z1142⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6794,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,Z7440,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z5231 u23 23) u87 87),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1358,(R Z6136 u30 30),Z1358,Z1358⟩,⟨(R u45 Z2337 45),Z6976,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7648 u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5411,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1591,(R Z6362 u92 92),Z1591,Z1591⟩,⟨(R u49 Z2576 49),Z7212,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3462⟩,⟨⟨Z994,(R (R Z5569 u23 23) u87 87),Z994,Z994⟩,⟨(R u109 Z1918 109),(R Z6588 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2748,(R Z7337 u16 16),Z2748,Z2748⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3773,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1025,Z5594,Z1025,Z1025⟩,⟨Z1991,Z6676,Z1991,Z1991⟩,⟨Z2782,(R (R Z7364 u16 16) u30 30),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4970 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1242,Z5980,Z1242,Z1242⟩,⟨(R u107 Z2234 107),Z6902,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2997 u106 106),(R (R Z7485 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5313 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,Z6206,Z1414,Z1414⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7015 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3250,(R Z7697 u30 30),Z3250,Z3250⟩⟩,⟨⟨Z776,(R (R Z5494 u42 42) u106 106),Z776,Z776⟩,⟨(R Z1672 u92 92),Z6444,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2649,(R Z7254 u92 92),Z2649,Z2649⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3843,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R (R Z5681 u42 42) u106 106),Z1095,Z1095⟩,⟨Z2049,(R Z6715 u16 16),Z2049,Z2049⟩,⟨(R Z2839 u87 87),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z5030 u42 42) u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R (R Z1305 u81 81) u93 93),Z6024,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u107 Z2274 107),(R Z6926 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3045 107),(R (R Z7577 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z5357 u42 42) u106 106),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1433,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1433,Z1433⟩,⟨(R u113 Z2508 113),(R Z7134 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,(R (R (R Z7767 u64 64) u92 92) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z5522 u23 23) u87 87),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u43 Z1789 43),Z6484,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2669,(R Z7302 u16 16),Z2669,Z2669⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1130,(R (R Z5796 u42 42) u106 106),Z1130,Z1130⟩,⟨(R u72 Z2085 72),(R Z6767 u16 16),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2879,Z7423,Z2879,Z2879⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z5208 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1340,Z6084,Z1340,Z1340⟩,⟨(R u109 Z2321 109),Z6959,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,Z7610,Z3105,Z3105⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5397 u42 42) u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1569 u78 78) u93 93),Z6326,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u113 Z2549 113),Z7190,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3417⟩,⟨⟨Z970,(R (R Z5550 u23 23) u87 87),Z970,Z970⟩,⟨Z1875,(R Z6550 u92 92),Z1875,Z1875⟩,⟨(R u49 Z2694 49),(R (R Z7322 u16 16) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3632⟩⟩,⟨⟨⟨Z165,Z4934,Z165,Z165⟩,⟨Z1147,(R (R Z5856 u42 42) u106 106),Z1147,Z1147⟩,⟨(R u43 Z2213 43),(R Z6808 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2959,(R Z7445 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u72 Z395 72),Z5235,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1362,Z6148,Z1362,Z1362⟩,⟨(R u109 Z2358 109),(R Z6982 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3193,(R Z7654 u30 30),Z3193,Z3193⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R Z5421 u23 23) u87 87),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1617,Z6374,Z1617,Z1617⟩,⟨(R u113 Z2603 113),(R Z7218 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3467⟩,⟨⟨Z998,(R (R (R (R Z5575 u23 23) u42 42) u87 87) u106 106),Z998,Z998⟩,⟨(R Z1939 u97 97),(R (R (R Z6598 u30 30) u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2756,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2756,Z2756⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1036 u92 92),(R (R Z5619 u42 42) u106 106),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1995,(R (R Z6685 u64 64) u128 128),Z1995,Z1995⟩,⟨Z2786,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4975 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u72 Z1246 72),(R Z5990 u92 92),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2238 107),Z6909,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3009 43),Z7507,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u14 Z471 14),(R (R Z5331 u23 23) u87 87),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1419,Z6222,Z1419,Z1419⟩,⟨(R Z2484 u128 128),(R Z7037 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3261 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u72 Z811 72),Z5500,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R Z1677 u92 92) u128 128),Z6452,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2653,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2653,Z2653⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R (R Z5694 u42 42) u106 106),Z1101,Z1101⟩,⟨Z2054,(R Z6722 u30 30),Z2054,Z2054⟩,⟨Z2850,(R Z7401 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z5043 u42 42) u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1310,Z6036,Z1310,Z1310⟩,⟨(R u107 Z2278 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3073 u64 64),Z7584,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z5382,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1477 29),Z6296,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7175 u16 16),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3357,(R Z7776 u30 30),Z3357,Z3357⟩⟩,⟨⟨Z923,(R (R (R (R Z5526 u23 23) u42 42) u87 87) u106 106),Z923,Z923⟩,⟨(R u107 Z1828 107),(R Z6494 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2673,(R Z7307 u16 16),Z2673,Z2673⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,(R (R Z5806 u42 42) u106 106),Z1134,Z1134⟩,⟨(R u72 Z2090 72),(R Z6773 u16 16),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R Z2891 u128 128),Z7427,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z5222 u23 23) u87 87),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1350,Z6102,Z1350,Z1350⟩,⟨(R u109 Z2325 109),Z6963,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7635,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z612 u92 92),Z5402,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u29 Z1575 29),Z6336,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u113 Z2553 113),Z7194,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5554 u23 23) u87 87),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1880,(R Z6558 u92 92),Z1880,Z1880⟩,⟨(R u113 Z2712 113),(R Z7327 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4943,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1216,(R (R Z5860 u42 42) u106 106),Z1216,Z1216⟩,⟨(R u43 Z2221 43),Z6821,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2971 u42 42),(R Z7451 u92 92),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u72 Z399 72),Z5253,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1385,Z6156,Z1385,Z1385⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6991 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3204,Z7665,Z3204,Z3204⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5429 u23 23) u87 87),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1622 u87 87) u93 93),Z6386,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2614 113),Z7227,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3495⟩,⟨⟨Z1002,(R (R Z5579 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1955,(R (R Z6628 u64 64) u128 128),Z1955,Z1955⟩,⟨Z2764,(R Z7348 u16 16),Z2764,Z2764⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨(R Z1041 u92 92),(R (R Z5639 u42 42) u106 106),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2020,Z6694,Z2020,Z2020⟩,⟨Z2818,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z232 65),Z4983,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1267 29),Z6002,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2242,(R Z6917 u16 16),Z2242,Z2242⟩,⟨(R u107 Z3028 107),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z499,(R (R Z5337 u23 23) u87 87),Z499,Z499⟩,⟨Z1424,(R Z6244 u16 16),Z1424,Z1424⟩,⟨(R u49 Z2491 49),(R Z7056 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3318,(R (R Z7737 u30 30) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u72 Z821 72),(R (R Z5512 u23 23) u87 87),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R (R Z1756 u33 33) u42 42),(R Z6460 u30 30),(R (R Z1756 u33 33) u42 42),(R (R Z1756 u33 33) u42 42)⟩,⟨Z2661,(R (R Z7292 u64 64) u128 128),Z2661,Z2661⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,Z5704,Z1108,Z1108⟩,⟨Z2063,(R Z6738 u92 92),Z2063,Z2063⟩,⟨(R Z2861 u64 64),Z7411,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z300,Z5048,Z300,Z300⟩,⟨Z1317,Z6056,Z1317,Z1317⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6936 u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3077 u64 64),(R Z7589 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z5386,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z6306,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u49 Z2525 49),(R (R Z7179 u16 16) u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3375,(R (R Z7822 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z5530 u23 23) u87 87),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1849,Z6514,Z1849,Z1849⟩,⟨Z2677,(R (R Z7311 u16 16) u30 30),Z2677,Z2677⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z5830,Z1138,Z1138⟩,⟨(R u72 Z2094 72),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨(R u113 Z2928 113),Z7432,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z387 72),(R (R Z5227 u23 23) u87 87),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R Z1354 u92 92),Z6120,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2329,(R Z6972 u92 92),Z2329,Z2329⟩,⟨(R u109 Z3143 109),(R (R Z7643 u30 30) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z5406 u42 42) u106 106),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1582,(R (R Z6348 u64 64) u128 128),Z1582,Z1582⟩,⟨(R u113 Z2557 113),(R Z7205 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3454⟩,⟨⟨Z990,(R (R Z5562 u23 23) u87 87),Z990,Z990⟩,⟨Z1887,(R Z6578 u30 30),Z1887,Z1887⟩,⟨(R u113 Z2720 113),(R Z7332 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3677⟩⟩,⟨⟨⟨Z181,(R (R Z4952 u23 23) u87 87),Z181,Z181⟩,⟨(R (R Z1224 u8 8) u23 23),Z5899,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u43 Z2225 43),Z6831,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2979,(R Z7459 u30 30),Z2979,Z2979⟩⟩,⟨⟨(R u72 Z403 72),(R (R Z5279 u42 42) u106 106),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨Z1403,Z6174,Z1403,Z1403⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6998 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3208 u128 128),(R (R Z7684 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z753,Z5440,Z753,Z753⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6404,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2628,Z7234,Z2628,Z2628⟩,Z3501⟩,⟨⟨Z1007,(R (R Z5584 u23 23) u87 87),Z1007,Z1007⟩,⟨Z1967,Z6642,Z1967,Z1967⟩,⟨Z2772,(R (R Z7354 u16 16) u92 92),Z2772,Z2772⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,Z5591,Z1019,Z1019⟩,⟨Z1988,(R (R Z6669 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2778,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z191,Z4963,Z191,Z191⟩,⟨(R u72 Z1239 72),Z5970,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u107 Z2230 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2993 u106 106),(R (R Z7478 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5301 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1410 u92 92),Z6190,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2457 u16 16),(R (R (R Z7008 u30 30) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3234 u64 64),(R Z7693 u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z773,Z5477,Z773,Z773⟩,⟨Z1654,Z6428,Z1654,Z1654⟩,⟨Z2646,Z7246,Z2646,Z2646⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5666 u42 42) u106 106),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2044,(R (R Z6706 u64 64) u128 128),Z2044,Z2044⟩,⟨(R Z2836 u87 87),(R Z7390 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z247,Z4997,Z247,Z247⟩,⟨(R (R Z1301 u81 81) u93 93),Z6018,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u43 Z2251 43),(R (R Z6922 u16 16) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3041 107),Z7570,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z5349,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1430,(R (R Z6260 u16 16) u30 30),Z1430,Z1430⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7083,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3326,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3326,Z3326⟩⟩,⟨⟨Z894,(R (R Z5518 u23 23) u87 87),Z894,Z894⟩,⟨(R Z1780 u97 97),Z6476,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨Z2666,(R (R Z7297 u16 16) u92 92),Z2666,Z2666⟩,Z3574⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1127,(R (R Z5776 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u72 Z2082 72),(R Z6764 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2872,Z7419,Z2872,Z2872⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z5202 u42 42) u106 106),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1330 u30 30),Z6070,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2317 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3102 u92 92),(R Z7601 u30 30),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z565,Z5393,Z565,Z565⟩,⟨Z1563,Z6318,Z1563,Z1563⟩,⟨(R u49 Z2530 49),(R Z7186 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3412⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z5547 u23 23) u87 87),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1862,(R Z6538 u92 92),Z1862,Z1862⟩,⟨(R u49 Z2682 49),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3618⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4925,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1143,(R (R Z5853 u42 42) u106 106),Z1143,Z1143⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6796 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2947,Z7442,Z2947,Z2947⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z5232 u23 23) u87 87),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1359 u92 92),Z6140,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6978,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7650 u92 92),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u14 Z689 14),Z5416,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1604,(R Z6364 u92 92),Z1604,Z1604⟩,⟨(R u49 Z2579 49),Z7215,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3463⟩,⟨⟨Z995,(R (R (R (R Z5572 u23 23) u42 42) u87 87) u106 106),Z995,Z995⟩,⟨(R u109 Z1924 109),(R Z6590 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2749,(R Z7338 u16 16),Z2749,Z2749⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,Z5596,Z1027,Z1027⟩,⟨Z1992,Z6678,Z1992,Z1992⟩,⟨Z2783,(R (R Z7365 u16 16) u30 30),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4971 u23 23) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u72 Z1243 72),Z5982,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u107 Z2235 107),Z6903,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2998 u106 106),(R (R Z7488 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z459,Z5324,Z459,Z459⟩,⟨Z1416,Z6214,Z1416,Z1416⟩,⟨Z2479,(R (R Z7021 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3252,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R u72 Z808 72),(R (R Z5495 u42 42) u106 106),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z6446 u64 64) u128 128),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2650,(R Z7255 u92 92),Z2650,Z2650⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1096,Z5683,Z1096,Z1096⟩,⟨Z2050,Z6717,Z2050,Z2050⟩,⟨Z2840,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z270 u8 8),Z5031,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z6026 u64 64) u128 128),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u107 Z2275 107),(R Z6927 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3052,(R Z7578 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z525 43),Z5360,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1435,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1435,Z1435⟩,⟨(R u113 Z2511 113),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z908 u17 17),(R (R Z5523 u23 23) u87 87),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u107 Z1815 107),Z6488,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2670,(R Z7303 u16 16),Z2670,Z2670⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,(R (R Z5803 u42 42) u106 106),Z1131,Z1131⟩,⟨Z2087,(R Z6768 u16 16),Z2087,Z2087⟩,⟨(R Z2888 u128 128),(R Z7424 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u72 Z380 72),Z5209,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1341,Z6088,Z1341,Z1341⟩,⟨(R u109 Z2322 109),Z6960,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3108 45),Z7628,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z593,Z5398,Z593,Z593⟩,⟨(R (R Z1570 u78 78) u93 93),Z6330,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2550 113),Z7191,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3418⟩,⟨⟨Z971,(R (R Z5551 u23 23) u87 87),Z971,Z971⟩,⟨Z1876,(R Z6552 u92 92),Z1876,Z1876⟩,⟨(R u49 Z2699 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3633⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4936,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,(R (R Z5857 u42 42) u106 106),Z1201,Z1201⟩,⟨(R u43 Z2214 43),(R Z6809 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2961,(R Z7447 u92 92),Z2961,Z2961⟩⟩,⟨⟨(R u72 Z396 72),(R (R Z5241 u42 42) u106 106),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1371,Z6150,Z1371,Z1371⟩,⟨(R u109 Z2363 109),(R Z6983 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3201,(R Z7656 u30 30),Z3201,Z3201⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R (R Z5425 u23 23) u42 42) u87 87) u106 106),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1619 u87 87) u93 93),Z6376,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2604 113),Z7219,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3488⟩,⟨⟨Z999,(R (R (R (R Z5576 u23 23) u42 42) u87 87) u106 106),Z999,Z999⟩,⟨Z1943,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1943,Z1943⟩,⟨Z2757,(R (R Z7343 u16 16) u92 92),Z2757,Z2757⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1037 u92 92),(R (R Z5626 u42 42) u106 106),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2006,(R (R Z6686 u64 64) u128 128),Z2006,Z2006⟩,⟨Z2787,(R Z7373 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4977 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u72 Z1247 72),(R Z5992 u92 92),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2239 107),Z6913,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3011 43),(R (R Z7511 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u14 Z476 14),(R (R Z5332 u23 23) u87 87),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1420,Z6226,Z1420,Z1420⟩,⟨(R Z2485 u128 128),(R Z7043 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3262 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u72 Z812 72),Z5503,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1731,(R Z6454 u92 92),Z1731,Z1731⟩,⟨Z2654,Z7268,Z2654,Z2654⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,(R (R Z5695 u42 42) u106 106),Z1102,Z1102⟩,⟨Z2057,(R Z6732 u16 16),Z2057,Z2057⟩,⟨Z2852,Z7405,Z2852,Z2852⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z5044 u42 42) u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1311,(R Z6040 u16 16),Z1311,Z1311⟩,⟨(R Z2294 u106 106),Z6933,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3074 u64 64),Z7586,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z5383,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1481 29),Z6300,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2522,(R Z7176 u16 16),Z2522,Z2522⟩,⟨Z3359,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z924,(R (R Z5527 u23 23) u87 87),Z924,Z924⟩,⟨(R Z1833 u97 97),(R Z6498 u30 30),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨Z2674,(R Z7308 u16 16),Z2674,Z2674⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,Z5813,Z1135,Z1135⟩,⟨(R u72 Z2091 72),(R Z6774 u16 16),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R Z2892 u128 128),Z7428,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z5223 u23 23) u87 87),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1351,(R Z6108 u16 16),Z1351,Z1351⟩,⟨(R u109 Z2326 109),Z6967,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3134 109),Z7639,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z613,(R (R Z5403 u42 42) u106 106),Z613,Z613⟩,⟨(R u29 Z1576 29),Z6338,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u113 Z2554 113),Z7198,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩,⟨⟨(R Z986 u81 81),(R (R Z5555 u23 23) u87 87),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1884,(R (R (R Z6566 u64 64) u92 92) u128 128),Z1884,Z1884⟩,⟨(R u113 Z2714 113),(R Z7328 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z4946 u42 42) u106 106),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1219,(R (R Z5861 u42 42) u106 106),Z1219,Z1219⟩,⟨(R u43 Z2222 43),Z6824,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2972 u42 42),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u72 Z400 72),Z5255,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1397,Z6158,Z1397,Z1397⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6992 u30 30) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3205 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5430 u23 23) u87 87),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6388,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2616 113),(R Z7228 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3496⟩,⟨⟨Z1003,(R (R Z5580 u23 23) u87 87),Z1003,Z1003⟩,⟨Z1956,Z6634,Z1956,Z1956⟩,⟨Z2769,(R Z7349 u16 16),Z2769,Z2769⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R (R Z5640 u42 42) u106 106),Z1042,Z1042⟩,⟨Z2032,(R (R Z6698 u64 64) u128 128),Z2032,Z2032⟩,⟨Z2819,(R Z7383 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4985 u42 42) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1278 u17 17),Z6010,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u43 Z2247 43),(R Z6918 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3031 107),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z5338 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1425,(R Z6248 u16 16),Z1425,Z1425⟩,⟨(R u49 Z2492 49),(R (R Z7058 u16 16) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3321,(R (R Z7739 u30 30) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z822,(R (R Z5513 u23 23) u87 87),Z822,Z822⟩,⟨Z1769,Z6464,Z1769,Z1769⟩,⟨Z2662,(R Z7293 u16 16),Z2662,Z2662⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1111,(R (R Z5755 u42 42) u106 106),Z1111,Z1111⟩,⟨Z2066,(R Z6748 u16 16),Z2066,Z2066⟩,⟨(R Z2865 u64 64),Z7412,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z5194 u23 23) u87 87),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1321,Z6060,Z1321,Z1321⟩,⟨(R u109 Z2313 109),(R Z6937 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3078 u64 64),(R Z7593 u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z5389,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),(R Z6310 u92 92),(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u49 Z2526 49),(R Z7182 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3378,(R (R Z7829 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z5531 u23 23) u87 87),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1850,Z6518,Z1850,Z1850⟩,⟨Z2678,(R Z7314 u16 16),Z2678,Z2678⟩,Z3613⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨Z1139,(R (R Z5839 u42 42) u106 106),Z1139,Z1139⟩,⟨(R u72 Z2095 72),Z6781,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u113 Z2934 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z5228 u23 23) u87 87),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1355 u92 92),Z6124,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2331 45),(R Z6973 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),(R Z7644 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z5407 u42 42) u106 106),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u29 Z1584 29),Z6354,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u113 Z2558 113),Z7207,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3456⟩,⟨⟨Z991,(R (R Z5563 u23 23) u87 87),Z991,Z991⟩,⟨Z1888,(R Z6580 u30 30),Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4954,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R (R Z1225 u8 8) u23 23),Z5923,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u107 Z2226 107),(R Z6843 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2983,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u72 Z404 72),(R (R Z5292 u42 42) u106 106),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1404,Z6176,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7001 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3209,(R (R Z7686 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z755,Z5442,Z755,Z755⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6412 u92 92),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2633,Z7236,Z2633,Z2633⟩,Z3503⟩,⟨⟨Z1008,(R (R Z5585 u23 23) u87 87),Z1008,Z1008⟩,⟨Z1976,Z6646,Z1976,Z1976⟩,⟨Z2773,(R (R Z7356 u16 16) u92 92),Z2773,Z2773⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,(R (R Z5592 u42 42) u106 106),Z1021,Z1021⟩,⟨Z1989,(R (R Z6670 u64 64) u128 128),Z1989,Z1989⟩,⟨Z2780,(R (R Z7362 u16 16) u30 30),Z2780,Z2780⟩⟩,⟨⟨Z194,(R (R Z4966 u23 23) u87 87),Z194,Z194⟩,⟨Z1240,Z5972,Z1240,Z1240⟩,⟨(R u107 Z2232 107),Z6884,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2995 u106 106),(R (R Z7482 u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5302 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),(R Z6194 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7012,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7695 u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z774,Z5478,Z774,Z774⟩,⟨Z1659,Z6432,Z1659,Z1659⟩,⟨Z2647,(R (R Z7247 u64 64) u128 128),Z2647,Z2647⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R Z5674 u42 42) u106 106),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z2047,(R (R Z6708 u64 64) u128 128),Z2047,Z2047⟩,⟨(R Z2837 u87 87),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z5015 u42 42) u106 106),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R (R Z1302 u81 81) u93 93),Z6020,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u43 Z2252 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3042 107),Z7574,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z512,Z5351,Z512,Z512⟩,⟨Z1431,(R Z6280 u16 16),Z1431,Z1431⟩,⟨(R u113 Z2506 113),(R Z7085 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z904 u17 17),(R (R Z5519 u23 23) u87 87),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1781 u97 97) u106 106),Z6478,(R (R Z1781 u97 97) u106 106),(R (R Z1781 u97 97) u106 106)⟩,⟨Z2667,(R (R Z7298 u16 16) u30 30),Z2667,Z2667⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R (R Z5777 u42 42) u106 106),Z1128,Z1128⟩,⟨Z2083,(R Z6765 u16 16),Z2083,Z2083⟩,⟨Z2873,Z7421,Z2873,Z2873⟩⟩,⟨⟨(R u72 Z333 72),Z5203,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1338,Z6072,Z1338,Z1338⟩,⟨(R u109 Z2319 109),Z6947,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7603 u30 30),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z579,Z5394,Z579,Z579⟩,⟨(R (R Z1566 u78 78) u93 93),Z6320,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3413⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z5548 u23 23) u87 87),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1866,(R Z6540 u92 92),Z1866,Z1866⟩,⟨(R u49 Z2687 49),(R Z7320 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3619⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4929,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1144,(R (R Z5854 u42 42) u106 106),Z1144,Z1144⟩,⟨(R u43 Z2210 43),Z6798,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2950,(R (R Z7443 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u72 Z393 72),(R (R Z5233 u23 23) u87 87),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1360,Z6142,Z1360,Z1360⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6980,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3189,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z5418 u23 23) u87 87),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨Z1605,(R Z6366 u30 30),Z1605,Z1605⟩,⟨(R u49 Z2588 49),Z7216,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3464⟩,⟨⟨Z996,(R (R (R (R Z5573 u23 23) u42 42) u87 87) u106 106),Z996,Z996⟩,⟨(R u109 Z1925 109),(R Z6592 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2750,(R Z7339 u16 16),Z2750,Z2750⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1028,Z5597,Z1028,Z1028⟩,⟨Z1993,Z6682,Z1993,Z1993⟩,⟨Z2784,(R (R Z7366 u16 16) u30 30),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R (R Z4973 u23 23) u42 42) u87 87) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u72 Z1244 72),Z5984,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2236 107),Z6905,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,(R Z7502 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z5327 u23 23) u87 87),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1417,Z6216,Z1417,Z1417⟩,⟨(R Z2482 u128 128),(R (R Z7026 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3258 u128 128),Z7708,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z809,(R (R Z5496 u42 42) u106 106),Z809,Z809⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z6448 u64 64) u128 128),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2651,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2651,Z2651⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,(R (R Z5687 u42 42) u106 106),Z1098,Z1098⟩,⟨Z2051,Z6719,Z2051,Z2051⟩,⟨Z2844,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z5036 u42 42) u106 106),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1307,(R (R Z6028 u64 64) u128 128),Z1307,Z1307⟩,⟨(R u107 Z2276 107),(R Z6928 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3067,(R Z7579 u30 30),Z3067,Z3067⟩⟩,⟨⟨(R u43 Z530 43),Z5361,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1437,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1437,Z1437⟩,⟨(R u113 Z2512 113),(R Z7173 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3352,(R Z7772 u30 30),Z3352,Z3352⟩⟩,⟨⟨Z920,(R (R Z5524 u23 23) u87 87),Z920,Z920⟩,⟨(R u107 Z1818 107),(R (R Z6490 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2671,(R Z7305 u16 16),Z2671,Z2671⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1132,(R (R Z5804 u42 42) u106 106),Z1132,Z1132⟩,⟨(R u72 Z2088 72),(R (R Z6769 u16 16) u92 92),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2889,(R Z7425 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R u72 Z381 72),(R (R Z5216 u42 42) u106 106),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1342,Z6092,Z1342,Z1342⟩,⟨(R u109 Z2323 109),(R Z6961 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7633 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z606,Z5399,Z606,Z606⟩,⟨Z1572,Z6332,Z1572,Z1572⟩,⟨(R u113 Z2551 113),(R Z7192 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3420⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5552 u23 23) u87 87),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1877,(R Z6554 u92 92),Z1877,Z1877⟩,⟨(R u49 Z2700 49),(R Z7325 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3635⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4938 u23 23) u87 87),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1212,(R (R Z5858 u42 42) u106 106),Z1212,Z1212⟩,⟨(R u43 Z2217 43),(R Z6819 u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2968,(R Z7448 u92 92),Z2968,Z2968⟩⟩,⟨⟨(R u72 Z397 72),Z5244,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1374,Z6152,Z1374,Z1374⟩,⟨(R (R Z2381 u78 78) u106 106),Z6984,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3202,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R Z5426 u23 23) u87 87),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R (R Z1620 u87 87) u93 93),Z6380,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2605 113),Z7223,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3489⟩,⟨⟨Z1000,(R (R Z5577 u23 23) u87 87),Z1000,Z1000⟩,⟨Z1947,Z6608,Z1947,Z1947⟩,⟨Z2762,(R (R Z7344 u16 16) u30 30),Z2762,Z2762⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R (R Z5632 u42 42) u106 106),Z1038,Z1038⟩,⟨Z2017,Z6690,Z2017,Z2017⟩,⟨Z2795,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4978 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R Z5994 u30 30),Z1254,Z1254⟩,⟨(R u107 Z2240 107),Z6914,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3016 43),(R Z7525 u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R (R Z5334 u23 23) u42 42) u87 87) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1422,(R (R Z6230 u64 64) u128 128),Z1422,Z1422⟩,⟨(R Z2486 u128 128),(R Z7054 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3263,(R (R Z7733 u30 30) u92 92),Z3263,Z3263⟩⟩,⟨⟨Z813,(R (R Z5509 u23 23) u87 87),Z813,Z813⟩,⟨(R Z1754 u33 33),(R Z6456 u92 92),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨Z2659,(R (R Z7271 u64 64) u128 128),Z2659,Z2659⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R Z5696 u42 42) u106 106),Z1105,Z1105⟩,⟨Z2060,Z6734,Z2060,Z2060⟩,⟨Z2853,Z7406,Z2853,Z2853⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z5045 u42 42) u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1315,Z6048,Z1315,Z1315⟩,⟨(R u45 Z2300 45),Z6934,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3075 u64 64),(R (R Z7587 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z5384 u42 42) u106 106),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u29 (R Z1487 u13 13) 29) u30 30),Z6302,(R (R u29 (R Z1487 u13 13) 29) u30 30),(R (R u29 (R Z1487 u13 13) 29) u30 30)⟩,⟨(R u49 Z2523 49),(R Z7177 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,Z7813,Z3372,Z3372⟩⟩,⟨⟨Z927,(R (R Z5528 u23 23) u87 87),Z927,Z927⟩,⟨Z1837,Z6506,Z1837,Z1837⟩,⟨Z2675,(R Z7309 u16 16),Z2675,Z2675⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1136,(R (R Z5825 u42 42) u106 106),Z1136,Z1136⟩,⟨Z2092,(R Z6775 u16 16),Z2092,Z2092⟩,⟨(R u49 Z2902 49),Z7429,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z5225 u23 23) u87 87),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1352,Z6110,Z1352,Z1352⟩,⟨(R u109 Z2327 109),Z6969,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3137 109),Z7641,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z5404 u42 42) u106 106),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1578,Z6342,Z1578,Z1578⟩,⟨(R u113 Z2555 113),Z7200,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3451⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z5556 u23 23) u87 87),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1885,(R (R (R Z6568 u64 64) u92 92) u128 128),Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R Z7330 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4947,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1222 u8 8) u23 23),(R (R Z5862 u42 42) u106 106),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u43 Z2223 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2973,(R Z7455 u30 30),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z5271 u42 42) u106 106),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1398,(R (R Z6166 u64 64) u128 128),Z1398,Z1398⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6993 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3206 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5437 u42 42) u106 106),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1625,Z6390,Z1625,Z1625⟩,⟨(R u113 Z2617 113),(R Z7229 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3498⟩,⟨⟨Z1004,(R (R Z5581 u23 23) u87 87),Z1004,Z1004⟩,⟨Z1959,Z6638,Z1959,Z1959⟩,⟨Z2770,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2770,Z2770⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z5641 u42 42) u106 106),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z2038,(R (R Z6700 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2821,(R Z7386 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z237 65),Z4986,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,Z6012,Z1283,Z1283⟩,⟨(R u43 Z2248 43),(R Z6919 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3033 107),Z7567,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R (R Z5339 u23 23) u87 87),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1426,(R (R Z6253 u16 16) u92 92),Z1426,Z1426⟩,⟨(R u49 Z2495 49),(R Z7066 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3322,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u72 Z823 72),(R (R Z5514 u23 23) u87 87),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1770,Z6466,Z1770,Z1770⟩,⟨Z2663,(R Z7294 u16 16),Z2663,Z2663⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z5762 u42 42) u106 106),Z1114,Z1114⟩,⟨Z2078,Z6750,Z2078,Z2078⟩,⟨(R Z2866 u64 64),(R Z7413 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z5195,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1322,(R Z6062 u92 92),Z1322,Z1322⟩,⟨(R u109 Z2314 109),Z6938,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3099 u128 128),(R Z7595 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z5390,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1556,(R Z6312 u92 92),Z1556,Z1556⟩,⟨(R u49 Z2527 49),(R Z7183 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3380,(R (R Z7839 u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z5543 u23 23) u87 87),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1853,(R (R Z6530 u64 64) u128 128),Z1853,Z1853⟩,⟨Z2679,(R Z7315 u16 16),Z2679,Z2679⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z4922,Z141,Z141⟩,⟨Z1140,(R (R Z5840 u42 42) u106 106),Z1140,Z1140⟩,⟨Z2096,Z6785,Z2096,Z2096⟩,⟨(R u113 Z2937 113),(R Z7434 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u72 Z389 72),(R (R (R (R Z5229 u23 23) u42 42) u87 87) u106 106),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1356 u92 92),Z6126,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2332 45),Z6974,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R Z7646 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z657 109),Z5408,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 Z1585 29),Z6356,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2574,Z7208,Z2574,Z2574⟩,Z3458⟩,⟨⟨Z992,(R (R Z5564 u23 23) u87 87),Z992,Z992⟩,⟨Z1889,(R Z6582 u30 30),Z1889,Z1889⟩,⟨Z2731,(R (R Z7334 u16 16) u30 30),Z2731,Z2731⟩,Z3682⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4958,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5956,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2227 107),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2985,Z7464,Z2985,Z2985⟩⟩,⟨⟨(R u72 Z405 72),(R (R Z5298 u42 42) u106 106),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R Z1407 u92 92),Z6178,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7002 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3210 u128 128),(R (R Z7687 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z758,(R (R Z5448 u42 42) u106 106),Z758,Z758⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6416 u30 30),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2636,(R (R Z7237 u64 64) u128 128),Z2636,Z2636⟩,Z3506⟩,⟨⟨Z1009,(R (R Z5586 u23 23) u87 87),Z1009,Z1009⟩,⟨Z1979,(R (R Z6649 u64 64) u128 128),Z1979,Z1979⟩,⟨Z2774,(R (R Z7357 u16 16) u92 92),Z2774,Z2774⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3769,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1022,Z5593,Z1022,Z1022⟩,⟨Z1990,Z6674,Z1990,Z1990⟩,⟨Z2781,(R (R Z7363 u16 16) u30 30),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4967 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u72 Z1241 72),Z5974,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u107 Z2233 107),(R Z6901 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2996 u106 106),Z7484,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u65 Z446 65),Z5304,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R Z6198 u30 30),Z1412,Z1412⟩,⟨(R (R Z2459 u16 16) u64 64),Z7014,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3236 u64 64),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z775,(R (R Z5482 u42 42) u106 106),Z775,Z775⟩,⟨Z1665,Z6436,Z1665,Z1665⟩,⟨Z2648,(R (R Z7248 u30 30) u92 92),Z2648,Z2648⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z5679,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2048,(R (R Z6710 u64 64) u128 128),Z2048,Z2048⟩,⟨(R Z2838 u87 87),(R Z7393 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z5023 u42 42) u106 106),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R Z1304 u81 81),Z6022,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u107 Z2273 107),(R Z6925 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3044 107),Z7576,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z519 43),Z5353,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1432,(R Z6284 u16 16),Z1432,Z1432⟩,⟨(R u113 Z2507 113),(R Z7108 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R Z905 u17 17),(R (R Z5520 u23 23) u87 87),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R (R Z1782 u97 97) u106 106),Z6480,(R (R Z1782 u97 97) u106 106),(R (R Z1782 u97 97) u106 106)⟩,⟨Z2668,(R Z7301 u16 16),Z2668,Z2668⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R (R Z5778 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u72 Z2084 72),(R Z6766 u16 16),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2878,(R (R Z7422 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u72 Z335 72),Z5207,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1339,Z6076,Z1339,Z1339⟩,⟨(R u109 Z2320 109),(R Z6949 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7604 u30 30) u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),Z5396,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1568 u78 78) u93 93),Z6322,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2532 49),Z7189,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3415⟩,⟨⟨(R Z960 u17 17),(R (R Z5549 u23 23) u87 87),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1869,(R Z6542 u92 92),Z1869,Z1869⟩,⟨(R u49 Z2688 49),(R Z7321 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3620⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4931 u42 42) u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1145,(R (R Z5855 u42 42) u106 106),Z1145,Z1145⟩,⟨(R u43 Z2212 43),Z6801,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2957,(R (R Z7444 u30 30) u92 92),Z2957,Z2957⟩⟩,⟨⟨(R u72 Z394 72),(R (R Z5234 u23 23) u87 87),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1361,Z6144,Z1361,Z1361⟩,⟨(R u109 Z2357 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3191,(R Z7653 u30 30),Z3191,Z3191⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5419 u23 23) u87 87),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1608,Z6372,Z1608,Z1608⟩,⟨(R u113 Z2602 113),(R Z7217 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3465⟩,⟨⟨Z997,(R (R (R (R Z5574 u23 23) u42 42) u87 87) u106 106),Z997,Z997⟩,⟨(R u109 Z1931 109),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2754,(R Z7341 u16 16),Z2754,Z2754⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1031,(R (R Z5611 u42 42) u106 106),Z1031,Z1031⟩,⟨Z1994,Z6684,Z1994,Z1994⟩,⟨Z2785,(R (R Z7368 u16 16) u30 30),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4974 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1245,Z5986,Z1245,Z1245⟩,⟨(R u107 Z2237 107),(R Z6908 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3005 43),Z7506,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u14 Z470 14),(R (R Z5328 u23 23) u87 87),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1418,Z6218,Z1418,Z1418⟩,⟨Z2483,(R (R Z7033 u64 64) u128 128),Z2483,Z2483⟩,⟨(R Z3260 u128 128),(R (R Z7722 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z810,(R (R Z5498 u42 42) u106 106),Z810,Z810⟩,⟨(R (R Z1676 u92 92) u128 128),Z6450,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2652,(R Z7263 u30 30),Z2652,Z2652⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3849,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1099,(R (R Z5693 u42 42) u106 106),Z1099,Z1099⟩,⟨Z2052,(R Z6721 u92 92),Z2052,Z2052⟩,⟨Z2847,Z7399,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z5042 u42 42) u106 106),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1309,Z6032,Z1309,Z1309⟩,⟨(R u107 Z2277 107),(R Z6930 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3068,Z7580,Z3068,Z3068⟩⟩,⟨⟨(R u43 Z531 43),Z5362,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1438,Z6294,Z1438,Z1438⟩,⟨(R u113 Z2515 113),(R Z7174 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3353,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z922,(R (R Z5525 u23 23) u87 87),Z922,Z922⟩,⟨(R u107 Z1827 107),(R (R Z6492 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2672,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2672,Z2672⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,(R (R Z5805 u42 42) u106 106),Z1133,Z1133⟩,⟨Z2089,(R (R Z6770 u16 16) u30 30),Z2089,Z2089⟩,⟨(R Z2890 u128 128),Z7426,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u72 Z382 72),Z5219,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1343,(R (R Z6100 u64 64) u128 128),Z1343,Z1343⟩,⟨(R u109 Z2324 109),(R Z6962 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3119 45),(R Z7634 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z609,Z5400,Z609,Z609⟩,⟨(R u29 Z1573 29),Z6334,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2552 113),(R Z7193 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3432⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R (R (R Z5553 u23 23) u42 42) u87 87) u106 106),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1879,(R Z6556 u92 92),Z1879,Z1879⟩,⟨(R u113 Z2708 113),(R Z7326 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4939,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1214,(R (R Z5859 u42 42) u106 106),Z1214,Z1214⟩,⟨(R u43 Z2218 43),(R Z6820 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2970 u42 42),(R Z7449 u92 92),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z398 72),(R (R Z5252 u42 42) u106 106),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1383,Z6154,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6988,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3203,Z7663,Z3203,Z3203⟩⟩,⟨⟨Z724,(R (R Z5428 u23 23) u87 87),Z724,Z724⟩,⟨(R Z1621 u93 93),Z6384,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2613 113),Z7225,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3491⟩,⟨⟨Z1001,(R (R Z5578 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1953,Z6616,Z1953,Z1953⟩,⟨Z2763,(R Z7347 u16 16),Z2763,Z2763⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3811,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1040 u92 92),(R (R Z5638 u42 42) u106 106),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2018,Z6692,Z2018,Z2018⟩,⟨Z2815,(R Z7379 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z231 65),Z4982,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u29 Z1255 29),(R Z5996 u30 30),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2241 107),Z6915,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3018 43),(R Z7526 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z488,(R (R Z5335 u23 23) u87 87),Z488,Z488⟩,⟨Z1423,(R Z6236 u16 16),Z1423,Z1423⟩,⟨(R u49 Z2490 49),(R Z7055 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,(R (R Z7734 u30 30) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u72 Z820 72),(R (R Z5511 u23 23) u87 87),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R (R Z1755 u33 33) u42 42),(R Z6458 u30 30),(R (R Z1755 u33 33) u42 42),(R (R Z1755 u33 33) u42 42)⟩,⟨Z2660,Z7288,Z2660,Z2660⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R (R Z5697 u42 42) u106 106),Z1107,Z1107⟩,⟨Z2061,Z6736,Z2061,Z2061⟩,⟨Z2856,(R (R Z7410 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z5046 u42 42) u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,Z6052,Z1316,Z1316⟩,⟨(R u45 Z2307 45),Z6935,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3076,(R (R Z7588 u30 30) u92 92),Z3076,Z3076⟩⟩,⟨⟨(R u107 Z548 107),Z5385,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z6304,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u49 Z2524 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R (R Z7814 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z5529 u23 23) u87 87),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1847,Z6510,Z1847,Z1847⟩,⟨Z2676,(R (R Z7310 u16 16) u92 92),Z2676,Z2676⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1137,(R (R Z5827 u42 42) u106 106),Z1137,Z1137⟩,⟨(R u72 Z2093 72),(R Z6777 u16 16),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨(R u49 Z2911 49),Z7430,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z5226 u23 23) u87 87),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1353,Z6114,Z1353,Z1353⟩,⟨(R u109 Z2328 109),Z6971,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3139 109),(R (R Z7642 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z5405 u42 42) u106 106),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1579,(R (R Z6346 u64 64) u128 128),Z1579,Z1579⟩,⟨(R u113 Z2556 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3452⟩,⟨⟨Z989,(R (R (R (R Z5560 u23 23) u42 42) u87 87) u106 106),Z989,Z989⟩,⟨Z1886,(R Z6576 u30 30),Z1886,Z1886⟩,⟨(R u113 Z2719 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4951,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1223 u23 23),Z5868,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u43 Z2224 43),(R Z6830 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2976,(R Z7457 u30 30),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z402 72),Z5276,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1399,(R (R Z6168 u64 64) u128 128),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6997 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3207 u128 128),Z7683,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z5438,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1630,(R (R Z6398 u64 64) u128 128),Z1630,Z1630⟩,⟨Z2626,Z7230,Z2626,Z2626⟩,Z3500⟩,⟨⟨Z1006,(R (R Z5582 u23 23) u87 87),Z1006,Z1006⟩,⟨Z1962,Z6640,Z1962,Z1962⟩,⟨Z2771,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2771,Z2771⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R Z5642 u42 42) u106 106),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z2041,Z6702,Z2041,Z2041⟩,⟨Z2834,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z239 65),Z4994,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1284,Z6014,Z1284,Z1284⟩,⟨(R u43 Z2249 43),(R Z6920 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3035 107),(R Z7568 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z5340,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1427,(R (R Z6254 u16 16) u92 92),Z1427,Z1427⟩,⟨(R u49 Z2496 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3324,(R Z7744 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R Z826 u78 78),(R (R (R (R Z5515 u23 23) u42 42) u87 87) u106 106),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1778 u97 97) u106 106),Z6468,(R (R Z1778 u97 97) u106 106),(R (R Z1778 u97 97) u106 106)⟩,⟨Z2664,(R Z7295 u16 16),Z2664,Z2664⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1123,(R (R Z5774 u42 42) u106 106),Z1123,Z1123⟩,⟨(R u72 Z2079 72),(R Z6754 u92 92),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2867,(R Z7414 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z328 72),Z5200,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1323,(R Z6064 u92 92),Z1323,Z1323⟩,⟨(R u109 Z2315 109),Z6942,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R (R Z7596 u64 64) u92 92) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z5391 u42 42) u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1558,(R Z6314 u30 30),Z1558,Z1558⟩,⟨(R u49 Z2528 49),(R Z7184 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3382,(R (R Z7847 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R Z934 u81 81),(R (R (R (R Z5545 u23 23) u42 42) u87 87) u106 106),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1856,(R (R Z6532 u64 64) u128 128),Z1856,Z1856⟩,⟨Z2680,(R Z7316 u16 16),Z2680,Z2680⟩,Z3615⟩⟩,⟨⟨⟨Z151,(R (R Z4923 u23 23) u87 87),Z151,Z151⟩,⟨Z1141,(R (R Z5841 u42 42) u106 106),Z1141,Z1141⟩,⟨Z2102,(R (R Z6792 u64 64) u128 128),Z2102,Z2102⟩,⟨Z2942,Z7436,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z5230 u23 23) u87 87),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1357 u92 92),(R Z6130 u92 92),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6975,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3179 u64 64),(R Z7647 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z5409,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1588 29),Z6358,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2575,Z7211,Z2575,Z2575⟩,Z3460⟩,⟨⟨Z993,(R (R (R (R Z5566 u23 23) u42 42) u87 87) u106 106),Z993,Z993⟩,⟨(R u45 Z1892 45),(R Z6586 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,(R Z7335 u16 16),Z2734,Z2734⟩,Z3683⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4960 u42 42) u106 106),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1227 u8 8),Z5962,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2228 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2987,(R (R Z7467 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z406,(R (R Z5299 u42 42) u106 106),Z406,Z406⟩,⟨(R Z1408 u92 92),Z6184,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2435,(R Z7003 u30 30),Z2435,Z2435⟩,⟨Z3211,(R (R Z7688 u30 30) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z767,Z5451,Z767,Z767⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z6420,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2639,(R Z7238 u92 92),Z2639,Z2639⟩,Z3517⟩,⟨⟨Z1016,Z5589,Z1016,Z1016⟩,⟨Z1982,(R (R Z6650 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2775,(R (R Z7358 u16 16) u92 92),Z2775,Z2775⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25350 ok25350)
