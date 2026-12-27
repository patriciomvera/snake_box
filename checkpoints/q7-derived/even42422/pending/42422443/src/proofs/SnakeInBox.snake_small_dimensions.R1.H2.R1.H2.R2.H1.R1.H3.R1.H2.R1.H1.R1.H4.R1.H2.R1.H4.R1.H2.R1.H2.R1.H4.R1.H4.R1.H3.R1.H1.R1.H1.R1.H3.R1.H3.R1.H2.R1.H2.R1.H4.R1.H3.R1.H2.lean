import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s34784 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3326257) (lf 90119) (lf 90119)) (node (lf 125906229469349) (lf 810742501127651372) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557105825) (lf 936825693676134412) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 9445579727140221845530) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911367) (lf 3539301) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915460010125) (lf 9150341751067296202780) (lf 103915460010125) (lf 103915460010125)) (node (lf 778319) (lf 936836691409895456) (lf 778319) (lf 778319)) (node (lf 141303419117745) (lf 7674737344151785357360) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 102815008776339) (lf 810740296400142376) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098981675520925874) (lf 8486367057400671240232) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 189122443133012) (lf 999920069864292403) (lf 189122443133012) (lf 189122443133012)) (lf 114852675792889672658288700)) (node (node (lf 122606352326799) (lf 1135001673762045996) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738221912093) (lf 1144024268595511348) (lf 35738221912093) (lf 35738221912093)) (node (lf 122610245099679) (lf 7305604285601620901902) (lf 122610245099679) (lf 122610245099679)) (lf 9482770506747171700928))) (node (node (node (lf 89070240841860) (lf 3309885) (lf 89070240841860) (lf 89070240841860)) (node (lf 15503581351) (lf 109963243618356) (lf 15503581351) (lf 15503581351)) (node (lf 15369674957) (lf 738668407637180430) (lf 15369674957) (lf 15369674957)) (node (lf 16175112393) (lf 9445471644047699640352) (lf 16175112393) (lf 16175112393))) (node (node (lf 114910844690577) (lf 3309935) (lf 114910844690577) (lf 114910844690577)) (node (lf 26941189365801) (lf 9298023790048298139676) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085573321) (lf 990890335318802468) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389599349) (lf 9445669817824467091516) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569883) (lf 1026926274868174912) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023591) (lf 9150548923247225389096) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 6051225687487578062860) (lf 14967070931) (lf 14967070931)) (lf 8523604031)) (node (node (lf 53330676293661) (lf 1080969473349779520) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557073053) (lf 8855446067257749012544) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010329681) (lf 7674584203072756809742) (lf 70925010329681) (lf 70925010329681)) (lf 3293449))) (node (node (node (lf 13356032135) (lf 3195211) (lf 13356032135) (lf 13356032135)) (node (lf 11745468579) (lf 117661167190102) (lf 11745468579) (lf 11745468579)) (node (lf 1035945575462789254) (lf 990890333842407438) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584129069) (lf 8117504229121800667168) (lf 7584129069) (lf 7584129069))) (node (node (lf 151738242007058) (lf 3219847) (lf 151738242007058) (lf 151738242007058)) (node (lf 106114751783057) (lf 1144024267119116318) (lf 106114751783057) (lf 106114751783057)) (node (lf 14698586323) (lf 999895882286219312) (lf 14698586323) (lf 14698586323)) (lf 991351)) (node (node (lf 121508719730843) (lf 98966248226868) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416524441) (lf 900825490133614636) (lf 12416524441) (lf 12416524441)) (node (lf 12839492372788973043740) (lf 6493992581253686394892) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023743073)) (node (node (lf 106113677893777) (lf 1135043455203901560) (lf 106113677893777) (lf 106113677893777)) (node (lf 8523358271) (lf 1135030264822464608) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212065) (lf 8117459183229922230286) (lf 123710025212065) (lf 123710025212065)) (lf 3227925))) (node (node (node (lf 95118293082253) (lf 3244381) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288703013) (lf 1144037460855996512) (lf 3288703013) (lf 3288703013)) (node (lf 1925339) (lf 936833392875012122) (lf 1925339) (lf 1925339)) (node (lf 1648379043114500142) (lf 9445579732637779984420) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 101165808427158) (lf 13422952515) (lf 101165808427158) (lf 101165808427158)) (node (lf 483379) (lf 8264925063722461151272) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 1153024867290284083) (lf 1761367) (lf 1761367)) (lf 8523833403)) (node (node (lf 52229017165847) (lf 864776900026302492) (lf 52229017165847) (lf 52229017165847)) (node (lf 16845856923) (lf 9372080991117006307372) (lf 16845856923) (lf 16845856923)) (node (lf 53332690034775) (lf 8191201122429109239820) (lf 53332690034775) (lf 53332690034775)) (lf 141304359002337)) (node (node (lf 1368227) (lf 109961767223326) (lf 1368227) (lf 1368227)) (node (lf 35738356162593) (lf 9372081032898448162936) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 9445453626350655242266) (lf 15504023779) (lf 15504023779)) (lf 3244321)))) (node (node (node (node (lf 155659) (lf 3359031) (lf 155659) (lf 155659)) (node (lf 8412490009117514285188) (lf 954857689203769388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197695649) (lf 990868890009886732) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007367) (lf 9445624763136495632410) (lf 15504007367) (lf 15504007367))) (node (node (lf 927837190414786694) (lf 3457383) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4228259887) (lf 6862963500321660567580) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 990879886938439712) (lf 14966989007) (lf 14966989007)) (node (lf 2056437) (lf 8117504237917893689392) (lf 2056437) (lf 2056437))) (node (node (lf 981886983818403986) (lf 864783491928686632) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 93696104730989123072213014) (lf 963880282695057448) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 1153057309192093790) (lf 1794139) (lf 1794139)) (lf 141304224719069)) (node (node (lf 122606218076303) (lf 109962840899630) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570810925) (lf 9298167918430513791028) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161194654) (lf 9445426598155821203470) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9482761497348356702400))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 1080962876816883764) (lf 3288670245) (lf 3288670245)) (node (lf 125358017413252) (lf 806241099852414990) (lf 125358017413252) (lf 125358017413252)) (node (lf 16712081609) (lf 8117360113933724549152) (lf 16712081609) (lf 16712081609))) (node (node (lf 7674638256168252850316) (lf 3424627) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 62125695688745) (lf 8265105201110486532124) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579089) (lf 999889285216452644) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566549) (lf 8117504250012521594950) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537319477261) (lf 131954818023491) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639465) (lf 9298275998224501112872) (lf 3825639465) (lf 3825639465)) (node (lf 16846119067) (lf 7674539165976971395084) (lf 16846119067) (lf 16846119067)) (lf 1153061709118619870)) (node (node (lf 1297089473536073756) (lf 116561655496788) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 139100905971869) (lf 9150666030031676768320) (lf 139100905971869) (lf 139100905971869)) (node (lf 8657838173) (lf 6936768483318561112078) (lf 8657838173) (lf 8657838173)) (lf 3244301))) (node (node (node (lf 17717067782) (lf 3342667) (lf 17717067782) (lf 17717067782)) (node (lf 15772000419) (lf 136352864862328) (lf 15772000419) (lf 15772000419)) (node (lf 14027399367) (lf 999877190588547086) (lf 14027399367) (lf 14027399367)) (node (lf 200118633267244) (lf 9445723845626832846880) (lf 200118633267244) (lf 200118633267244))) (node (node (lf 2080563219) (lf 3539325) (lf 2080563219) (lf 2080563219)) (node (lf 132504104607917) (lf 8855446048566051340318) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 1153018270221000752) (lf 14698569875) (lf 14698569875)) (lf 2089207)) (node (node (lf 121508719730829) (lf 116558434271316) (lf 121508719730829) (lf 121508719730829)) (node (lf 1531963) (lf 9371810775139363586092) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 8117306059743079727116) (lf 139103053766813) (lf 139103053766813)) (lf 70926889590881)) (node (node (lf 7084274890716363292816) (lf 810733705034629148) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341855) (lf 1144046260170244208) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474257) (lf 8191291195521168441358) (lf 141302345474257) (lf 141302345474257)) (lf 3277079))) (node (node (node (lf 918828891648401540) (lf 3162463) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4094009381) (lf 1135039057694261360) (lf 4094009381) (lf 4094009381)) (node (lf 14027432077) (lf 1153019921233346586) (lf 14027432077) (lf 14027432077)) (node (lf 1056881) (lf 9445624768634053771300) (lf 1056881) (lf 1056881))) (node (node (lf 101165808427158) (lf 98966247473163) (lf 101165808427158) (lf 101165808427158)) (node (lf 1532083) (lf 8855247895680004816936) (lf 1532083) (lf 1532083)) (node (lf 5839052823) (lf 1112503470458011718) (lf 5839052823) (lf 5839052823)) (lf 16980598971)) (node (node (lf 17044242358287) (lf 1008893187614048286) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738222026797) (lf 1008916279371497518) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825498701855) (lf 8191246158425383026700) (lf 69825498701855) (lf 69825498701855)) (lf 141304358969537)) (node (node (lf 29139809902627) (lf 810740302104395816) (lf 29139809902627) (lf 29139809902627)) (node (lf 35737953509409) (lf 806229005090111500) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772442787) (lf 7674584209669826576410) (lf 15772442787) (lf 15772442787)) (lf 3522851)))) (node (node (node (node (lf 548899) (lf 3522871) (lf 548899) (lf 548899)) (node (lf 2751782947) (lf 1080958478770372652) (lf 2751782947) (lf 2751782947)) (node (lf 9445602264933595480224) (lf 1112511163147206668) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16711999717) (lf 8191345245313766752282) (lf 16711999717) (lf 16711999717))) (node (node (lf 97316511015053) (lf 3260781) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702695) (lf 6862999529118679597084) (lf 11879702695) (lf 11879702695)) (node (lf 14966972559) (lf 1112485875990003748) (lf 14966972559) (lf 14966972559)) (node (lf 2023635) (lf 9445723854422925869104) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 1134999473395925003) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515671) (lf 1135017068535447592) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 6493893502061884063756) (lf 6241869851) (lf 6241869851)) (lf 1153060609606975708)) (node (node (lf 8191075032088930599054) (lf 1008905282241953844) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714816837451367415836) (lf 1144024268998164538) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843297) (lf 7305631307199385174030) (lf 1843297) (lf 1843297)) (lf 3260675))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 109963646271546) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027664488512300269574) (lf 846754803257671694) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117024664420122792) (lf 7674692299359418548256) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 188435) (lf 3252619) (lf 188435) (lf 188435)) (node (lf 62126769446953) (lf 9371954881531346681884) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353681) (lf 891811144321777712) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712114389) (lf 9445723866517553774662) (lf 16712114389) (lf 16712114389))) (node (node (lf 6241361933) (lf 1080987063388209219) (lf 6241361933) (lf 6241361933)) (node (lf 8120639529) (lf 7084360466799689891884) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057755) (lf 6051252709085342334988) (lf 68725987057755) (lf 68725987057755)) (lf 1148555360443547838)) (node (node (lf 123705863954589) (lf 138551888052348) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697948) (lf 9372062987713613070400) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313249) (lf 8191147080333092323342) (lf 70925010313249) (lf 70925010313249)) (lf 3162383))) (node (node (node (lf 122891) (lf 3260753) (lf 122891) (lf 122891)) (node (lf 102266259734690) (lf 1008922874964869204) (lf 102266259734690) (lf 102266259734690)) (node (lf 647179) (lf 1152999578523328526) (lf 647179) (lf 647179)) (node (lf 8523751527) (lf 7674638258362913259556) (lf 8523751527) (lf 8523751527))) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (node (lf 7084346957107568115856) (lf 6862963506918730334248) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 696403) (lf 936852081955274803) (lf 696403) (lf 696403)) (lf 13872528070710259515448)) (node (node (lf 990895282651873420) (lf 131951597060208) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11585104750433446281242) (lf 1144024268058640428) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103053717661) (lf 7305703363693911605260) (lf 139103053717661) (lf 139103053717661)) (lf 70926621089889)) (node (node (lf 8265006124671624741008) (lf 954848893110747164) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114341567) (lf 9371954913417183887446) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 9445732842930482954254) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277083))) (node (node (node (lf 43433863667727) (lf 3318163) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685025453) (lf 7084261378811794538524) (lf 12685025453) (lf 12685025453)) (node (lf 1695823) (lf 792721498770374688) (lf 1695823) (lf 1695823)) (node (lf 8657969201) (lf 8191345250811324891172) (lf 8657969201) (lf 8657969201))) (node (node (lf 50031738724379) (lf 131951596798019) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639461) (lf 7084387486198430908456) (lf 3825639461) (lf 3825639461)) (node (lf 1108007568553951382) (lf 990906273405468723) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846250171)) (node (node (lf 86440483642843358226989070) (lf 109962438246440) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 33539064504349) (lf 8855274923874838855732) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664186958) (lf 9445669791436188024844) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224751841)) (node (node (lf 55528894308389) (lf 954855490180513832) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288176160) (lf 806234502648332300) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564517) (lf 7674638252865355120666) (lf 7852564517) (lf 7852564517)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 810743600639279150) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 806229005224329230) (lf 680003) (lf 680003)) (node (lf 16175128745) (lf 7305649331493499338784) (lf 16175128745) (lf 16175128745))) (node (node (lf 114910844559503) (lf 3211631) (lf 114910844559503) (lf 114910844559503)) (node (lf 11745419407) (lf 7084387479601361141788) (lf 11745419407) (lf 11745419407)) (node (lf 184725470322766) (lf 936838887815667748) (lf 184725470322766) (lf 184725470322766)) (node (lf 1859795) (lf 8191246184813662093372) (lf 1859795) (lf 1859795))) (node (node (lf 4093878299) (lf 1135001672419401772) (lf 4093878299) (lf 4093878299)) (node (lf 1466519) (lf 8486457129393218813992) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 8117206980551277395980) (lf 14967087323) (lf 14967087323)) (lf 1139548161054572732)) (node (node (lf 8191210140077751713934) (lf 1080966174814896186) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 1035937878343729216) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051105) (lf 9445453619753585475598) (lf 53332690051105) (lf 53332690051105)) (lf 3178761))) (node (node (node (lf 10134610055) (lf 3260743) (lf 10134610055) (lf 10134610055)) (node (lf 11879653541) (lf 1080969473886650432) (lf 11879653541) (lf 11879653541)) (node (lf 127008023044231) (lf 936847138313863182) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664285675688) (lf 7674737335355692335136) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333661736) (lf 900818892124225566) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8855446076609906966672) (lf 1112503468981616688) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980549813) (lf 9445732879214366670928) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914654638235) (lf 86871620321310) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 9297969755648862617644) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057693) (lf 7674566187574735667212) (lf 68725987057693) (lf 68725987057693)) (lf 70927023841345)) (node (node (lf 123708011454623) (lf 1144037460319125600) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 1080981571735781462) (lf 1564735) (lf 1564735)) (node (lf 70925010214945) (lf 8117414147233648443406) (lf 70925010214945) (lf 70925010214945)) (lf 3293455))) (node (node (node (lf 147337511018506) (lf 3277145) (lf 147337511018506) (lf 147337511018506)) (node (lf 128655344124066) (lf 1026943870544150624) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794253) (lf 1112479278249050138) (lf 1794253) (lf 1794253)) (node (lf 8523669583) (lf 7305757420083579682852) (lf 8523669583) (lf 8523669583))) (node (node (lf 14429642899) (lf 10201727043) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497287824) (lf 9150359772062875484200) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 958549) (lf 990895284127760444) (lf 958549) (lf 958549)) (lf 8523849851)) (node (node (lf 18144022454287) (lf 711654512695427100) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107355) (lf 9371954890327439704108) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811278492) (lf 9445525676248111906828) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 116061638510497148659695712)) (node (node (lf 6644080675) (lf 1116978479696379932) (lf 6644080675) (lf 6644080675)) (node (lf 12819226783) (lf 9298276029010826690656) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214430625952) (lf 7305631313796454940698) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3440927))) (node (node (node (lf 81605370723245044522893318) (lf 3309923) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12684992653) (lf 6641584557038233780252) (lf 12684992653) (lf 12684992653)) (node (lf 5436465167) (lf 1112492472791433248) (lf 5436465167) (lf 5436465167)) (node (lf 7583965233) (lf 7674692308155511570480) (lf 7583965233) (lf 7583965233))) (node (node (lf 85232590957988797898440714) (lf 1144000075715338268) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916265447589) (lf 9371783751342576058408) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510272597) (lf 999913478498795600) (lf 6510272597) (lf 6510272597)) (lf 8658067549)) (node (node (lf 105014166282395) (lf 837764098355052588) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860061) (lf 9298023803242437673012) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025195735) (lf 5903651735997144842254) (lf 123710025195735) (lf 123710025195735)) (lf 141303956250849)) (node (node (lf 10773348927599370608674) (lf 1116985076766146600) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 141300197744801) (lf 891789696731340812) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789605) (lf 7305757414586021543962) (lf 15369789605) (lf 15369789605)) (lf 3211569))))) (node (node (node (node (node (lf 155655) (lf 3375413) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 837764098891923500) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728433) (lf 936847138179645452) (lf 141300197728433) (lf 141300197728433)) (node (lf 6913024071) (lf 7674737332057157451802) (lf 6913024071) (lf 6913024071))) (node (node (lf 113811198828687) (lf 3359079) (lf 113811198828687) (lf 113811198828687)) (node (lf 846773498580074636) (lf 9297915703657241051164) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989263) (lf 1112503467907874848) (lf 6375989263) (lf 6375989263)) (node (lf 140753663295664) (lf 8117459201921619902512) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 837756402579759250) (lf 837761893560287243) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1098979476296319140) (lf 9150449844055423057960) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248956272724) (lf 999920075568562268) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 141304224768221)) (node (node (lf 122608365609119) (lf 810743600102408238) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311917) (lf 8855401024664405458996) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699579551) (lf 7674539167076483022862) (lf 140202699579551) (lf 140202699579551)) (lf 9482770506747171569856))) (node (node (node (lf 11074117765) (lf 3326269) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 1008905282778824756) (lf 1384489) (lf 1384489)) (node (lf 15369674885) (lf 806234502782550030) (lf 15369674885) (lf 15369674885)) (node (lf 16175112361) (lf 6936768493214165762080) (lf 16175112361) (lf 16175112361))) (node (node (lf 792721505079378060) (lf 3482023) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 35737416622125) (lf 1080973872201596956) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858284177) (lf 990882085961695268) (lf 114912858284177) (lf 114912858284177)) (node (lf 8121131109) (lf 8191345264005464424508) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214830093) (lf 1080969471201902603) (lf 2214830093) (lf 2214830093)) (node (lf 2023575) (lf 9150593959243499175976) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 6493947545257412608012) (lf 16846151899) (lf 16846151899)) (lf 115457138711704186634616894)) (node (node (lf 1297071879269629980) (lf 1116998270368809024) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 139101174472877) (lf 9150593972437638709312) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332689952801) (lf 8117306060842591354894) (lf 53332689952801) (lf 53332689952801)) (lf 3326217))) (node (node (node (lf 891803995751956615) (lf 3244363) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12550791341) (lf 123158725328992) (lf 12550791341) (lf 12550791341)) (node (lf 1035945575865442438) (lf 990869991333789710) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8389533741) (lf 8191291205416773091360) (lf 8389533741) (lf 8389533741))) (node (node (lf 151738242203666) (lf 3375485) (lf 151738242203666) (lf 151738242203666)) (node (lf 132504104607919) (lf 8486466131094915432478) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 1112511165563125808) (lf 14295916691) (lf 14295916691)) (lf 1040503)) (node (node (lf 103914654638221) (lf 102264783110202) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622825) (lf 8265006130714777223212) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441811996) (lf 6936714439023520940044) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023743041)) (node (node (lf 123705863938193) (lf 756690509506084892) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228341807) (lf 1144037464077221984) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490641) (lf 8191246159524894654478) (lf 141302345490641) (lf 141302345490641)) (lf 3277077))) (node (node (node (lf 95118293049477) (lf 3277149) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094042157) (lf 1080989265095950436) (lf 4094042157) (lf 4094042157)) (node (lf 128657491869900) (lf 1112503467505221658) (lf 128657491869900) (lf 128657491869900)) (node (lf 1648386740366983214) (lf 7674737337554715590692) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 10738671766) (lf 131951059927051) (lf 10738671766) (lf 10738671766)) (node (lf 417827) (lf 6862999535715749363752) (lf 417827) (lf 417827)) (node (lf 5839151175) (lf 1153024867290767420) (lf 5839151175) (lf 5839151175)) (lf 17114833147)) (node (node (lf 34636831121423) (lf 1008892088102420508) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150620029082) (lf 900825490267832366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 9445579719443640451084) (lf 69825498701915) (lf 69825498701915)) (lf 141304359002305)) (node (node (lf 1859747) (lf 1080950782188978206) (lf 1859747) (lf 1859747)) (node (lf 35738221944865) (lf 98418102820912) (lf 35738221944865) (lf 35738221944865)) (node (lf 15772459235) (lf 6493992588950267789338) (lf 15772459235) (lf 15772459235)) (lf 3277089)))) (node (node (node (node (lf 286731) (lf 3408183) (lf 286731) (lf 286731)) (node (lf 8412526037914533249156) (lf 963864888458526764) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197630113) (lf 990890333708189708) (lf 141300197630113) (lf 141300197630113)) (node (lf 15503777959) (lf 8117504225823265783834) (lf 15503777959) (lf 15503777959))) (node (node (lf 927837191354318991) (lf 3178861) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3288719375) (lf 7084324429206577840156) (lf 3288719375) (lf 3288719375)) (node (lf 14027448463) (lf 999897534305124384) (lf 14027448463) (lf 14027448463)) (node (lf 2007267) (lf 8191291214212866113584) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952621714) (lf 954855485616971816) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515699) (lf 1008916278968844328) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 5682236762817187397644) (lf 6376104027) (lf 6376104027)) (lf 141304224719037)) (node (node (lf 122606218043535) (lf 1008901983707070510) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810909) (lf 8265006138411358617658) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161129118) (lf 6051252710184853962766) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162371))) (node (node (node (lf 122887) (lf 3440961) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 1116991673835913268) (lf 3825541157) (lf 3825541157)) (node (lf 125358554284164) (lf 1112485874513608718) (lf 125358554284164) (lf 125358554284164)) (node (lf 16712081577) (lf 8191147090228696973344) (lf 16712081577) (lf 16712081577))) (node (node (lf 936845490254913678) (lf 3473779) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 35737416605737) (lf 9150548916650155622428) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353737) (lf 1153019921904435236) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566517) (lf 8191291226307494019142) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521677) (lf 1008923970718318603) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639541) (lf 9372062974519473537064) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 8117261023746805940236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153061709118619838)) (node (node (lf 88521357631641) (lf 123158725263456) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905906333) (lf 9298239982621621616704) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510321697) (lf 7305703364793423233038) (lf 6510321697) (lf 6510321697)) (lf 3260685))) (node (node (node (lf 17717067782) (lf 3178833) (lf 17717067782) (lf 17717067782)) (node (lf 15772115117) (lf 138551888117884) (lf 15772115117) (lf 15772115117)) (node (lf 1712329) (lf 1112511163281424398) (lf 1712329) (lf 1712329)) (node (lf 200119438671916) (lf 9445732852826087604256) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 5838725143) (lf 3359103) (lf 5838725143) (lf 5838725143)) (node (lf 132503030833297) (lf 9371954882630858309662) (lf 132503030833297) (lf 132503030833297)) (node (lf 981902380739747986) (lf 1153057306105086000) (lf 981902380739747986) (lf 981902380739747986)) (lf 2023655)) (node (node (lf 846764701413228684) (lf 117657945899094) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11584834534455804051482) (lf 1008916279237279788) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 139103322218709) (lf 8191093036038052151308) (lf 139103322218709) (lf 139103322218709)) (lf 70926889590849)) (node (node (lf 8264866511433774596240) (lf 837755302798901276) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575611) (lf 1144050658216755320) (lf 12953575611) (lf 12953575611)) (node (lf 123709890896033) (lf 9445669792535699652622) (lf 123709890896033) (lf 123709890896033)) (lf 3162395))) (node (node (node (lf 918828892453732493) (lf 3211615) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3020201997) (lf 1144046256949018736) (lf 3020201997) (lf 3020201997)) (node (lf 1810637) (lf 738678303241830432) (lf 1810637) (lf 1810637)) (node (lf 925777) (lf 8117504231320823922724) (lf 925777) (lf 925777))) (node (node (lf 12349341849) (lf 116558433779779) (lf 12349341849) (lf 12349341849)) (node (lf 1466531) (lf 9150395800859894513704) (lf 1466531) (lf 1466531)) (node (lf 122609976631495) (lf 990900781685899334) (lf 122609976631495) (lf 122609976631495)) (lf 17114816747)) (node (node (lf 34636696870927) (lf 774711504548495400) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738222026781) (lf 1144024268192858158) (lf 35738222026781) (lf 35738222026781)) (node (lf 52232909938719) (lf 9445624755439914237964) (lf 52232909938719) (lf 52232909938719)) (lf 141304358904033)) (node (node (lf 55528088969251) (lf 837761899868667944) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862469153) (lf 1112473779751305228) (lf 70922862469153) (lf 70922862469153)) (node (lf 1053968771944571042) (lf 8117306067439661121562) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3195173)))) (node (node (node (node (lf 9518817198302440800262) (lf 3359035) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 3154452519) (lf 1116987275789402156) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933327044768) (lf 1153019920293822476) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504023753) (lf 9445732849527552720922) (lf 15504023753) (lf 15504023753))) (node (node (lf 114908697059469) (lf 3309933) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819243183) (lf 7084360458003596869660) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 846775147242684452) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 9445732861622180626480) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477275) (lf 1134999473396146216) (lf 33537319477275) (lf 33537319477275)) (node (lf 2023609) (lf 1144024267790204968) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 6936615359831718608908) (lf 6376087579) (lf 6376087579)) (lf 1153060609606975676)) (node (node (lf 8191210140627843104918) (lf 1135006071808557108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899516968988) (lf 9298167921729048674362) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510338141) (lf 7674566188674247294990) (lf 6510338141) (lf 6510338141)) (lf 3326211))) (node (node (node (lf 1543626759) (lf 3162439) (lf 1543626759) (lf 1543626759)) (node (lf 11342766245) (lf 1080966175351767098) (lf 11342766245) (lf 11342766245)) (node (lf 12027736546106338197510) (lf 1112492471583473678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1080990369708572840) (lf 8117414157129253093408) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 221203) (lf 3375481) (lf 221203) (lf 221203)) (node (lf 91882494649641645491191848) (lf 9297915704756752678942) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8855446076609906966728) (lf 936845484885434416) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16712114357) (lf 9445732873716808532038) (lf 16712114357) (lf 16712114357))) (node (node (lf 6241624093) (lf 1144046255204073539) (lf 6241624093) (lf 6241624093)) (node (lf 12953526453) (lf 900818893063749676) (lf 12953526453) (lf 12953526453)) (node (lf 53332555816989) (lf 6493974566855176880140) (lf 53332555816989) (lf 53332555816989)) (lf 2105473)) (node (node (lf 88521357598865) (lf 139651399680126) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401632412) (lf 9372081002112122585152) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8657838161) (lf 9445525677347623534606) (lf 8657838161) (lf 8657838161)) (lf 3211535))) (node (node (node (lf 221195) (lf 3293521) (lf 221195) (lf 221195)) (node (lf 128654538801314) (lf 1117009266021957716) (lf 128654538801314) (lf 128654538801314)) (node (lf 745539) (lf 1153057303823384590) (lf 745539) (lf 745539)) (node (lf 7584145455) (lf 8117360116132747804708) (lf 7584145455) (lf 7584145455))) (node (node (lf 10268893319) (lf 3539327) (lf 10268893319) (lf 10268893319)) (node (lf 8855301943827497320616) (lf 7084324435803647606824) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241820755) (lf 936852088599216188) (lf 6241820755) (lf 6241820755)) (lf 17249018101)) (node (node (lf 990895282853224588) (lf 136349643571320) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 11585104751532957909018) (lf 8855401020266358947884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9298167940976811344076) (lf 7674638245168773726220) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926621089857)) (node (node (lf 8265006124671490523280) (lf 963856092365504540) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12819325103) (lf 9372026971011221946454) (lf 12819325103) (lf 12819325103)) (node (lf 1013431976714698912) (lf 6051252716781923729434) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293467))) (node (node (node (lf 9961593097067773902854) (lf 3342687) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879686285) (lf 7895918118056491204636) (lf 11879686285) (lf 11879686285)) (node (lf 5436465223) (lf 806241101060374560) (lf 5436465223) (lf 5436465223)) (node (lf 7583965233) (lf 9445723847825856102436) (lf 7583965233) (lf 7583965233))) (node (node (lf 50031738740763) (lf 810733699330375708) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074917) (lf 8264979106917989695528) (lf 4094074917) (lf 4094074917)) (node (lf 1108003719927611542) (lf 990906279244038224) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16846119099)) (node (node (lf 86441664369572064459407374) (lf 1008898685172187176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570860085) (lf 9297996781644673400884) (lf 68723570860085) (lf 68723570860085)) (node (lf 105784551419033653416149022) (lf 8191345237617185357836) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224751809)) (node (node (lf 55528894341157) (lf 963862689435271208) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268019740704) (lf 806241099718197260) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1603345245797105700) (lf 8117360110635189665818) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3375401)))) (node (node (node (node (lf 1204359) (lf 3195197) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 109962840965166) (lf 11745435815) (lf 11745435815)) (node (lf 811075) (lf 1112473779885522958) (lf 811075) (lf 811075)) (node (lf 16711999689) (lf 7674584212968361459744) (lf 16711999689) (lf 16711999689))) (node (node (lf 97317584773261) (lf 3244399) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819226767) (lf 8264979100320919928860) (lf 12819226767) (lf 12819226767)) (node (lf 1513271053890756686) (lf 936847139790258212) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1859763) (lf 9445624781828193304636) (lf 1859763) (lf 1859763))) (node (node (lf 6241361947) (lf 1135006070465912884) (lf 6241361947) (lf 6241361947)) (node (lf 1564839) (lf 9150539916047970631720) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 8190993956846249820172) (lf 14832853203) (lf 14832853203)) (lf 1153060609204125884)) (node (node (lf 1318945) (lf 1135009370343440442) (lf 1318945) (lf 1318945)) (node (lf 103916399599773) (lf 1080973874617516096) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510338129) (lf 6493992582353198022670) (lf 6510338129) (lf 6510338129)) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3293511) (lf 11208351879) (lf 11208351879)) (node (lf 12416524453) (lf 1135012669415194688) (lf 12416524453) (lf 12416524453)) (node (lf 1035945575865450695) (lf 936826795805245454) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1925347) (lf 8117459193125526880288) (lf 1925347) (lf 1925347))) (node (node (lf 945853788618670227) (lf 3473785) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 97318524526737) (lf 963880282023968798) (lf 97318524526737) (lf 97318524526737)) (node (lf 8855446076609906933904) (lf 990890336124108848) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16443547861) (lf 9445732885811436437596) (lf 16443547861) (lf 16443547861))) (node (node (lf 121506840682651) (lf 92369178460200) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526441) (lf 7084387488397454164012) (lf 12953526441) (lf 12953526441)) (node (lf 12839492374438441861204) (lf 8117288045344570212364) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023808625)) (node (node (lf 88521223381137) (lf 1117024658647875696) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592315) (lf 1144031966519083094) (lf 4362592315) (lf 4362592315)) (node (lf 106390194929471084095471648) (lf 8191201123528620867598) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3326223))) (node (node (node (lf 1206988891270258698) (lf 3490139) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1417261) (lf 1080987066072694880) (lf 1417261) (lf 1417261)) (node (lf 1925325) (lf 806241100657721370) (lf 1925325) (lf 1925325)) (node (lf 8523669551) (lf 7674692301558441803812) (lf 8523669551) (lf 8523669551))) (node (node (lf 14429708439) (lf 92368640958504) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827363070096) (lf 9297933724652820332584) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832804051) (lf 1112510066856788028) (lf 14832804051) (lf 14832804051)) (lf 8389615707)) (node (node (lf 34636831121435) (lf 756690508969213980) (lf 34636831121435) (lf 34636831121435)) (node (lf 16845873339) (lf 9372026947921477763116) (lf 16845873339) (lf 16845873339)) (node (lf 9298154428528259072156) (lf 7305757406889440149516) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 116061638501487749844697152)) (node (node (lf 10699552943005363372067) (lf 1134992878205894684) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17114325167) (lf 9372063005305799114848) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 7674566195271317061658) (lf 6913040483) (lf 6913040483)) (lf 3490079))) (node (node (node (lf 87420906365063) (lf 3375461) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915728511141) (lf 6862945485923151052828) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 891811143248035872) (lf 6375989319) (lf 6375989319)) (node (lf 17248952529) (lf 8117414165925346115632) (lf 17248952529) (lf 17248952529))) (node (node (lf 102815008792731) (lf 109961766527006) (lf 102815008792731) (lf 102815008792731)) (node (lf 134702859460773) (lf 900825489865179176) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120885333) (lf 999913474472263760) (lf 8120885333) (lf 8120885333)) (lf 8658067517)) (node (node (lf 122606352326811) (lf 864785696119324716) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221977645) (lf 963880283500363828) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 6051225688587089690638) (lf 140202833862871) (lf 140202833862871)) (lf 141303956250817)) (node (node (lf 10773348927599370633253) (lf 1134999475275661352) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 106115557171377) (lf 891811141905858572) (lf 106115557171377) (lf 106115557171377)) (node (lf 2007269) (lf 7674692296060883664922) (lf 2007269) (lf 2007269)) (lf 3244337))))) (node (node (node (node (node (lf 286727) (lf 3391797) (lf 286727) (lf 286727)) (node (lf 6641602578041397330052) (lf 864785696656195628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197728417) (lf 936825696293617676) (lf 141300197728417) (lf 141300197728417)) (node (lf 6912794663) (lf 8117459189826991996954) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206245908614) (lf 3408231) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1433647) (lf 9371702679952213475356) (lf 1433647) (lf 1433647)) (node (lf 647183) (lf 990879885126164512) (lf 647183) (lf 647183)) (node (lf 111830139851395718072385586) (lf 8191246178216592326704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981871590655615122) (lf 837761894164414504) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1098981675319574692) (lf 9298023796645367906344) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 189124053827670) (lf 1153042462899437660) (lf 189124053827670) (lf 189124053827670)) (lf 141304224768189)) (node (node (lf 87421577519247) (lf 837765197866680366) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311901) (lf 9298122882434240004148) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194702) (lf 8117261024846317568014) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9482770506746634698944))) (node (node (node (lf 1155205) (lf 3350935) (lf 1155205) (lf 1155205)) (node (lf 2751782949) (lf 1026919681288339508) (lf 2751782949) (lf 2751782949)) (node (lf 125358554317000) (lf 738668412200583182) (lf 125358554317000) (lf 125358554317000)) (node (lf 16711983305) (lf 7305703374689027883040) (lf 16711983305) (lf 16711983305))) (node (node (lf 936836693155233932) (lf 3359091) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 62125695688749) (lf 1144024266984898588) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573265) (lf 999889283538378788) (lf 123709085573265) (lf 123709085573265)) (node (lf 8121131061) (lf 9445723861019995635772) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093911069) (lf 123158724870211) (lf 4093911069) (lf 4093911069)) (node (lf 9076653869361316282518) (lf 9298167911833444024360) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 6936669403027247153164) (lf 14967070875) (lf 14967070875)) (lf 141304358985951)) (node (node (lf 1297089471455674396) (lf 1135012668878323776) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 103915996946589) (lf 9298167925027583557696) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329633) (lf 8191093037137563779086) (lf 70925010329633) (lf 70925010329633)) (lf 3178765))) (node (node (node (lf 17717067782) (lf 3260747) (lf 17717067782) (lf 17717067782)) (node (lf 15772016813) (lf 125357748584548) (lf 15772016813) (lf 15772016813)) (node (lf 14027399367) (lf 999877188910473230) (lf 14027399367) (lf 14027399367)) (node (lf 8389435437) (lf 9445669802431304302624) (lf 8389435437) (lf 8389435437))) (node (node (lf 1243039680132513810) (lf 3391869) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 132503030849681) (lf 8855401012569777553438) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698602707) (lf 1153018270220443696) (lf 14698602707) (lf 14698602707)) (lf 974951)) (node (node (lf 121506840682637) (lf 105563317993536) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711622809) (lf 9150449846254446313516) (lf 16711622809) (lf 16711622809)) (node (lf 123709890978005) (lf 7305649320498383061004) (lf 123709890978005) (lf 123709890978005)) (lf 70927023611969)) (node (node (lf 106113677861009) (lf 774704908015599644) (lf 106113677861009) (lf 106113677861009)) (node (lf 4228341791) (lf 1144039663100477540) (lf 4228341791) (lf 4228341791)) (node (lf 123710025113761) (lf 9445624756539425865742) (lf 123710025113761) (lf 123710025113761)) (lf 3293461))) (node (node (node (lf 774704907479523460) (lf 3293533) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288702989) (lf 1117018062114979940) (lf 3288702989) (lf 3288702989)) (node (lf 1712333) (lf 990890334647713818) (lf 1712333) (lf 1712333)) (node (lf 1648386739695894574) (lf 8117459195324550135844) (lf 1648386739695894574) (lf 1648386739695894574))) (node (node (lf 101165808427158) (lf 131951059927107) (lf 101165808427158) (lf 101165808427158)) (node (lf 417811) (lf 7084360464600666636328) (lf 417811) (lf 417811)) (node (lf 6376054855) (lf 936857586157355078) (lf 6376054855) (lf 6376054855)) (lf 16980599019)) (node (node (lf 52229017165839) (lf 1080949682140479516) (lf 52229017165839) (lf 52229017165839)) (node (lf 1548349) (lf 8265006131814288850990) (lf 1548349) (lf 1548349)) (node (lf 69825498701911) (lf 7674737324360576057356) (lf 69825498701911) (lf 69825498701911)) (lf 141304358969585)) (node (node (lf 1351717) (lf 1134993977717522462) (lf 1351717) (lf 1351717)) (node (lf 70922862567473) (lf 806222408020246540) (lf 70922862567473) (lf 70922862567473)) (node (lf 15772475619) (lf 6936714446720102334490) (lf 15772475619) (lf 15772475619)) (lf 3326241)))) (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 1008900884732313644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7121298999747529801888) (lf 990868891822161932) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108012517094375590) (lf 8191291202118238208026) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 927837191354310790) (lf 3195245) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 3154436111) (lf 900814493943431196) (lf 3154436111) (lf 3154436111)) (node (lf 14966972615) (lf 1153019921635999776) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 9445669811227397324848) (lf 2007251) (lf 2007251))) (node (node (lf 1286173) (lf 1116985074618007563) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 1080973873006903336) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 5903597691702104670220) (lf 6241869907) (lf 6241869907)) (lf 141304224522429)) (node (node (lf 122608365592719) (lf 837768496401563700) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570745373) (lf 9298023806540972556346) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918370892693662) (lf 6493974567954688507918) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195139))) (node (node (node (lf 188423) (lf 3506497) (lf 188423) (lf 188423)) (node (lf 3825606697) (lf 1135006072345428020) (lf 3825606697) (lf 3825606697)) (node (lf 125358554316932) (lf 846754799298174990) (lf 125358554316932) (lf 125358554316932)) (node (lf 16174882985) (lf 9445525687243228184608) (lf 16174882985) (lf 16174882985))) (node (node (lf 936845490254913676) (lf 3506547) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 62125695672361) (lf 9371909845535072895004) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085524113) (lf 846775148047990832) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852433461) (lf 9445669823322025230406) (lf 7852433461) (lf 7852433461))) (node (node (lf 51131384602653) (lf 1080981565829988363) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543145) (lf 9372080988917983051816) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 8191048000041778364428) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230)) (node (node (lf 88521357631633) (lf 125357748519012) (lf 88521357631633) (lf 88521357631633)) (node (lf 7084401006900703232156) (lf 9372026958916594040896) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010313297) (lf 7674638246268285353998) (lf 70925010313297) (lf 70925010313297)) (lf 3293453))) (node (node (node (lf 2162728) (lf 3211601) (lf 2162728) (lf 2162728)) (node (lf 15772115119) (lf 139651399745662) (lf 15772115119) (lf 15772115119)) (node (lf 647235) (lf 1152999578522771470) (lf 647235) (lf 647235)) (node (lf 200119438573612) (lf 6936768495413189017636) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 10256777031044682629126) (lf 3383707) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751733905) (lf 9372026940224896368670) (lf 106114751733905) (lf 106114751733905)) (node (lf 1744981) (lf 891816092325429308) (lf 1744981) (lf 1744981)) (lf 2023639)) (node (node (lf 990879889489084556) (lf 123155504037984) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11585104751533025091634) (lf 1080973873275338796) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890928797) (lf 9445471633052583362572) (lf 123709890928797) (lf 123709890928797)) (lf 70926889525313)) (node (node (lf 8265006124671624773784) (lf 864776900563173404) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575599) (lf 1144052857240010876) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474209) (lf 8191345238716696985614) (lf 141302345474209) (lf 141302345474209)) (lf 3195163))) (node (node (node (lf 918828892453707908) (lf 3244383) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4094009357) (lf 1135043455740772472) (lf 4094009357) (lf 4094009357)) (node (lf 1679501) (lf 806234503990509600) (lf 1679501) (lf 1679501)) (node (lf 925745) (lf 8191291207615796346916) (lf 925745) (lf 925745))) (node (node (lf 1269787) (lf 123155503644683) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 9297969753449839362088) (lf 1466515) (lf 1466515)) (node (lf 122609976533143) (lf 1112510067527876678) (lf 122609976533143) (lf 122609976533143)) (lf 17114816731)) (node (node (lf 52228882915343) (lf 837761899331797032) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311931) (lf 7084387492795500675124) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364451359) (lf 8117504218126684389388) (lf 69825364451359) (lf 69825364451359)) (lf 141304358904001)) (node (node (lf 29140078338083) (lf 864783497632940072) (lf 29140078338083) (lf 29140078338083)) (node (lf 96718788228421268288241712) (lf 806232303625043980) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876069) (lf 6936768489915630878746) (lf 1876069) (lf 1876069)) (lf 3227941)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 1135001674298916908) (lf 6912548903) (lf 6912548903)) (node (lf 9445602263833815416992) (lf 1153057303689166860) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504023721) (lf 6493992592248802672672) (lf 15504023721) (lf 15504023721))) (node (node (lf 97317584773263) (lf 3342701) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879702671) (lf 8264952078723155656732) (lf 11879702671) (lf 11879702671)) (node (lf 1513271053890756686) (lf 891811143516471332) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2056403) (lf 7674737350748855124028) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521691) (lf 1080958476085461003) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564851) (lf 7896161319033439420456) (lf 1564851) (lf 1564851)) (node (lf 6107586587) (lf 7305550241306580729868) (lf 6107586587) (lf 6107586587)) (lf 9445872513900345000124)) (node (node (lf 8191210140627843104910) (lf 864793392700719162) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103916399665325) (lf 963880284305670208) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690051153) (lf 8117288046444081840142) (lf 53332690051153) (lf 53332690051153)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3211591) (lf 2617368583) (lf 2617368583)) (node (lf 11879653543) (lf 109964048924736) (lf 11879653543) (lf 11879653543)) (node (lf 98531217821735768159698950) (lf 1112497969141694478) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117019166727536808) (lf 8191201133424225517600) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 679955) (lf 3408249) (lf 679955) (lf 679955)) (node (lf 11216124826914795126824) (lf 8264916051025648255006) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8265082710607389065360) (lf 936847140595564592) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16980549861) (lf 8191345275000580702288) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569869) (lf 1144052852273938499) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416622761) (lf 8264952087519248678956) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605853) (lf 6936696424625011425292) (lf 68725718605853) (lf 68725718605853)) (lf 70927023841401)) (node (node (lf 106113677910161) (lf 1080987065535823968) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298010295745849426076) (lf 1080980472224153684) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510223393) (lf 7305757407988951777294) (lf 6510223393) (lf 6510223393)) (lf 3244303))) (node (node (node (lf 1155085) (lf 3342673) (lf 1155085) (lf 1155085)) (node (lf 128655344124076) (lf 1008923974476496982) (lf 128655344124076) (lf 128655344124076)) (node (lf 1486237360290545674) (lf 806232304564568090) (lf 1486237360290545674) (lf 1486237360290545674)) (node (lf 8523751503) (lf 8191147092427720228900) (lf 8523751503) (lf 8523751503))) (node (node (lf 14429659287) (lf 3277185) (lf 14429659287) (lf 14429659287)) (node (lf 8855234388183685070992) (lf 8264916056523206393896) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7852499029) (lf 936852084572684348) (lf 7852499029) (lf 7852499029)) (lf 17249018041)) (node (node (lf 1302559) (lf 138548666826876) (lf 1302559) (lf 1302559)) (node (lf 12819341499) (lf 8855446056262632734764) (lf 12819341499) (lf 12819341499)) (node (lf 8265136760400524181660) (lf 8117360102938608271372) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70926620958785)) (node (node (lf 1335331) (lf 1008892088639291420) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 9150666047623862812768) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 6493974574551758274586) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326235))) (node (node (node (lf 9961593105863866925062) (lf 3440993) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12684992677) (lf 8264852999531353325596) (lf 12684992677) (lf 12684992677)) (node (lf 6376005711) (lf 792721503333777440) (lf 6376005711) (lf 6376005711)) (node (lf 8657969233) (lf 9445732855025110859812) (lf 8657969233) (lf 8657969233))) (node (node (lf 85231410240267290920763402) (lf 864776894858919964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 7852171301) (lf 9150422822457658785832) (lf 7852171301) (lf 7852171301)) (node (lf 1108007568553853078) (lf 990906275217506384) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072701)) (node (node (lf 88521357615255) (lf 1144006673993547816) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064438813) (lf 8265006135112823734324) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664121374) (lf 9445723834631716569100) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224686305)) (node (node (lf 10773132750418941878306) (lf 1008898685709058088) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 96718788228420168508112928) (lf 1112485874379390988) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1876195) (lf 8191147086930162090010) (lf 1876195) (lf 1876195)) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3244349) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 837768496938434612) (lf 11745419427) (lf 11745419427)) (node (lf 15369674953) (lf 806232303759261710) (lf 15369674953) (lf 15369674953)) (node (lf 15503794345) (lf 8117306070738196004896) (lf 15503794345) (lf 15503794345))) (node (node (lf 114909770817677) (lf 3260783) (lf 114909770817677) (lf 114909770817677)) (node (lf 855780697969049742) (lf 7822284264148849655836) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513271053890756686) (lf 936838890433151012) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1728691) (lf 8117504244514963456060) (lf 1728691) (lf 1728691))) (node (node (lf 33537051025421) (lf 864793387533336634) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564823) (lf 9371900844932887904296) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 9445372553860781031436) (lf 16846135515) (lf 16846135515)) (lf 2089087)) (node (node (lf 35736342749213) (lf 1008911879311720512) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021037) (lf 1117002671636545600) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838175) (lf 6936714440123032567822) (lf 8657838175) (lf 8657838175)) (lf 3227913))) (node (node (node (lf 13355835527) (lf 3342663) (lf 13355835527) (lf 13355835527)) (node (lf 12416589993) (lf 1144019868669952064) (lf 12416589993) (lf 12416589993)) (node (lf 963883583378350214) (lf 1112503466699915278) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 2056427) (lf 8191246169420499304480) (lf 2056427) (lf 2056427))) (node (node (lf 5704687645) (lf 3539321) (lf 5704687645) (lf 5704687645)) (node (lf 97318524493969) (lf 1008916278297755678) (lf 97318524493969) (lf 97318524493969)) (node (lf 8855446076609772716176) (lf 999895880608145456) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16443547829)) (node (node (lf 103914386186381) (lf 94568201715756) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526425) (lf 8264979109117012951084) (lf 12953526425) (lf 12953526425)) (node (lf 12839366271999406669852) (lf 8191075021639542636556) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023808609)) (node (node (lf 106113677893785) (lf 1135039057157390448) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592303) (lf 1080987069293920352) (lf 4362592303) (lf 4362592303)) (node (lf 123710025212113) (lf 9445579720543152078862) (lf 123710025212113) (lf 123710025212113)) (lf 3178773))) (node (node (node (lf 1206988891270258698) (lf 3178845) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33538393350181) (lf 1117015863091724384) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794255) (lf 846775146571595802) (lf 1794255) (lf 1794255)) (node (lf 1648386740367179854) (lf 8117414159328276348964) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 14429642887) (lf 105562780491840) (lf 14429642887) (lf 14429642887)) (node (lf 1466419) (lf 9371720700947792756776) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 999902483382517820) (lf 16443482325) (lf 16443482325)) (lf 8389615675)) (node (node (lf 52229017165851) (lf 774704907478728732) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001394393243) (lf 9298276000423524368428) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976408625308) (lf 7674692288364302270476) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304359002361)) (node (node (lf 1351843) (lf 1144000077460652060) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 9372081019704308629600) (lf 17114325151) (lf 17114325151)) (node (lf 6778806307) (lf 8117288053041151606810) (lf 6778806307) (lf 6778806307)) (lf 3178785))) (node (node (node (lf 96216999387271) (lf 3391845) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318390243469) (lf 7084306414808068325404) (lf 97318390243469) (lf 97318390243469)) (node (lf 647239) (lf 936836688792412192) (lf 647239) (lf 647239)) (node (lf 17248952497) (lf 8191201142220318539824) (lf 17248952497) (lf 17248952497))) (node (node (lf 120407194837147) (lf 1080950779503951883) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 7822284270745919422504) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8120967255) (lf 1112511167710609488) (lf 8120967255) (lf 8120967255)) (lf 8389566557)) (node (node (lf 88521357582479) (lf 109962706681900) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977629) (lf 1080973873812209716) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 6493947546356924235790) (lf 123710025162911) (lf 123710025162911)) (lf 141303419248833)) (node (node (lf 125906229436579) (lf 1144006674530418728) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557171361) (lf 891789700019830796) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876133) (lf 8117414153830718210074) (lf 1876133) (lf 1876133)) (lf 3260721))))) (node (node (node (node (node (lf 548871) (lf 3424565) (lf 548871) (lf 548871)) (node (lf 8412526040113757855906) (lf 109962706747436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197695665) (lf 1112503466565697548) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400238163494748198) (lf 8191246166121964421146) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 927828394321764486) (lf 3424615) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3288719399) (lf 6641602571436743295004) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 990890335050367008) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 9445624775231123537968) (lf 2023669) (lf 2023669))) (node (node (lf 981886983952629915) (lf 864783491727163403) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516153) (lf 9371810772940340330536) (lf 516153) (lf 516153)) (node (lf 189124053827668) (lf 1153043562411065438) (lf 189124053827668) (lf 189124053827668)) (lf 139105067049149)) (node (node (lf 105014032031887) (lf 864786795630952494) (lf 105014032031887) (lf 105014032031887)) (node (lf 33538661785629) (lf 8855446060660679245876) (lf 33538661785629) (lf 33538661785629)) (node (lf 8265145767599913156766) (lf 8191048001141289992206) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9482770504547611443392))) (node (node (node (lf 1351813) (lf 3375425) (lf 1351813) (lf 1351813)) (node (lf 3288670247) (lf 1035926880543096884) (lf 3288670247) (lf 3288670247)) (node (lf 116561924391044) (lf 1112479277443743758) (lf 116561924391044) (lf 116561924391044)) (node (lf 15369576617) (lf 7674638256163890004000) (lf 15369576617) (lf 15369576617))) (node (node (lf 936845489248256140) (lf 3391859) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737416622121) (lf 8855392004271011168284) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595473) (lf 999897534573559844) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566565) (lf 9445732868219250393148) (lf 8389566565) (lf 8389566565))) (node (node (lf 6241394717) (lf 131954818023435) (lf 6241394717) (lf 6241394717)) (node (lf 4362543157) (lf 9371954888128416448552) (lf 4362543157) (lf 4362543157)) (node (lf 14698569883) (lf 7305604284502109274124) (lf 14698569883) (lf 14698569883)) (lf 141304358756543)) (node (node (lf 1297089473536073758) (lf 1144019868133081152) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 139100905971885) (lf 9371954901322555981888) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321745) (lf 9445471634152094990350) (lf 6510321745) (lf 6510321745)) (lf 3195149))) (node (node (node (lf 2162694) (lf 3293515) (lf 2162694) (lf 2162694)) (node (lf 12550774947) (lf 131954818351216) (lf 12550774947) (lf 12550774947)) (node (lf 1646791) (lf 999897533097164814) (lf 1646791) (lf 1646791)) (node (lf 200119438671972) (lf 8191345248612301635616) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 151738242203676) (lf 3416479) (lf 151738242203676) (lf 151738242203676)) (node (lf 97318390276241) (lf 9371909846634584522782) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134419) (lf 1153019922709741616) (lf 14430134419) (lf 14430134419)) (lf 2040055)) (node (node (lf 121508719763613) (lf 13423018128) (lf 121508719763613) (lf 121508719763613)) (node (lf 9150449853405299277976) (lf 9298023798844391161900) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 121510733455517) (lf 7674584201973245181964) (lf 121510733455517) (lf 121510733455517)) (lf 70926889590897)) (node (node (lf 123708011454609) (lf 783712107270357020) (lf 123708011454609) (lf 123708011454609)) (node (lf 8523341883) (lf 1135039060915486832) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490593) (lf 8117504219226196017166) (lf 141302345490593) (lf 141302345490593)) (lf 3326229))) (node (node (node (lf 918820095555379332) (lf 3342685) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538124849165) (lf 1117024659184746608) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832771277) (lf 999897533902471194) (lf 14832771277) (lf 14832771277)) (node (lf 1974385) (lf 8191246171619522560036) (lf 1974385) (lf 1974385))) (node (node (lf 12349284502) (lf 94568201084972) (lf 12349284502) (lf 12349284502)) (node (lf 1482931) (lf 8264952085320225423400) (lf 1482931) (lf 1482931)) (node (lf 6376054807) (lf 936857582130823238) (lf 6376054807) (lf 6376054807)) (lf 16980599003)) (node (node (lf 52231030448159) (lf 109961767157790) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738222026805) (lf 9371810776238875213870) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690001951) (lf 8117459182130410602508) (lf 53332690001951) (lf 53332690001951)) (lf 141304358969569)) (node (node (lf 24741763391523) (lf 774711505085366312) (lf 24741763391523) (lf 24741763391523)) (node (lf 70922862567457) (lf 1112467182681440268) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504007331) (lf 7305649328194964455450) (lf 15504007331) (lf 15504007331)) (lf 3457315)))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 1026915283241828396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602264933595545776) (lf 999897532962947084) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175128805) (lf 9445669799132769419290) (lf 16175128805) (lf 16175128805))) (node (node (lf 88520417992845) (lf 3244397) (lf 88520417992845) (lf 88520417992845)) (node (lf 4228243471) (lf 9297933718055750565916) (lf 4228243471) (lf 4228243471)) (node (lf 13893165199) (lf 806241101328810020) (lf 13893165199) (lf 13893165199)) (node (lf 2007219) (lf 8191345257408394657840) (lf 2007219) (lf 2007219))) (node (node (lf 2214830107) (lf 1116985074618228776) (lf 2214830107) (lf 2214830107)) (node (lf 1515687) (lf 1117002670025932840) (lf 1515687) (lf 1515687)) (node (lf 8255152219) (lf 6051171644292049518604) (lf 8255152219) (lf 8255152219)) (lf 139104664395965)) (node (node (lf 7010483411371519295630) (lf 864790094165835828) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899919622172) (lf 1080973874214862906) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371950412022486253726) (lf 6936696425724523053070) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3227907))) (node (node (node (lf 319495) (lf 3522881) (lf 319495) (lf 319495)) (node (lf 10920724719606218145828) (lf 864793393237590074) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630279) (lf 846775145766289422) (lf 1630279) (lf 1630279)) (node (lf 1117024664420122824) (lf 7305757417884556427296) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1204243) (lf 3539315) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8855446047466539712540) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178546321) (lf 1112492473865175088) (lf 132505178546321) (lf 132505178546321)) (node (lf 16980582645) (lf 8191345269503022563398) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093878285) (lf 1080987063388209163) (lf 4093878285) (lf 4093878285)) (node (lf 8120705081) (lf 6862999537914772619308) (lf 8120705081) (lf 8120705081)) (node (lf 53332555817045) (lf 9445426597056309575692) (lf 53332555817045) (lf 53332555817045)) (lf 1153061708849987774)) (node (node (lf 106113677910173) (lf 131954818285680) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697964) (lf 9298276011418640646208) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 53332555735073) (lf 8117360104038119899150) (lf 53332555735073) (lf 53332555735073)) (lf 3326221))) (node (node (node (lf 106507) (lf 3244369) (lf 106507) (lf 106507)) (node (lf 15772115107) (lf 963886878691082324) (lf 15772115107) (lf 15772115107)) (node (lf 745551) (lf 1153019920428040206) (lf 745551) (lf 745551)) (node (lf 1639378441600794668) (lf 7305703376888051138596) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607889) (lf 6641602578033813061672) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241820755) (lf 1112497972228702268) (lf 6241820755) (lf 6241820755)) (lf 2039929)) (node (node (lf 990895282853224602) (lf 125354527293540) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 94905178124558541550665754) (lf 1117002670294368300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 6936768482219049484300) (lf 139103322218653) (lf 139103322218653)) (lf 70926889394241)) (node (node (lf 8265006124671624773776) (lf 109961633005596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953575583) (lf 8412724221582542372950) (lf 12953575583) (lf 12953575583)) (node (lf 141302345375905) (lf 9445723835731228196878) (lf 141302345375905) (lf 141302345375905)) (lf 3244315))) (node (node (node (lf 1171471) (lf 3277151) (lf 1171471) (lf 1171471)) (node (lf 11879686309) (lf 1144052854018785404) (lf 11879686309) (lf 11879686309)) (node (lf 14832738445) (lf 738678307805233184) (lf 14832738445) (lf 14832738445)) (node (lf 8657969233) (lf 9445669804630327558180) (lf 8657969233) (lf 8657969233))) (node (node (lf 32437673631771) (lf 123155503644739) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 9371756729744811786280) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951430) (lf 1153030368271532102) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114816699)) (node (node (lf 52228882882575) (lf 864783497096069160) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504365) (lf 8264979113515059462196) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 8191291194421656813580) (lf 69825364418591) (lf 69825364418591)) (lf 141304224751857)) (node (node (lf 29140078370853) (lf 109962438311976) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268288241696) (lf 1112477078286237708) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778806309) (lf 7305703371390492999706) (lf 6778806309) (lf 6778806309)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 3154436131) (lf 1144008873553674284) (lf 3154436131) (lf 3154436131)) (node (lf 581699) (lf 693632411363393550) (lf 581699) (lf 581699)) (node (lf 16712081639) (lf 6936714450018637217824) (lf 16712081639) (lf 16712081639))) (node (node (lf 114909770817679) (lf 3162479) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015240155279) (lf 9297969746852769595420) (lf 105015240155279) (lf 105015240155279)) (node (lf 184724396580942) (lf 1112497970618089508) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056371) (lf 8117459208518689669180) (lf 2056371) (lf 2056371))) (node (node (lf 1946378253) (lf 1080958476085649452) (lf 1946378253) (lf 1946378253)) (node (lf 1466535) (lf 8265096200508301541416) (lf 1466535) (lf 1466535)) (node (lf 104576584825608357357961242) (lf 7674485122781442850828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153060609606779068)) (node (node (lf 8191210140627843072142) (lf 1008908580776837178) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665309) (lf 1008916280579457088) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329693) (lf 8191075022739054264334) (lf 70925010329693) (lf 70925010329693)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 3227975) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222821) (lf 1008911879848591424) (lf 101716705222821) (lf 101716705222821)) (node (lf 118210990497927) (lf 936826793187762190) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117024664419893416) (lf 9445579730438756728864) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678124) (lf 8855211861385427648542) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8855378520966094717072) (lf 936845487502917680) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980549845) (lf 9445723872015111913552) (lf 16980549845) (lf 16980549845))) (node (node (lf 88521223397517) (lf 85772108693532) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622745) (lf 8855247897879028072492) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 7305631306099873546252) (lf 68725987057749) (lf 68725987057749)) (lf 70927023841377)) (node (node (lf 123705863954577) (lf 1135030261064368224) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808193998979228) (lf 1144030867007455316) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8657838113) (lf 7674692289463813898254) (lf 8657838113) (lf 8657838113)) (lf 3260687))) (node (node (node (lf 147336437276682) (lf 3227993) (lf 147336437276682) (lf 147336437276682)) (node (lf 128655344107682) (lf 1117010365533585494) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695949) (lf 806234503587856410) (lf 1695949) (lf 1695949)) (node (lf 8523751471) (lf 9445525689442251440164) (lf 8523751471) (lf 8523751471))) (node (node (lf 10671546515) (lf 3342721) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320592) (lf 8855211866882985787432) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 761941) (lf 1112503469786923068) (lf 761941) (lf 761941)) (lf 1153058410315284664)) (node (node (lf 18144022454295) (lf 139648178454654) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559963) (lf 9298167914032467279916) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344028) (lf 8191147079233580695564) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926084087873)) (node (node (lf 2617548835) (lf 1080949682677350428) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 9372026976508780085344) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564843680) (lf 6936696432321592819738) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3359007))) (node (node (node (lf 9961593105864873598986) (lf 3514795) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11611185293) (lf 9371657643955939688476) (lf 11611185293) (lf 11611185293)) (node (lf 663631) (lf 846775146974248992) (lf 663631) (lf 663631)) (node (lf 8657969201) (lf 7305757426680649449520) (lf 8657969201) (lf 8657969201))) (node (node (lf 85232590831888008332066826) (lf 1080949679992627228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 93091568025198314593337380) (lf 9297996775047603634216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 999913472794427443) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615709)) (node (node (lf 88521357615247) (lf 810742500590780460) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860077) (lf 8855301945472603127860) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424395685918) (lf 9445732841830971326476) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224686273)) (node (node (lf 10773348923201055662114) (lf 1080956279747117096) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 141300197744817) (lf 846775145632071692) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789605) (lf 9445525683944693301274) (lf 15369789605) (lf 15369789605)) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3277117) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 864790094702706740) (lf 11745419399) (lf 11745419399)) (node (lf 14295834757) (lf 720654013691068430) (lf 14295834757) (lf 14295834757)) (node (lf 16712081637) (lf 8191093047033168429088) (lf 16712081637) (lf 16712081637))) (node (node (lf 114910844559501) (lf 3285391) (lf 114910844559501) (lf 114910844559501)) (node (lf 1450033) (lf 8265006121918684200988) (lf 1450033) (lf 1450033)) (node (lf 184725470445649) (lf 990882084149420068) (lf 184725470445649) (lf 184725470445649)) (node (lf 9224480056518695862450) (lf 8191291220809935880252) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129237069837) (lf 1080966172667043898) (lf 51129237069837) (lf 51129237069837)) (node (lf 1368215) (lf 8265105207707556298792) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 5903651734897633214476) (lf 14832853147) (lf 14832853147)) (lf 8658083935)) (node (node (lf 53330676293663) (lf 1035933477075992640) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138589) (lf 1144024269400817728) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338081) (lf 7305649321597894688782) (lf 6510338081) (lf 6510338081)) (lf 3260681))) (node (node (node (lf 13355901063) (lf 3162443) (lf 13355901063) (lf 13355901063)) (node (lf 828759099802173604) (lf 116561655562324) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035941177416278150) (lf 990869989521514510) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8389533797) (lf 9445624766435030515744) (lf 8389533797) (lf 8389533797))) (node (node (lf 151736094523410) (lf 3187075) (lf 151736094523410) (lf 151736094523410)) (node (lf 132503030849705) (lf 1117002669354844190) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430150867) (lf 999897535378866224) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 121506572230797) (lf 95667713343534) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711688377) (lf 9297996777246626889772) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861148) (lf 9445453618654073847820) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 70927023808577)) (node (node (lf 123705863938201) (lf 1144046256412147824) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592287) (lf 1117015866312949856) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 7674737325460087685134) (lf 141302345490653) (lf 141302345490653)) (lf 3195157))) (node (node (node (lf 95117487743109) (lf 3195229) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 1135030261601239136) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925327) (lf 936847139119169562) (lf 1925327) (lf 1925327)) (node (lf 1648386740367179822) (lf 8191201135623248773156) (lf 1648386740367179822) (lf 1648386740367179822))) (node (node (lf 7895918115861830975622) (lf 13422952459) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 7084333443002902364200) (lf 434227) (lf 434227)) (node (lf 134155184283858) (lf 1112511166368432188) (lf 134155184283858) (lf 134155184283858)) (lf 8523833435)) (node (node (lf 18144022421519) (lf 783712106733486108) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325083) (lf 9372062976718496792620) (lf 12819325083) (lf 12819325083)) (node (lf 1826911) (lf 8117414146134136815628) (lf 1826911) (lf 1826911)) (lf 141304359002353)) (node (node (lf 15235063971) (lf 756691609017712670) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 9372063014101892137072) (lf 1581121) (lf 1581121)) (node (lf 13060754226330580041762) (lf 8191075029336124031002) (lf 13060754226330580041762) (lf 13060754226330580041762)) (lf 3211553))) (node (node (node (lf 96217938927759) (lf 3424613) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511117) (lf 8264898035527627112476) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302181903) (lf 936847139521822752) (lf 5302181903) (lf 5302181903)) (node (lf 16174948529) (lf 9445579739234849751088) (lf 16174948529) (lf 16174948529))) (node (node (lf 102814874558611) (lf 810740295393411083) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002857885867424759972) (lf 8265006128515753967656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967253) (lf 1153035865829670992) (lf 8120967253) (lf 8120967253)) (lf 8389369917)) (node (node (lf 105014166282383) (lf 1080958478233501740) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311925) (lf 1135017069340753972) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612375) (lf 6936669404126758780942) (lf 140202699612375) (lf 140202699612375)) (lf 9482770506747171700960)) (node (node (lf 99517413531813) (lf 783720903363379244) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728441) (lf 1112497969007476748) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 8191201130125690634266) (lf 16443547813) (lf 16443547813)) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p34784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eea7cbcb211fda0f8c7cb81551fe63faa7f8c01702113e5e7f683e308ee3fc47cb4ff3918222347dcc4811f713fc61318ff49fdb2c847ddc4811c793e9e23082589f3308a46a24f4588a23e646b24b2188ee11c47cb8b21021a3d147178e95012611a40338015021e021c0c48df89e8b2c847a28119024a3e9a7a2cb21024a3fca590cf9708ee3eec74a80931e8a096c1308b211cb13d167cb84771f763a5404984711e8a37e40c48ff89e8b3eec325888d11821fe444588bf0f963e5c23b8e95012638bc2388451089e3fb474d83eb056e0a1404581551e893fb6234809308e23fc27ddc2631ff605547dd83e31fd9400613b8b209fff13342a04ffd80463f4e0ee8fd29f773fec0aa8451089e3eec7d3888b117e1f2c7a24ffb9f2e098c7f983e308ee3fd27fcc525010e022c00d80150216090c7674ff78a4a042a7fac4710c96223444888c1113e1fe440f82b705720e3c14282290692022c0468093003a398c13b82509fe73e5c23b84711c723eec049846904c6223404588c1050a1fe415b83e51c7e3fc633d8fef8b8612e27cbcf971fce38bc0918d5a9fcf04bc0928d369f2f11447cb8d5b04ca3e627cbc2631f2e0f8c7f381551fdb192c44688c11fd71f7c0d14fe784c63f9a7f4c89f103d3f9e7cb83e308e23f3c46087f9056e0a14046801d002a0ae411182291f3a35143258891113e207c1c982ef1fcb17f41054f9788a23eec7cb8d369fc720943d74fc388a23f0a7f0c01d01113f7e228844f1e893f7613b806c8fc7227c3f14fdb9182217a7ecc03909e53f5e0478fbf002a021a7eac5b5093d3f4e13b82049fa314642c54fcf911a192a7e6c5190b7e162a7e5c5b9093d3f2635b87129f8f11b401285fd08513f1642685b3093d3f0e094805a9f8314940824fb99f723a627dfc46f011e3ef60a280669f7738bc7dcc2630c953ede7c288529f6b1b34364858e9f67116422b8fb18d9a1b242c24faf831a0f6c0464fad83ba00827d5c14703a53ea61ac81069f4f06040c48dd89f4b04447bd80b31e851f4644f87d08e0b1c14385869e9f4709d47d0c1dd04113e7e1328f9d9f1e01627cdc6ff04da04d47ccc64b1f2f3b4402d4f958c963e4e7b9886487f30fe420483249f230bb417580209f1f3b443254f8d845207d27c5c5a70b6a391a7c4c5a71ae53e1e37a864a9f0b21c43ff4f8382ee04127c0c1810b0d3dfe42a8867092e113c29e4f7d9efa3dfc2cd85a71d753dfe7be8eb70b263ae27bec59d0b6616a475a4f7b809e048c02b4f7982fa05fc1924f7780ba3dd676886489ee721c44494f7188da01b27b7c027085516361a080e88b13163422e85889edb117c23085869ed703642784f2d8d920f5c796472d8d921cb21cec39d0dd21c4a7b4c2e7066e0c027b3c14709bd1ec602387b1117e1e627b2c67b09713d8e699811f1c510666188830d03313d862e085589093212422a4f5f80b23d7624b8f5b8f5e209442a4f5987a2103a7abc0491e7322c43ce48cb9e72232a7aac8c111193bc63638ef09ea70d147784f51825637ca1a7c2e1069d3d3e4138f4d919a232a7a5c51302da03da7a4c31d08253d1e0e084109e8b02cc07b4f4381ee3b5c3d24f41897e13ca417c82f10622322403c8b9100d204e46688129dbf1ad438847f3845e0c2476f87f29e7f1ae41814b1b86122c6c3ec4f3d826634aa79dc6c90dc61ca279cc8cd11651fd645187f49e6f20ac45bc8b9116d0c161738304832b201445a419183220c740ca4f358236347a799c1a51e631e9c452c8c10fbd1e563ca882e9113228c44447978f2e22943424f2f8e26051c2aa4805918e2012796c6ef0e5920263cb88090611220e46688829e571b241ed872e85ff0b9c17f430385ce0c0a794c6dd069b0b841a64f278dc61caa792c1dd04a53c7e1a08f1e9e47033c0734f21942613fc5044f1f81aa039a52cca0d14b6190452c4f1d913e1f0a38dc51f02090bf617382fc8e2f1c6c34487169e3729f4572837115e13c66197832b15c93c5e36680d5097e13c278ac6b70e313c4e1de8f1187e610561848edf104d03ae344869509bd038e075831101c5104620a830d08213c3e5838aff0e7a2c0a5ebcba717ae1d4c5ed4f0d828a3b1601280669643008c76743f7880e0fdc1924b1f804a3b1258dc8b9101929b6012846d00d1295e52b831d0e5d299613e806894af1b2427886950e51294e5328a6d0c8a284a527ca4f14a6295c27c8a5c962b2c545908b2309f22c6a58acb15163e13ec58b4b1589fa13fc58a4a4f949e295427d8a50949f13f427f8a4e9e17097c784c0591e0f0ad4782c7a711821fe2781c7ab1e03227c43147ef90e21fba77fc0371dfb0a2c7774efb891612da77cc2231d9b3b3402c4ef78dfe193202cc04f00b13bb604f8eec9deb08a4779c03100913bc635786d69ddf014403a4eed84e63b3a775c29501113ba619e84129dcf231c4534ee5917e20ca771c66d0c913b8617b88038612200c76fc8cd10113b4e00c8ed29dbb00dc03a4edb8f4a3b6645f87b09daf22fc3e54ed58f9a23043d94ed388ca10a2768c89310e21eb2767c46900d13b360fb8ecb8f521fb645887ec9d93122c04444bd88b6117c25a44bb8976115c25e46a98a6e1aa43804ec787ae1bbc1b14ec588da10a2761c3bf033e0fca760c2210c193afe11e823506493af6193836707d9) (ReplayFast.packedGroup 6 0x3a5c37c8e9b00b6356c80684510b863eea228c46908e2024c7b2405b9c5e114422782650256016c3d7882510ce26042c8903f89ae14f24c0c6f913023a6a3e5c071201a01c440f86f51d9e1f2c7dd503d82ba40de2cf81a48f97119c23885bd0a3215642a9810d206e024c09f8df91fb202cc0aa8fdf0f9622fc3de903b899a030281bc5bd08ce14642ac810d1c5e11446ad826500b61e9c46087df206e3a6c81cc3eb0b6e06a281bc5bd1301401629e8fdb10993f0e2f684cd0859223644688c110993b3e03884771d2901c6802881f00e23b3c37d86ff1d62170c7e15031867a103418e80e6a03f030480ec79b0f7f23043df4feb8f36012a7f3c8b10f3a01327e1c4811d5d3b3e40f80710df61bfc7589005130311c43ffc67b08ca1ffa038c07113023b3a71fc31d081926064c09005103e0a7c0498fc30b96172420885c90b96119c37d8e3f07c60094033854d084e12ac0718a389f872604802809308e2119c8154ecf890212146e1498184c601c4802881f08a21bec4c085cb0b9238fc6b58eb307c604a402d87a711821f7c7fc4981903e01c480286fb1d9e119c33d8980943b1eac3f181a8930311c43ffc44b096517a6013842c80e3401440f898100e216f423386f50a32156409f8145021a1bec7f383e30bd237147048159203917a637a85bd08ce14642a98559028a3f9c1f1813f021a11c4818802509ba136c80f8fb50b0e13cc06c85e880e3260440f900504c61bd42de84670a32154c2668559021a28741f184511fd63f0c7bb87ad0f4e1ea42f68871118222c43ff87df0f820ae415b81a3018e088c03882ef05e6367c0139028a06b161436680db09e517a67da85870b1613cc392831901ba1a7c23185e90041287637a85bd08ce14642a984cd0ab204347f3813b09ba136c50e815520623f7c816c0b30f9622fc3de80c0943b16f423386f50a32156409d829f08e23ed42c3858b09e60c4418c831d01aa0c04763902d081e2874817502d943a40b2819c8b10f8140c62428d80a05b11c42de85190b0e3ed437a84670aa612fc27980d50b16156481681c1205f287c1b98a2ea05b12e43b681d0943b0db41bf8a1c930311c480285bd08ce2604049902b889612d24c0c471200a207c37a85bd08ce14642a98981202b14642de8181012e3f667da8587010e12fc7ec4981903e1bd480285bd08ce14642ac8981202940a60ee820aa04718ec2315015903e1bec13190050b7a119c37a85190ab2154c2388587202a408a813c63d2031405625f84710a323ed4266810d029640541f18451050a0adc3fc87fb118222c444687a70f7e1e74324805b0bda030406380af00060bbc179810b008a351411181dd0486081a812c1e30041408e23885bd0a32161c25f858b1f6a119c63d8e3f0e4a1374810c463203318ec34f50138cf612ca802c81f0dea404c23b901904c61bec8028ff2a0371f2c45f87dca00b401475685bf08de14642ac81451c720f8c09f8e03021a154c26684712036407e0aa901d9fbe1f2c45f87dd0345406e09f8e03016604346728fcd1d8e03043e088b10ff60adc142808b011a018400e82509ec314647b047e5904a1f927a0c6cd1e81404e40f901308ee406637f8ea8a027207c809846b1fe6098c37a8451089e14642e085590aa6043409d84cd08ee3594701805b01661e943d488bf11621f2c3e080f906e6031280bc3f9064a1b543c450159fb20232809c263053e11c423b8d651c723f0c09483e30f5a1e9c43888c10ffe1f7c15b8285015a401471c808b02aa068a808c9810119403e00e82589fe711dc7f949818312052a40fc981103e40362428db49f8305ec7e05009816602fa40fc263103d401e2d4853a9fbb119c2e584b4903f207c8038fdd13021214227864b1122227c431900b20123702805c09d08d23c32804c1331e89401e23b8981200b12146df4ffb8a4a041a7f6c1e304b13f764c084851f3a345240fc81f024a3fb2449c0231fb9207e131889313023fb41f18ffb050a1214325888d1122230444f87f9103e0ae41c782290692367c13b900383ba09427fdc3e3056e3fd43fc4ff98b3e06a27fac8c11f9d3fb64c08fe7890a3642449cfe704c62604228864b112621c43d6805b1fd7121468a4fb9826e3fac0334ecf89023aca40dc8c110352c8657b836715d9260623b8471164226040478fb91d2a11a4767810d00ce00547f680869d9f3ee4590898108ee3a547678fed83023eea767c08f08e2113c7eb80871d2e0054767825b0c96224444f88631e893fae22c81049f732c847f581811f722c844c0808f08ee098c7f581811fe611a444688c10ff23fb4234808f0e660f9415b82851d9200547df80670e2e06bc4d24fed890211c47f64ff389023aaa7f6ceb30b9e3d927f5cb21130211c404780870052098c3258fb3911a3e5e460879b008d3d1626b8540930326047cf8d5a93032c8423b8263130204347a2826308e206047e788c10ff23e5c04b85c50116073c14283df056d3e5e7ce8d64930326041318f4589023e746b44981964211dc1318f45012e11c422881810b8a3f3c04588c1050a1fe415b83df07ca073c4c084b90c96224c43887ad00b619ec6b54981812e0604043801b0116171422c8fb308ce162c1ed815102161bbc121897f13021d7c3954b2196423e5c7ddc4811d313e5e5908f97024a)) (q (ReplayFast.packedGroup 6 0x3d207cc05301f110ce20b843281ef014c07b407780a201da17bc2df05ed01e6028807880e701440394431882e10c243bc3bb1d79015e027805680bb013c02e48318922419a3c8c8310f2120664188818908322e442047e791721f9a412c8b910fd1e4e41287929047209441147f1904a1fc23eac8250fa91f1e41287c68f7720943dd480d918220323c6c8c10f191fae46087ea8a2f21dc28b41db9146076a43cc8c7114d21c646388c490d3231c43e4815918e20523ebc8cd0fad177e43885de904321c441040cd913e033242dc89f11a9216644f88588f1f22c43c748579162215a41bc8b1106d1fa645f87e88f1722fc3c54847917e225a422c8bf10d11a164578684908722b4342484191521a1241fc8ab0d09177e43c85de8a2f216c28b4455908a1152407c84308a9203642084549017211c22a47e9907e1152184c80f06111f9e40683088f93202c18441db8fce076a3c8c7e903b503363e480cc80271e44009478d8f1a004a3c9c79300251e3e3c780128f171e2c0094edd88fe014476e4f538d8e3d4a7b5c4c71ed53c9e3648f269e330cc478c47298d921ca2398c6c90e611cae364872a8e5f1b2439740bb85da02ea36bc6c70dad0c0617383009d831b2c760460d8d961832277c6cd09dd13de36684f689e31b3427844f58d9a13d23d1c095052a05dc045845f1e4901d673c80751e1a357203ac7a31d2a39e403a90b1812a3bae01e848f1dd521be44f886e9e87013c08b80b31e860172123c01f048e0422853c26f1e4901d66db90a72112043403a50af84de0822856c239041101d601580751cb61e9e135879d9f2e016203ac46b0056013c66b8cd32156011c3cd879d118222c43d387b500b2096c0ee851f00ea01cc142815504a23c9438d836108be02e481050ab804e11ac26e90a98bfe10b2853cdb721464222841c51d2105429666b8cd304b6081410486bd0bee0d8434f5089809e015c3d7c02b1f2d1e8e73c8f0d1aba1e8c3d78db69eef013c7bb47c191621f040604aab88ae11742aa48a184d60d8c72d47c390e222821b1c25b06c51ebe04a8f0d1aba1ebc20585cd0f8604340e7817721452a9e2fa85fb0d3d1f0e0188f0d1aba105c21780950cfa17342058cd721121f0c5518aaf03a6073c20f80d101ce060455384f50daa13fc27c8aaaa13f09bc1b1c29503ba0944792845f0c7a0d8c04547af9d4200c404a8f0d1aba105c3d7810d213e10c441b88b11136428c0bb871b0036021c0428491050a3a7c84ac71f0cc51ebe7868d5d0062013c20b87c3004e396c135805d0f5e209441e843109c2139474f8f81892214642e08f808f87422423587c3015e02cc6fd81770e354226235804f027637ec05987c3004e396c135805d0f4a1e9c3d488bf118222c43c5879b0f82004c419c04b03d307a405f47c3809e20cc26680c10f821f0c458889f0f521e7c3c8805d0096004c12d826b044607548448e5a9067013c21685ed0bfa396c1358f768f4742542359091021a173401b841719ae334c41984e109ca3a7c28c8f610aaa1c2438184db0d3e045c2fa8dfb008e05ec38d87a31eda007c41285eb107a180421950a3822e37ea84ac06f212a39e47868d5d213e20ce01b8417086220cc45f90a18f32011a84fc46b021a13842728e9f0a3217047b085550d6e1c4c08b86e31bf605ec2c45095a13e36a484a8f0d1a2542566db804f21293ef604d846f1f79427e84f8e791cfe00dc02884170932212c45f8833086242546a781450b66139473e85c10d062aba84fcf0d213e42446ae4f0d88d6026c786509f806e126484ec84f213722c43ce8046a13320943d1509788d63c3284ac0570f5e209442a8498a12704ec38d5091806e01447cb8056a11f1bfc29f508d8b5606a2845c47d1d293b9e18486851dce202a844c5fd0411083e11d8324840f083c00c8206a10f13042955085830a0c92841c51b0d3d3fce23e8ff2a1033e4c3264811861220c440847cd91821f327f6c33b0819260631d8fec914b0c9401d82990119217e452885e90c7260443145e18c7218dc2f0860ca0ff1b4c3c4507d8cda016a83dc2ef205141e62328426a0cf14940c49066a0ef1e6c66dc8c10f4d336666c8cdb064941d62d886f9174941ce0718950a0e30fac837c6f9134941b60188046a0d7009c2144ec785d23b1a834c5190aa9419e08290658036021a831c6ed0e59418637f864a9e0b3c1415c505f96522c9439e8b2ca0bb135c060505b85360c9282cc6cd007213d21b1c2e907aa0d8a82bc0311f2d41561268462a0a71bfc4d25051934e267439e89a2a09f16c429f504d85d20d8a825c6fb0dfe373a279c6cd09e5412637d86ff1c913f3e46086f51f9d411e3f181a2a08b0914231504387c60ada7cbcf970f4d410631e869ea02b092c231405b88fa016a806c27714d93eee13b81dd04ad221e45c88869ecb04bc0998d6c900320944004ecf897e1a7a717c68d0e25333e4eb80611421229e4538684903f023400d810a8fb7007410447cb80c22d1a228c8770fb501c62f6864880b7207c0388ecf00b611443e58e969303227c3cf47cba01a1be474d85cf08e2025c7b286f91d361bd422c8fbb012e173c6668ccf08e206042c580870e4e00ec01c867b202d114602d8ecf00e2207c37a900d0b96119c23884811d32146480a855280b73b3c038881f0f96) (ReplayFast.packedGroup 6 0x247c74a848d1d3e142c0b788490022106c20c81f70d0a08ac408491f9b6e22a601b8ee51db23bbc3298432914f1e94848816b123d20fe09888a886c73f646db883f114e03bc74e813101de3a7441f8fd91b6e134473c84711f3e1be475084811d3e171c02d803d011a0a141b180590f5a3e1415a82b7045a1e9476b87c30dee066c85e8dfb0a4a162c38e865f0c02111c21f50bd9fbe419c1e2834d07de2054414483f9fb236dc1b180ef1d3a20fc0aa81771bf6047c75e90bb8f4a01721b1c26506c639e275ec0ef1d3a047c0279090907f3f646db80ef1d3a431473c8265216603bc74e8fd90f5a3dcc3d28db7218a39e4132804f0336192c32486f90dee1bf441f90bd218e0a140468ebd023e42ea863c7ad0f863e143318661056a0adc412c5db045a08a41e083ef105620942f94ebd9bf636dc02787a5107e3b9400d8029007a3a5420b87e90a12142c0828e9f03863af285ec7a5107e1eb43e18f851fc6334466a90bd010e0a1401e86630cc20ad415b8e950bb608b41e0841707de1fa441588418a1a210241fc491091e3a7c74a850b107d4316027809506c642fe85f90b2a1871174860c295011542fe7f18295217b0214045803d09223a5474f84170a16212285dccd119aa428c84883c5123d42e6247803d050a02321b1c09504d6396c3d1836291a7206446945ff8032094a2fcc5f90bfe1a7a85bc4d3108142d600681f6a1233b5c288909101ed42ce098805ca14b1f9c46850a39dae144407c9091801e1fa2845c4d70a85419e288900f816603e241dc4330cc21f0c41d4fd981de24cc74e4fa59e7223da499c1312111247e76b85110fd2106c007841901f21a1440c834c842f04c402b41db82624242077c1db01de085c6db88a783023e9210bc48501dd076e0ed82170cda39e210bc0ef09a222c20edc8a703b624cc10b8db683b703bc4998db709a239e47cf86f501de076c48f8fa589023a7a499c8a701de076c2418e9f00b21eb47b9864b0dea247e2358f6081df03bc4998fd91f4a3f6448f80ef0cce19a4750840b19a6335c02c805704b609ac72d823905a60f6414890a302f605d419290170daa1c0c39887869fb3247c7ec80ee9e87144c7a14fd98cce334c66b86690cda3a8473c840b1fb236dc04a817f02fa3afc14a82d89fb31e9476c8fcf82aa2b360158072923f03bc0ed891f15993e9673c8f4b84ca0162566c66d1cf2016402b826b1cb6077411c81171bf61c6c28f8107002e02e4852491f81de247c499c5cd0cd23a8248fc0ef0cda03bc0ed8e790f523ce43348ea10816073c04a8db711ef00ac02348c180563bba077c8a7118236dc077821782ee085c6fd48cd88be094a077c8a700b223342e085cd0b2201d414f81db0f4a3a7c750804f19ae1a0c38f80ef1bf61c6c28f81071ed63cb44998acd17a615ac3f440ef8f4a21147f18513109215d447b893301de3cb448f48cd914e01644608db700ea229c0ed88cc9d7b161c2708430919b1eb47b98fe30a5a013c0cd864b0c921bd43538a57050a233438d851f0036156422b808c94af1f0c7c282b7056a198c1e0832d0e721b641f7882f905e1c02466cdfb050a233474f85131092105c74a88d5891e00f404648cd8a3212442c58f61011a3b1c22d900e9183229c02c88c102aa01d43d28ed90a2923064538075119a3a7c4608058919b076c45380750a321704466858b0e3a228444c8cdb00b1233622b88bf1ec23f3c3d948c7806e2316272843091831e9476c87ad0f86013c14588a11dde01dc2b680070fd122fe24682111d2922e60b6887d1157000c03948a18516198a0edc1db115619b409d8e79114222c62428db6914337ec04a84d11142085a455c1db0cda22aa456c037086122ae73c810d03b622a402e87a51dae04ec6fd80b3115636dc04a8217115922be247803d010d22b614a808b010a117c248801d04b23a7c1a4851301f122a6333825b04d6099472d8e790cd23a84205823905a60a1414a8db700ae113601587a51db23bba0edc10d114e01743d68f7303b6192c7bb86a70f4a3b5c09d8dfb0166113c07c86dd1fbe0f140aa88a91cf2016c23887a920663e142268db7007a023414282b7056a0cb4114834d102e201c17b80be907f105c3f44515851601da108c28b1db9076e4548e79021a229c09d8dfb0a5a22ac6db81db0422085e0aa81811e86144c74f42119d2a00f4247805d0f5a1f0c7c28f73011a192c7bb82850d4e0adc15a82270cc2198c2ed86070e721b6444288710e01076e086813b1bf6334466a805d0f5a3e1402780310f4a02cc20b878b04221ea479c8f7703b607ac02441db80ba1eb47b98fe3009e192c7bb88490d4e177436d851503b620fa108c21704220ad2455c10d211122a608688a700ba1e9476b87ad1ee604ec6fd80b3053e01d42278fdf01f2192c7bb81550dba1a9c268844d1b6d13462388095010e00f4845444d821a1e9476b813b1bf63f7c059844f01f20f1422687a920663ce40278cd119aa05a4015878b0bba030405f804509a20ca41088ee6914f099473c807508e211f424084851d2a3a7c6db8181007a228e14a808c913f12447ec489780a63e9243fc47309311e8e13787a290fb014c7a546d18d92295a303c6c50c0d0d4e170835286970b841a546c18d821b42391c6c30e4510d620b843486a30b841a840f580a6))) (q (q (ReplayFast.packedGroup 6 0x5540c481a50b3e3a7a89dd13b1aba01d4718812301c6052c4e75111a2223572869d0d320d944fe8368031086f11ec21b513d8a32154a89dcd5d2222111c74a513989d6132a887d10f20d944de457808d052a02b289ad0f10d3d44ce0ae8513112d1a1640c8684a2630c340c9512f82ba44b628980f683d307a43c5512b82464352894c03900760c92842c1872109449e288815901ee406c0d251258a22056486580f6a24705942cf9121a232447e0d287e30f6d01060208324a233120c88c4fdf82b23f7c039511d8166030288dc1f1018d44660b28072a22f038c4a350af83ba42ba88ac0e3126d444e6ae80751c6242260919088a22341b403a8e31221f1e6c886ccdb1ef5442e2cb853aa213030402b91079e3a1eaa882d0330f9d440e12f8058a203078c2f550e98d6643a287fc48302da01da87ec1e1004143ee3008442a1f31af418250f78166045c43e50f582aa1c6a879c83710c143c62948361021143be3cc90ed9db205ba875c1df0c1217aa874c3390dad439e00f8208a1c7097c11490e2a1cb016483bd0770091438e02c90e19fce1ea286fc17701194376293869ea1b741dc02c50d98062435e09890d59f2e015a869d07700ad0c0619a86bf06011b8e3c487870dc61cc2868c089035a0232444c3d70dde1cc2184c8890611433e04380390649433625f84f0a19308a4864816f890a05ba864c02b1eae1ed2863c7d108a9431619a8300a17f144407c503b8a1614f275ec50b1d793f3e7f1805691bb1e9402b43d387a64132458c57310de20e2268ccdb00ad0d8e35b871481df3b943cc407581de357403a8363011e22c21b1c07511ba36dc1b184d100e92376242807489a31344457907d1cf11f4e059811b01ed01d60778d5d1f9e36dc04788a900ea3f3c6db81811d3e05dc6fd851301de35740478155035e43146fd80530fa21f4c3f78a6d04b609cc13b8e791cb61154864903b0562237281dc011082e431c0fb4fcf80ea05540778d5d1f9e026c73c8acd0f6a3ce401581ad08da40ea7e7c0ef1aba3f3c45450679db201ca7e7c07520ce42fc0aa80ef1aba43143e887b71f9d432e3e887b700e543263e98f730fa211543248417218f3ffc74a50c5821a04dc4538dfaa17f14442858dfb02f63a7a85ec22305b1419e8338e9ca14f1ecc039506781de3574015814508de01d40aa8f0d1cf201cc3da8f392077224c48f8e5a9fff17b47ecc447163d3f0e1148f4580560112762c2851ddd3af62c9853c94af07ec7e180c492431be433b864a923f08a4024491d8f661f34453c0b301ed10de27287991dca10c203ac4370cda39e403a8db701de35740478810886f01d46db80ef1aba023c48f80751b6e03bc6ae808f086e22a2412c023123910de21b80751b6e03bc6ae808f104a3a7409b8dfb00a614440598db7115e3a5420b87e9111619242f688490f8e11b4012903b085910de0778d5d00ea36dc0478436904b03bc6ae80751b6e1b4e047909680eb01d433688a71cf101d603a88a71cf21b4c412491f821a22a2412c28b033605bc3d987b91eaa3e143e1864b0c920adc15a86610cc61be437e8824923b09dc03248f58f8e2252369c8a71cf20a2c03a80ef1aba09843698e5b02de1ecc3dc87cd0f86198c38e891d021a23d248ece7904c2396c011825b1ee123d609b81c31bf602cc833887d06923a7c7dd845f08c2162a454c46d1d89229e0778d5d107f026c408c27314d91b4e0778d5d086f096c536407581de35740cd8e9d08de051403a828b02de1ecc3dc8f55086e19b432586490d4e295a21bc25b04c201b40118e5a80eb03bc6ae81451cf201d404d86691d42173420581ce82df00ac77e40ef81de05bc1b1c481090a3a7c0c08db682df03bc1b1866d090a39e42688db681df05bc3d280ef042e3a720b7c16f02aa3b645668db702ee3af46fd416f81de3a741b1883f009e19b473c816f012a42fa0b7c36301de3a7441f90b301de3a7409887ad1ee636dc1b186691d4203bc74e883f0da605bc453864d0bda00543d58f010f4a199c4548e95086e15042668447085510de01f804100361424288850b1bf63a7c40885c70b16161c3ae8437087218ba453c66d0cd2013c6688cd50dea1bdc37e88a71bf6006c3d28ed91fc639e4750840b0cce013c0cd8cd319a2335466b88c111520a3c74a8041007e2044424841b08321a1440c879506a20fc448e88f511ba0d7c0e190169023334c66b85090a16042c74f835f0b8e405a0b7c36301de3a7441f816f10211b4e3d68f731b6e0d8c3368e790cd23a840778e9d107e1b4c32685ed123e1eac78087a50cce22a474a8f4519a6335c284850b1d3e171c2c5858709da1c9c75f8447087e18e4305875d202d247e369881188ae03bc74e8363107e1eb47b9864d0bda1eac78087a510223a5424684471d3e10942858ffe9023247c1b146d39b6e0d8c336866901de3a7441f863f0dee1bf40b786f50f4a3b647f18e791d42102c333804f0336334466a88c1051e22a474a86d31092106c20c8685088e1e5421f83f111ea237449081c30c221e22369c6f519a6335c284850b1d3e171c2c585870f121c9427584470da61a7c304843e82df03bc74e86fd0dee0d8c31f87a51db236dc3368e7902de0a14460416f88be1e9476c87ad0fde3f8c6db804f19a23354566802b1dde0a3414790a71cb6) (ReplayFast.packedGroup 6 0x11a425b51dd90ba14fa8edc48b0969476638f8574a3af052413f806a9f1f3e3c02e51d58a4a05ec2c347d38a221f4a8e9c2851d91474626b8ebca39f18fc8bf51cd82ee021a8e5cf5b0935472622d845906b204248e3c01f04ad47164268cdb042d470e0188430a2bb043c05980c10f7a3b6476b915ca3830d6408451bf8e5e1ca418686890dad08760108f91043a0c92373c6e50dce118a8dec1b300fe065a8ddc161034946e62358462a36f11bc0a28554a36b1b841a7504d879641328d9c03d091e02228d8c75f07b63c9a8d7c739235b0f041f751ab877e0fba8d4c3a91ed1469e33c887ea34b11e424c91711ddd468e2438449084a109c30791a1802a10fa8cfc05102da144c74a8072a15b009c0ee85fd2159427e13580588f471e8c84f519d84fa01b28cdc3dd0e6116b62d691998cde12528cbc5550aba142437a91958fd2222c3254a65804629928c9c45f1eda16141ee872aa32314648b2518f8276147c2aa518d8d823cdc1f6518b9fc63dfa8c4c12b00ad461e79c906ca30b45a424b51838a3e04228c0c6f50ab1419e8338798a2ff1154780853aa2fb045c05980570f4a1ea4772903309f203028bdc4910302021a8bccebd0a1611c28bbc0270bfa10b28bac285011545ce26d869ea2e31eec42a516f8fd2212a8b6c5af092d1fc63f88894a2d7212c24a5169a13221528b3c837109d45962488586a2c71924446887ea2c33dcc8afc8530931456e3248ed100b1449e43f8e9d9eb60162718c511101937ee76c87f69abb16fc2ac40df8a4a065a03ac0df00ea38c46ae8dfb08de049c74e4e958f7621226fdce9500ea357406f810d1152449c055848f007a00947b88e31021e049c6fd8e9d0a3e118c8ad8189030a111c8acc427087a455e26d84f0a2a704344494e9f899a140274ace9500ea357406f810d1152449c05580251ee238c408781271bf63a7489f851f1d3e12440c4915b08c5449e6ae80df021a454a892c4471f8d429e04890a685ab088c16a50a784e6429a0c5c18b010d429e14a80690112116c00e82529dfb000c0224e798a464532405cf73101536de01b8db69cb712140394db788fe01ca407c837101d335e3dd911899ab138421e4cd3890a3bf2668c46f027e019a58dc6f90b62150a45fc32b0d811bbe37780c090671c7c4ee47a18ab2155435b86e50d3d1bbe00180468bbf02cc89743d78dde0f5c39542f584c23b8a10cc41507d9037e06f8219007a123c4198d5d004a11b417a8b1f084e10f435d84e3897e137a17ac44701bd08666db88331d3a357406f8447163e11b401284270d7601d4718802b01fe3a7c24682191bf6149423185e30bda17f472d8047090a133403a8e3101fe3a7c246805119a6334466a8cd70f361e843cc87bf1db203040638eef001a003c05a80b105e20bd4146828f101a1f2428788790c7a177c34f8601097e10ea10cc0751c6202cc2d5912681ff05942cc912081bf03fc06f4163804a11b485340ff80de3a5401880751c6220cc74e8cd119aa011c3cd87990f3e1efc77287e310b211f489f84310866181426b85ab211a141c27480c1034a0efc19780b3163605ca06fc8331d2a037c6db80751c623a74018847f01fe37ec6688cd5008e1e6c3cc879f0f7e3f6c76c8ee50fc621647779119159a10c42198e9f02aa057c0b184e1043214942c385910352180c26b84e30a0e031c29e86a5065e143c77340df9d2a456406f44719e02115206fce9501be36da07fc0b32249037e03a8e3108be11c401888331d3a3574012846d19a6335c8a280471bf61e6c3cc879f0f7e3b6477287e310b23bbc88c8acd08620a1474f815509c222fc73c827304aa038c036825301fe0d7c26b85ab211a00740f080df1d7e031c28383df064a0bbc3678346a29b18f423151418cc21f0c3dc48339aba11b40128833229a334c66b91570a3e118c2239140a2af01d47188d5d08da00948a68cd319ae37ec0599157163e109c26684dd09b603043de8ed7225e3a7c28c84630bc641028aec02b1fbd455e2238832a28b00ac023879b0f321f3476c8fdea283451458f44f989f210c2419ce95229a3574012846d00ea20cc8ab8dfb027e147c454806d08c602ac836879f0fc645048adc24b020d455e03a88331cf23a540188d5d004a11b405980e320da1e6c3cc87bf1dca03042668427085a18942fe86271cb641f4114843113f313ec4fc514f82b22b32419cd5d004a11b44198dfb229704fc8a848339d2a3574012846d106636dc853c091229d20ce059803100ea38c420b847f02b2429c8a580731cb61ecc3da87bf1e7220ca8a6c0751c624534247848d1b6e3a7c891c02b224545368ab8d5d229a37ec09f88a91d2a01d40559159892244fc74f51579aba45346fd9155827e454e012846d22a309cc036514da29a3a528a7c27300d1429e0298417006e05643c690a6a29b00c483680b300ea38c43cd87990f9a3b648978fdf1d3e12446db514b80ea38c405980531aba0094236827d14ca02446db815900e61ecc3da87bf0f1a3ce405f81d5008a0bbc1118204a29319b47bb514781b613d28a2c4270d76178c26d9040a28712043f4513b8f8e219a82dc29920b544de0c5818d0649444e2fe8f6ea223131c279503b8b3240ea6aec0751c6235748898db70246444474a848f007a44ec02b87ab0fc644dc8a0c0751c62)) (q (ReplayFast.packedGroup 6 0x121c21a8e9aa63f00ac02c87a51db2334a8d7d1af2016358a8d7c44b19c2338c0cd93350cce19fc73f828b04ca3d2c24287ad0f4a3dcc7c287c31db247cc98482b71142334c03b91af077e4c7a99ac5cb09761eee0508e7f0f6300ac22ac7b119a510d62728037082e1214028850b0b26212422a880d0f7621bc41a8571086a196c7775333897e13ba8a1c50b22854cc63d68f731dc54cb612f805ca243059489052b589124ad20cad32d032a22fa462c47b11894cbe3978f2d07a20eca7b4c6dd0e011a8e35f8f6886631a8c19886c09eb30f1c7ac518d865a1a943a9918ca65b1a9417b42ff8d720bfa778c773067e3bc2995c813069d4ca60a3931aa64f1ce4992c6d90e454c8e075922aa6431c0443888b4a63f00d441552c3890a4b0a765cecb03f14c762e081cca6371c342ac53198dc21c8a100c3350d7a08041814f598dc215a439146b39eb203da01ac033006a1f9a19cc3390d660bfa7acc44f00e51da619f87691eb14c5e339849e9f7305dc09b8fb900ce006c22b8086a62b048c02e5313867a0392988c2210539060e39381830b154c3e3dd8872a61b0e84208530b82560172984c2b5065a0ada983c27924354b760a492dca60b04fc03653038b4e126a980c16f1db2212c92351c18a3e470297fd10701814bf6387869ea5df146424492ee9f53147c0a08fa8a5f7025c7ee52f9864a416c1aa8250a5ef08a412f82b8a0a318a482852f586b2040a92bc02d24ad4bce0168044a5e300f401052ef8b7a162a976c09723b54bae0b7828b25d148de2419236a57308a495c52e99bf60ad2973c09d25cb09e403552dd80464b72971c469013a019a970c5af09354b7e011828100d14b76140806ca5b7049c0d251d38052474a43fc03110fd4b66247803d115e10f40aa84e10ae54b5e18f823ea56b171425a487fa56a21fa96ac49103023f5a969c33705f949c61149270a5a304340d24f2584b63c92967c8530f861972961d2c31ddd4b362da84948a03135c28052cba58a127a964c8310bad419e83380469353135c4d452c78e2e26c2962d10d10991f6e00a87daa5871ee43e18662a58311f4945501d8096407405f52bf84a24af600f8108a38b471424c52bb85e6264a95cc47900564ade24c92b5a2d20122959d09d10fd4ac6085801f04a14abe1458f079e0e01727d5c4011f5505d605b817502094ab619a82fc80cb09e40a18064a55709d479252a99e060172953c491010d4a968e58216a547070c0d888aea54302340db8088a53f165424e529d842a181e2ed8606a3fb11dc8fe529b86b20952456c47f11594a662da924ca0d71194835529788ee1262853c8d10e4523360488295214e01a400a8019119a0222853c29508ae116c2ff90a699af231c01b8cd7107922c601884e5116210c294ac511022a03da949c12d0b32142c8475291825201728bac15522e94a3e2d98496a3e311942228424915b3b9476c8037115a01cc27091f0a51b07741ac8256a51700c421952898dea191a943c5bd09694a160718a46a5071bac39552818256434a0e8c08703a200e401d83f8a4ff12fc93ec0db09e149ee0868ebc9f9f1194222842690cf14fc7e78866a4f3028425d52778172132a93ac6b709bd49ce2da9271a4a6127a937c181115d49b61fd82d2a4d722bc2be89aaa4d304ac8f6d1ed00b9499e223906aa4cb15f45214041807e0102931c46d084d49860c4810aa4bf19fc31c525d838a038a92dc11d10a14966012842ca4af00bc4044f5d9eba015a92ac2f31391494e8b4804ca4a300f4247843ca49f0c7418680e8a49b00ac23c924ba30a011a924c477247d491e23b867309314916015879ca48711ac216524188e648fe2da8496a47b007c105523b86d2263a91cc479092d48de0b68acca46b09dc0345233825e48c6133805ca45f11ac212522d8916021a915c54b24531adc388521b88de0524036507f8cf219d473f437587020e1c1ba8b6c95132a2459f8a8706ce2a2a59fca8906d60dc4598455d88ea157259dc0b3243603e2597c2e7167e41fc59c8379150d2a265448b2f06fa2cea83fcb3f06e60dc45474b9d85e6323a59fc2e905ce2cfc597838b15112e565f48c0f02da2f924bec2e905ce25f2384c70920fd2afe0a383b2957b2af45a38b3906ce2cfa55ecabd16760dcc5984abd86da0dfc5974abb957a2afc27e8aba81a72e5c5ce84fd1729033e06980cf0041489e23c8eeea44b00ac3d88eeea44700ac6115221828e1c342ab497d828e101438683b091730a0c4be48519dae3b6424188b88fa31f44428521f81b2008290ec4ef242d486e3e887ab00b9486635f8302a40f481c6a74e4d84da09ac72652179482290c27e8a489e270a9c1098f12a42b00dc23f8078a427166c24ec47509394846132826104c6350a907ca15142218fc50748bf8d4a22fa906c8131185482e230845900da006412b5209823a0172903c2691a81481623c8498a40700fc21f5201805646928ffc0431f212dee27282f316f543fe87f8ed510f947f6335849aa3f7135c8f751f988ee1fa28fbc679093547d60aa84e10aed45be8b7849aa3e70994336864aa3e305542c351ef8262085c8f6cf030a7947ae7ae8f7aa3d3142c23a880ca3cf00dc219455d8b36125a2abc55708b215728f2c4690126019a8f1c5a7092d45160879144a3c30444132805ca3bf) (q (ReplayFast.packedGroup 6 0x7da8e4d39d05713e5694986ff1f293fc613c8359027a47249058ff100d94e767aa87f8a737147c083537b80a64dea9ccc35907654e5e3d0846282030f540808192a72b0fac15c5393908e1fda9c8c84711154e3e08b812302623772873c01721cd4e3617382eb0419062e01c818aa717144408f853ea7131b2c366803d08854e1e0bb8106a70b04c40978e32a51f11dc94753839d3a12629c0c12b20754dfe23e91c2a6fb11d49bdc5130fd14de60239377800602fa9bac5110a1638329b9c2ed05d204229b8c13b02ee419438d50dd8a5243721e9c25707a6094a9b7c11700ad12762d1849ca6db007c081536b909a4a7a8e5d1cb00ad433e248818101153de67bc90cea65f1b3406d8324a4130ebc07d83b6a33f045c07a509589024252789c32d1e254636241919e9fbf043c7ef50a380a6428a848c0532121227e457889e9f373cec9974cd785624632458c47b11612cfe23f8cd686eb0dd459f4b3b822e2cea2d6c4770b59228633688a08657013c7cd4195865606520c1c5c70305231e23f88c6a37b09b49044e4d84ca39323d1c0950f45468e23291a28f230f648de42e385c61e429b4c46526a13ee60478fb8a64f0f0499351e788fe479a98cc3c726314a3613a928ca443173491051d788de475a856c26f215946d61e391b49f5f12447d752dd88de4b72931c02524c549662369258a20318ec8805219866e48628d4c6b923514d9e06a8f409ed71b347b5536588020b6a9b1c51f027615629b0c3eb056d4d7e1998412a47316d491c535d8cda19829abc50b0ae542fe0aa810a85cb047c17282e1217d4d5678e879f008d4d3e28c85c10aa9004e78e8012a69b11b45324f71804a3dc29a0c2e505be02fa99dc5c909653e3617182df1f194ce6239928aa5a3147c0a0855aa4e305ec938435584e20d541498250a4e3149409c8104a4931efc06051e58b3e139423d8572a1ff16f425c507f84ca40569708f5b26153dfe96292489d4f16d40d247d19c021f442ef4ea5851643fa74dc48d08c539fe082845d010d39860158e5a9c6f11d42ca84969c0311d499c4dbd80564462671c50b0a7d338628f8462904b04fc28f84690916024c8f2806b002e405408445df821e177a21ac0bd1441056e7bf90990f8e1bba0abd34d086a056c0ab8e01104a38dc09b933a904b056c9a7807526824d3421a88251cfe024447b8dbc904b056c9a78075086a19e424c884f1e7201341148e611f8e111c8368e9a82b74d3c23b807482af4d3421a935510963b640ab8e37011e026c6de816f1cfd055e0ab8ea50a224d544258ed9109a3f6c9a6934f00ea10d423685af229e045429e8dbd099a024492c8e7f20fe49c42fe8e6082af4d5442a87e510963b649a6934f00ea10d42368025104a4d5c8a78dbd012239fc83f815725a201b493882771cc1055e9a78075269a10d4048907f1cfe0094412884f1e7221343df8ce119c605740ad81571d4e14649ae810d008e02cc02686ef005e02fc11682290d5a3b829aec7bf1eaa10d4236802500da096c32586f50ab64d6e2669359821e4472412ce371f7e05144128dbca6af4d3c2da8074a6ab4d349a78075086a126424b907f013616d471b534d886a4d5458f85fd086a4d5458f9357269a39fa9abc81108694d56223843514da4d3c03a8e9b04e639fc83f82771cc24d4e114887ea69f10d4012934f1dda39fa9a8c487088a12da9a7c43508963bfc58f934d9cc217b4900c22904c23a86771888f1e721fb46b1c045000a07da21acea1086a358c9008e7f1e961ea479c804d04523bfc7304ea19ac63a8473f8f4b19b6213495c80749d4301d47508e9b1ac64d3402b92b9109e3ce409180471c6e00ac8588dbca69b01d421a8cdb109a19ac902849f1b7a16d404a8e369d43358c7508e7f135a096c13590ad1cc1480605080991c6e48046de4ea18062358c7a587a919b63ce442691a71d423bfc48f8e609dff112c77f44359ac610d42238e9b135a096c1358e61215a099473f49ada0ae016216ac28505a910d621a80751ac626b4730934b84d64d2602c934799b6213495cc4770cd612624d6c9ad00b23d2c12d90ad1cfd26b62fe8027085211ac38b8cdb109a26b44d8863f252d10d66b1844b25723a6c21a8e611dff17f4835443588ca112c23e803104d601643d687a51ee63b6421a84b70cce19fc3248e7f0bda3bfc1148f0b085236f414280151d9110d624584891b7a3a9c21a91191c6d4ae66b1844b08ca121c25b867f234639fc95c82650c32183c8358e6105064d16114896aa573121c21f843b240600f425f8dbd09e24ad495c53438bda10929a0cf39109e48fa99fc03111894cf601887a51dca231299dc825011e36f28c5c5a723154cde04a926ea317085c09884d723154ae6244933708ce4a1a900d0891ac5209671b802525c601d433588251cc222a404d92b91cfd2096011889303ba209413b92e308b6094c04d8075050a41fc90053398b46125a99bce371d4a4cd63d79188a35f11e48b650cb890601ca3ddc489097110d623291af1d4a1eec95a8ea7090610d46b188a9026e00ac700816d21961f4a21ad1af1d4a11943dd92b51d4e142c2418051266a19fc73f8435096a121c74d84171d2a3bfa21ad335235e3a9423287bb256a3a9c2858591086a3a6c8d184cd23dd4cd623287bb256a3a9c8d78ea5096e) (ReplayFast.packedGroup 6 0xa5432982230c4e40740f98a628ca7096c4fb82d303de0e7c514461d84e2284230dcc05180201d4092826905e6184c333867d1ae251e42db83e70df6208c40e883d11ae40cc9bf875b09f6031a309c2f304d200c420b842f253628844748a290cd20a5450c8653144e184c960861d0c36289441a883d13d228ac0f583310c7e206c3c98225045622cc1c980b1077a202294dc3050d7a0ce418282fd066a18c4345830f0c193f861ac929b04a2117c7f054c98cfa0b5aa63cffb06920e42765c26b262a1ea4819812305e652a4063800d099a3b2c8ccc5ed245d461623e85b5230916e62dc9198a98b19ac0239169252d530e23e84e5267e1c7c41c886f0ae153062928189020952fe20b850b101f203c99f54bd8df2515a9d8d4792762193a543c9c525a62a1aa5dc35902a552e609994b78dfe150a80cc51f02824062a5ac50b1161436e836826b21b551861379460a967336c426855c8fe31fc432452419ef6336c4269240a96304c485994af9e064742a56c47d0e3e1674272857690e7047491847d58faa21ca9f2c83727c952ae34a8712a9530494a53c2f3017d529606a84f4a9471004a2454a185e607e28f5c5b523d53b2e09782f31d960172a4fc88d285d062e248818a97d72fac5f483248aeb1f3443585749bfb045c6fe5449852a51220e4c177039152760a6895ca33f02cc8cf549b8e1a410297ec70725f94ea60a093a8a1cf09c41294a8f86fe2a3a7e4c45d08ae2aac7e48558846308c4873549981be0422a4bc0af24e14a562429066846308dc1188324915705644559294966707c4599549581720422a23c21d043e0c9295fc359075940661ac92be957f0d64085470f8a3e051c1ac8abf02121c1c387801f0172406412b4f53891216f4a234ef19ea63bc40e9549383d61e2aa48c15d1b052f46272859d0e3e2f42a47c4610ab552362419066a0d316f4834536588fe120c74c4f4581424d9216ad2050cce3d1416a88c0a3b31214289816d23b14a3ea35888d251d0f561ea81968c6f1b2c3638636a9170b9c175820485b7100c16d51c182824702a44cedd0ca6479a95ec3592536094423092bca90f179423150ff88ce43faa42c59109753ee61738fb8a90719f4a3e4f31822206947988056a9030a5446a547fa58a3802a3ec40305a551ee33e840305ad51e637d83e707253f2e33a8fcaa8ef05dc08541c982720722a3ac2e905d60962a39c50902150b6e11c867d05b551c60a39454a8df510403a546d84460b42a35c6fb287951a6a0387c328cf214c95c5465812a518e14a90cea8c302543d18401052a0b42a2fc6f9287951767808540a5871c7c961545b8c124402a2cc23105220b42a2bc6690c8d51562e584670ab1514e0978074a0cf00ac83354518a1614eaa27c26b04da36729d1d3a32571513617382e90759512e22e8459096d512613882d0a88f146445654458cd25102a21c5c50975510637d8f9ca87f11cc24a543d8cd2192aa12c401284950ee36386c90f0d50e623c9382a86f05ec09c83591ff550d60e980d1039d50ce34080a1285150c6335864aa85f19ac32454218f0e18dc38e9420a85b4374085542b82f64fe2a14c5cf0975509e22b8586a84b09c416b5423822e360aa10c6010cc9507e01e843ca09f1be4827541d948e251c2588a42a8371b0c362865ca083147c0a08558a027119c2e49012930309644c09040a27b119c2de913ca177045ca0090baa83300a40235417a53a4c9c32f4ce38b32338aa0ac2851e15504e0598df0a73704ec9cd54118276147c9c3540f82621be47c7540d88f64deaa05d08511a90406080802083bf077c01053618cee4d82a04c51f0215501e23b86608a2f02d40598516a80b1804330540382ee4fe27dcc333064939fe73f8fb8a80312049bd53ff823603029fec491030202329fdc5cd0d054fe6946835927ef04e42308106a7eb3e4c3274e7f802a005c0478177026e39fa8b5c5a72792459e335847722d523168b388c4a7e71b343648588a7e3098c37f864ea7df203444c53ed82ee3ea229fc6ff024214fa9f5c4e11f014fa63b18f26a7cf05dc84953e5909e484a9f1c3b704860ec29f0c59b13694f7e08982f320114f763168fa0a7b71bfc42f53d9824a03029ebc47d0fd14f5623e880c9f0f26844df83d10e5d210e237813f0a3e01b47c3855a8a2f145c4215185a30a41b27c3c25b1f0d4f4e0ef85eaa7a3180421f53c980a64f226aec5191ab94f3e1118fa1804609dc7d053cd8b7e154a9e5c05326f90be60ee827505f208329e4c51123f14f1e1e783a108194f161bf8194a7870b9c175820aa78316bc74753bf83fe0cd41d282fc9f6f12647db82b495c3043429e42a385560a8c57053bd81a20c92821c2632085457e3e1915ea777022422f849100420964042810181ae04029dcc5a31f1542e60aa90b8a76f007c10253b583123ea29c4c48f271141861319060a0cb12440c490650215229e08788a6a75b14449d653b3908e197242fc1a910be150a8cac66d23294ec641188949ac73ce46b153afa392193a9d6c1150a794eae00d846f027e1c6c03d8066a753034405b871aa74f11bc982520b83ba482a9d2c25100fa00829d1d1f91095083e119820ea74302dc085539f91a64c9a9cec1250351482e1ac827504a140b62ef810f2059431e0298513218e177a005c7ed0016))))) (q (q (q (ReplayFast.packedGroup 6 0x135c32a867d07ee063446a8603052e0c9474f86d5068e1c9431c86bd0d3d06361fb867d031a160c75f8e9e8cab35b46b885d90df2294493a8a5e880f35b40098d65091e00f4223941f0eb613846b78481103a06949ab88450fb907b60098d65091e00f4223941f0eb610fc304860b1806301c235840709da13ac07181ed1ae219f42df865483db123c01e8447087e507c334948102aa06242be81a51a52296c3ef80b30c1e1efc0f680c0880f004c6b2848f007a111ca0f875b09c2300c6038d6f0902038c3c3881d034a1f7c3ee87cd108a177c2bb8d290e3a520433e846b007a123c223843f0c16507c0c3908501b63afc36a840709e245641a387810d1a009c3868304903b0554a4047879ade35c42eb86d10e3e29823adc75b0b5635b23adc591088e10fc304860b1806301c235859f1ade13b427585b71ae219f432ac3f70e121a7c373875a88a305cc1f68451105914be29780e30caa1244009881d1ef61eac3f18123034a05543c3481d89220a7c3c385b719ce048c7bd87a920664d043d587e30f4a3b5c0aa81890346380c05980f5017e0eec43b8327104e495c895465580263dec3d58f010fc61e9476b8123009e0a7c7f98eab0bbe40dc2cf91d11ff2380c75486550cfa207447889d714b61fa40a0854f0ada01d45348a6b06da2224519481d82463dec3d58eab0fc63fe481b83bf0f4a167c8dd8ff319ce1ea4819934110ae3ce4027912b009a4de40018007005e1fa4507856b2952335c2824787a25600a445146559d56167c75685d707ce27540a080748a5f3dec3d587e30246123c01e852f0902195446b80e3089e00f42478447087e182ca0f8f7b0f561f8c3d490331e72048c3c385b701c62074773867d13ae054c0a68403031228e40cf89e28f0f16dc3c3867d1d7119560918f7b0f561f8c2978481089e00f424786670cd2195446b80e3007a123c223843f0c16507c7bd87ab0fc61ea48198f3902461e1c40e88a30b0606240a689dc903b164428c8feb018e030417780af000602cc0228a2b0446295445147878b22123c223803d19f23ae43c38e0d112e05540cf88af011a0b0451a4787807a123c223843f0c161e1a297c03d091e111c21f860102463dec3d4903326821eac3f18f390f4a1eb43e1804f225601343778007005e00b426687e901c6251c40e852f0cc2291c142860f059610aa40ec947053e06940aa808d050a0aec3328a070d8609ac507452f8cd2199c091844701c6273c01e848f087e182ca0f93891ef61eb43e185910a5e289c2768feb1d6e0534679881c9fd713347f54a27899a00f42478447087e289c75a8feb89fe48bc3088a489dcf16ac75b4e9f864a1b5431c8781068e17f42fd8705060920761fb8189103a023430186d5050a508252ac155031206340d18c5f265e0f7c36a83469457383c0c4810b07ae162a309c5fd0c25289e7bd87ab0fc6048c01e848f0b3e235a3c3c787030a228a3c3c03d091e4e241fb881d0daa1b8c3c3829707ba2352512c125021e356c4e28d26943307c40f7942e941f06a40d2832d077e1fca4ffcd29138b0a54474c2712031235e0d281551145208e0aa9036903b42141928297011920261b381a28f273c0c2a146db9eb64a5a329d1e926d5187601892b28027058c009461b83120232309c02708d610a22ffc525031245922d6c5af25490b6e13d82da802742b400983fb1c36443c6a345178bda4a22009c3fb002513662d6888d28bd0fee01894c486074f9499f4013802634e4018826b060639047cb90b28607004c0718d390bfe184c72286690ca613641388a1106061884503430389ba186c507862d0c52279c50981f114020c0c1fd8a050eaa1d2c506854b14291366334861b09b2188430e44d9882e00c4334861b0a5a013c6408c7d08fa09c45088a09141e18b431484d90bde279c50981eb09f6470c41a8f5527aa1e34a1e86db0a2d194e2af84e50e3e16742eb8a610da2295230dc271140d184e23584170e1a100c33e861309ba136c30d841d04e2483a30dcc8318fe10bc5258a470c7e29142fa875b09de390c2728a408c271c349688ddb2176390c302c519279917fe0718d39190231f403a94530c26511433e8e4488571094215845b0bfd180e04682bd010d15d60ae85df0a2615d2178c12505e609a437d93b08027038c009910f0c3635b42d584d7024e038c329825b052a0bc433e85d91ae2294437c80eb2452297a178cd6d0b56135c6028c0105e217646b8866914b50bc6093803108fa520c111804b0f361e643cf8fdb0f7e3b943f1853d0a860304063928b034a06a4287850d0dfa02c417886050c060efc77346539ada194c33e85d91ae2275450686f90756297a329cd6d09ae0a5413889ff141228445038a0d0cae10742ec8a170ec2483a0f6c4cd245d004e07190db0c36004c0878d29276a079e89f8d6e802700c420b86530cfa35c42db801304b60a5480c8d2900a602cc0f381ed03de1e347f541e7817e40743de81e70f15004e33e87931a52014c0598271140e18b431089e7141e07c40f58013017d1e4e0a089c513aa0b2c96446539806301c235803108fa194c3348d710e1a100c3c98d6f092214642df870920461d6a3c9c4170b3e139499f90c7107234a442c8e9f25a11d6e841846b0b7e154c3c284db0e4a1a7a329ca4713ae050469480b30c3a) (ReplayFast.packedGroup 6 0x410a105c2e905ce2b4c78d806112dd07e663b82d5053e295424981f918da082c63d803d069f02ac806420b84c619e401282eb05d20b9c8b191a70bda21344298b1f04163d547c282230c5a192c15c837f06da2dc20fcca5505aa19e42dc82d518ee097433c829f062a0c2c20686750c96223c3f686970d1e0ba4173880d190e1c6455e89dd11520434179834f001a07e24eec2e700c20bcc0998a96901b264462a80b302320d3a33ac2d50cf2097423682e905ce1bd437f86fb157a321c646899118aa014c40680611aba322c4ee86491116223c9be87ed002207e41bf838b0ce9277616a86790b722952406c99118aa0b5433c8a5511520434059834f0b73277401e935318f50d3e179825d004a11b4324888f20661fb41148a5685ab0d3c40682d50cd616e252ac0251f2116e694c85b917ca0bac1768fd5109e3ce40129419004116e623b8a3300b2336c426849300aa0294185831901c219ac2dc89510cfa313a519c2eb05ce096c1358c23004e08147c8822308ee19ac01492b6945f0ba4176940894573e9c0854a2784fe053a455c8ab109646ba455ced91dae22aa512c15505d20bb45f28be902ca042c2928c0e81bf0c5418c82e905da040c06f9372941f0ba41768c651fee340a16ac2d5004a3e444ffc0292989278e1798a2093bb00947c88317063217b458f8447008526e637f92ba932f0bac1738fe485ab0d3c17582e705aa31b401385fd0472082a16acbed101a307424980a5069e427c16a825b26910b5623c87a50f52336c76c8f39109a0b52406c34f101a265a4cec10d0262045c64388d718a9265e0b18493133a00f44cb499d97da0bac1768021004e4d2c6364997802631ea406c34f132e058c1a740f381e620324cbc49303190d3e1a78cbf18e6265ca3f8bf2932f0bac1768025004200a4023879b0f323ce43e68ed9109e177c88c8e3718b630a49d58cba932304fc46b434f98e60d3c65d8991196211cc018909d22d926464c8803d18524a646394991869e32ec7c8802523162fca478c52520c920b60aa8ff68ceb2a841b98a98869f0c2c1a785bf0d1e1b5c6638315082620b46398697063203a44788cad0cea25144a9873f0e56255a478c2e905ce0f9c8178a2f14760dc42a789cc8ceb124c056834f18e60c2c18c80e90b7e331c18a841305d20b9c0a488f10762513462d854b00be19d408789d724c6188492148a38282235a417c029004120b6416834f0b22124c17582ed015602b40128021005200f46588473249520b6185831905ce278a1a7cc73105a228c1a785b5105d258e3558f68905f2fcc639882f021a0f7c50e8f7a905f258c09581111976235c62d434f98e6228c5f9882d05d20b9c4ee899d105e32ec2d7812b132e26444b183bb069e26dc4dc8877104e204c4ff834a93731a5c34787330e210d3e173899105d2265c1dd8bf318e632ec09589630d2e0c541a789b910ed0d3e36e882710260d3c4ffc0ed029920be639882d11462fcc4ee899d195a0ba4173852d0b6a265c4c889ff0dba1aac507882f10ed283e34b831513731ccc39c872b137127fe4db870d198e44344268fca933b16d44ce49dd98e6228c5f9882d05d20b9c09489dd132a263c1b7837300ba1eb47b9943093bb31cc41685b505d20b9c4cb83671321228e416830b06320ba445180e11285228e41683150616228c2068cad06320b9c4ee89e381c225024eec36f173a0d9c13b897a914720b4639830b0632228c0a488d718b603840878936914731cc65d85af105a0c2c18c80e1129920b6639849306160bac18c82e905da20b465d85af114602ac070812713aa009403093a491e3149409e93729147124c056482d892602b463985b5105a0c54185814908de235c45185190ab21c3420982792899228e62d8c73021e228a46bc51f26e5228e65f8c73062a0c6462d819302ba29d2416cc730b6a20b244bc061140120b665683150616103424982e905ce225c5ba8b8b06e20dbc54f882d1685225e17482e7112e2dbc1be837b153620b459e489785ce0d9c1b58369166a2a54416c0610159207617482e7103a20b45c98367171120b617482e706da0dfc5b7481d85d20b9c5ba8b8b06e62e923c3c06102a51ab608886ac8eb709b49a440018002001c8fc4219865a089410c47058fba0692356ced72802003c8974655825a52da15dc2bb11a90c9638283248a5f0624a4043258f121e1436a87270649101e20388ae83db09b4a35418d83da063423b80131efe16d4a628497000600bc016884d109e21547aa87bf1e721f94026852f1ace180e093905c8a5f0a7c51285b517f22ff405f8a19141d145e2238612880f0b1446a42979486291c33e85d683db06340f680e3091e19ac223941f0b6a0a5c93288af11aa0b1416089e3033a28e214bc4770cd647f442987c3283621543f2884f1e7221343df8f55268206940d48155077e22bc46a82c50576011c377804d26f22844017802d065a1ab450c837b1dc107b60c6803d091e19ac223941f087e18042da91fd03da2134429810d1eaa1f0ca03828511aa036c07184f1098a12fc14b85d314850a5e235855b0a2e48ba0f6c66b23fa214c42a87e50f86069485c9406831b14bc0c68127024a043c6b689ff00e9063629780131aca123c01e8447283e1d6c21f86090c16300c60381ed1ada101c27684eb01c6)) (q (ReplayFast.packedGroup 6 0x3584049848b08ce22a422584b50a9a498a412c03f1bfe066c02a814b021e066c0718937013239f48f087a91e7241b474c8445139d00fe01f8e9919ba36ec4128d611dfe436c72f4cdd88964a2471a803f1d3200c466e80e3008e1e6476c8ee5202652240ab85b7283933762258eff1cbe00fc74c9289091636ec071906d21b6251c3cc8d61013e3b640b78e7c807f4a24964813f088a119c28f848708c600fc928843d002a3f3c2a684bd096619fc051403f99ba005401f91571f9d33767b584670a3e121c23192c9027e11146b0810d19be337421f85e525ca042c37892bb0d3e13742fd91f0a577337466f86f12576009c72f84bf259a47c42e485ed02ae09ac3348f76a5cb4a2471a92c9027e35842228467090e04340aa80db09e245640138e5f259a16440d287df19b609ac02e52cd897e121c23391a309654b2666e8cdf25124b0238dc4670a3e121c2318e2f02121bc438d4e2f890e4b1400d80b909e210f238dc487258a119c28f84630e360f5421f85e51c5e155425f87a09c5f119c2e48e2e87ab006c01e83d48e374b14928843d00360f561ea871a9c5f147c71752c5807e02dc21e80db0e354b06233851f090e118c22292b30b924adc37892bb002e005438d843d01b638be86684f11c5e156a95dc44508ce10a47e786bb0bc645ca95bc51f020e042400b801b01ae4562901c43b24064332959c44508ce121c23185590aaa12f425986b70dce136c34f87130bca178c3408b9325372c7c05152898a3e119c66f8cdd0b9604ec2aa817509b613c49448487088a46e421d85e50f414a269448dbb26ca4a6c0508e7d254b0a2c912529ba51236ec9b2813b0a3e172c0ba906702aa1d460e58751039d4a26245809726e14a1e33d9428a4cb19b46ac5247826a48c2914c1311e0d489e1ed872aa41f1a74279520587b20a725d2c7350e7a2e928ddc3190d3a13c28d7d2e91ddd469e09380fea34b085c09894aea33b09e47b8516d8a16166c8fd5165822e3d72462c8c5092d406e80d85dea2c73e94427512f8bda4962886c5b52495435601594c4a197025400950c79dca3b64a44508582a63fea74dc5251d3541963d9816e82b7135c0ad504384f229b2817c14925c94066248818911e2090c0454feb8cda41827f2d04501153eee24492869f4f05ec8494a998312162a549c67925c22a464268f5520c12a26132930b0f5a3dcc4904757812e49ba3a8c33d01cd1d0e02e87ad1ee61932271c6b109c51d063a593c486eb2a241ba874115220da4549474186f60dbc54c473b8e761d045d1874317b51d063a0875717611cee3a987510e762e9a692cd5f02363492773c31f061e039a770c08907b2021a753c6e106993a7e15583ec9d3b047c02b4dfb82b2419a6aec4c701b202ea673c023233912e624584b898f700ac8654a338d621b5a417c82f14664d22417d34b0cd60bac17482ed08f24814426884b19b63b644179223234a01cc142815528ea0944230825b04e2042c02e8c93023a315a417c82f050a2ff617582e904de0942417c027240a212c76c847905d60bb44178eee97f3009c11c8996972700f4247843e9717045c26842d58a4a0ba417682d4971300a414293fc96e30bac17692f0967b04ec46b4b35a4ae209a4b5c2e905ce09fc4b54a9b822e435254ac2f30166295a4b5c40107590b560bd810a843b096c14a825080f70b5403d82651d3a491c16a407b85aa2a5403d867915360a1459a821d17e208a415a887f0fee2fec423803d091e111c9e89406843b124c16a807b053e19e4056896b15360a145f68275043a2fdc4298f85208525ae59a82eb05ce25fc59e896b17e22dbe013820c92d70a7c18b830b03ca08a411f896a967b17f4311934517e12cd617582e704b609845f88027153f17f41064a9b80f60b5433c829f09262a5405691b30c3a2fea10ec07b05aa2a5418a830b0d260c641768027043a469c01e8bfa952b01ec16a8a9515360a2c5f24a9b85aa2a6c60e8265153e213466d805d23c2043406f8c18953f0b5454d86791faa307254dca9505160b5254ac2d5053e07e412d8679152a2a6ca1c8c1c953716d454d931705a92a6e9628a9585aa19e403d8bed17ca11e451280771db2212c9664a2597ca05645124a7186fa2b8a4eec27703f1082e034845b1f7501ee24982d5053e082c03d498f827a037a406c10f1d4d19d633c887e841709e44ee41f9862e0c5417582e9053a0942079c2e905ce263c4ca8373134901ee16a81f9053e0c54185840d0cea203416a8461053e124c4ee8277048a0b541f1825b06160c5c14f823f0416124c03d80ab130e0a2c1148c2280f719e41f18a55053e124c34d831705d20b9c01e860d00f6261c4c789951342267c1b986830cb626943af89a680f70f8c12d830b062e0a7c11f820b14aa00f454a841708ee0ba4176807b00c2042c1148c57234e014c089884d153203cc5384a9584523252406c2d514aa0a7c249867913ba096c13b880c93bb295417582e914da094403e80aa901b0b54649880d04520a2c43f8c2f007a333233ac2d503f20a7c18a830b081a295417582e91f76095c12c825b050a19d433c880d99260b540148229056a3d5c3fd467585d60ba412c828504ae096c7dd8a5500520a7c18b830b07c608fc10582290cf2410c3fb8f851db2214c8d38c95007a489c61145b99bf6) (q (ReplayFast.packedGroup 6 0x4d4a788c15b1e2235640128fa51d1a111404e93791d0e425c6fb80311d2202cc02392b789ae1e6c3df93fe9f4b3c446ac846d02b63e94454808f1b66111c972802b08f223dc8338e871d221e640aa913f1dca3a4c21885c11ec213842c48f27063a0c341e881cd81ce07327d2c15b021a05144058e909e233e94716c15b006244fc82b879d1d264dbc7888df682b7056c716844b1d19056e0ad9116a2b3050488a4abf82aa2afa85ac279029d41762258fba9c5b056c71680e3230a251c7d2c4471d0d3b2e85a80c088a317b41ead49f23f9056e71683d51d1a02b42da84511d22049c0ad44518b6a11441fd8e8688a300942239263163e13342f68450894f049c405445188da47f44268f550f7e50bc9ac825b260a37da1eac44b1c5a0f5474884511b66028c9318b1f0d76137c26181271c5e135c8ae8df711ee129c3cd87bf018d38be7d28860894f448c74985250b56150c29e844f11ee1e643cf8ed90fc62b34846815506fe507c08244518b56135c093806f0126356410b91a523f61ea43d5851120661f8c780905d018e423496d854301620dfc19383bf08a10f5671784a708ca38b401280931b663b2c21384cd22ba37dc09f914d1d2644fc7438487258a4adc1ea91589d9700ac22280471d0e1e6489f8f531d2538be2538e2d1ab2048c7178e57004e028c7658465281a109c2a6942981c6273a8a6c5bd20d712242594e2f9ab2129c71680a31c5e3b2e222910f1d0d38be7bd87ab0fc6048c232940d1d9616442de8157034a3a4c86d903d02aa3a1c6fb851f028238bc08244a788ca38b433384af0962129c58f906b2851129e25884af094e199c232914d20f2498c01394299ab250a472b514d998e332c26d84dd0bea2a9c841914ca853048c1358ecb262a3e3c0ab8f770f521bd42f69033208210949ad8df6a84302cc08c80c0886b10d44e7541f827a055aa0cc46925693c46136826b02ae50ac72b4529883607643c544158a52149c55343f38986130408441d785e602cc029886510ba21843f788211dae1e2c819839107261f4c0eb8a57078a0cb41f9816908292db673c8aa696731ea4598cf3920661bba3a0c6950a42489c2c5438d8b0e16242919226870f1d04598838d070e2de2598c741168e0e2c598474187020e141be8b3887eb07c43a04335866a0bfa1f8c6c5065a08547884389878a3ca2183c3f5060e0fc21bbc38906ee2db2a06c48b0965501e05180a70b9612ca9f2c2290ce62c325b9cf37117d0da61b4838306f62dca700ce0122e244629eaca6d028a02aa9e6c03d23664ff4056537388d24dca5d2c73f1749258e1b98962a78f066c00953c584de51629dcc41728194ed60d793c6a757066c9dc48a1890a22828dbc5c1236d25ae0a1896a933b048c4ce4997804e265a753c3c71d4d3eee2338fbaa1ff122487f5111802a4eaa3c8c0d10f21036606c911098ff01ec63f52cf89024b3a3d0c4610f414ec62af85a50e3e2e9c394851d274b1bac2315379826e4b8a9b9c48701262e4c30784b6a6d7112c03a4ecd8452440c76687a9000a3d5a104c209060208328f6c5ab23d94d96834803e918f3b947a988c7007d4d7633f9368a6a7135c9a2913b27fd4d162d3903ea683043440552f1909a478a974c177012a22ba972c5a7249946de28c91b6a59b166c01f48c588f600c42cd88c4a593164c28052af8906014476c87e9000e4462751c66b280d3a66240935c9cbf105c9eb449b893613348024dbb82b229d26b0c145112500fe7518d611b76397c01f82231cfb17f47d0403f807e01d423b866b1c6b494c24c4dbba55e36ec01f8e991d4635840488e7d011e38d403a866b257708a493952af805600fca628074a513458c24c4ea3807e01d474c80551d46099473e928921aa36ea944c03f012a063471a4ea3807e01d43358ea29d3300fc03a8e991cfa4ae44268cdb251242b472f52899d3239f484f92889d3300fc03a86731d3235841328ea3807e01d423b93829d3300fc03a8ea30452397c7e384471d3219e430e4ea39d4638d401f80750b6a01348cbcf39109e4c5a751c8a9021a00fc03a90971d46202e2d3815a8d33202c771403fa32e4b249578d6108ca1a64130844b2576222c44888951db23c04400803f02ae19ec25b809302de36ea01fd2af1ac2498c266803f1d46119437c92cd096a22a42c8810d0a854b369578d610d3202740498e351b760a2c9b052c9a55e358434c848b090e36ec74c82110f663d5495dc69908963bfc58f8e5f05eb17b417a52af8d323bfc8718e5e936f0fac0ab46999cfa26dc04f8d61007e3a8c34c8e3523121ea479c809911ee36ea944c8111ac126de4db91979dfe397a4dbc8111ac209ac01f8ea30d3238d4095805d0f4a3b9476c89b70d0211949b48e99089612dc2458dbb291226ba4dbc6991c6a00fc75181570e2e16c437c85d5136d1a6634c8d611bff00947764699814237fc245867f08ca112c25b468b8d321a2c26f506584d619a4a074dff807e3a8c4998dba807f209471a9197014239f404b8dbb007e37fc04e8d61171641928f0c487088a3f728cbd1971b76209471a85cb007e37fc2258eff212e12ec72f8d610cce19fc08b8e7d1c9a08a49575197904a38d48abc5cb08ce411e22592ec99bf13348cb4515890a1452412c03f1bfe20948a28dba99bb411c3db4825904a) (ReplayFast.packedGroup 6 0x3e4c3244b6388c2163c7b683db0b861caa251c36300ea11942518d4f06c601d42458b63025646242d587ab1e0240fa5b1c1670a1214446f6818911e2415404544a382ce14b40cd88a914da40640a7436382ce0d8c9a088a886c7462c6a7416786c6128c03a8d4f02ce3c42251c3631a9e059c73d84a30336462409580a30f521eac24588570fc63c045b18e77088a494427085ab211a135c9c085430a0600fc3a5815716db170c3ff4b6386c6353c0b38e7b2502128a54dc5a90df24e2a251ce23012e36a401583631a9e059c86b8e7a86c70d8c03a84a31cee11cc0b38e7b23c600c484e44a386c601d42518b1f0bda498c26681671cf62a6c01f8ae18b2a142c1ea91fd04b621347b88fdb15c12a6e2518b1f02ce39ec931836300ea2d8c2368a9a96c712fc92892e51b512a6e2468caf195a2db2406d49f25710d8e0498da9090a0d8c73b809d012636a42518b1f24c611b4711848700561aec0b38e7b01c6137c07591a7097e1c6401f843b0c1e12cc2e181570dcb1be43348a6886c7024c6d4809d1c46128c93184cd02ce39ec2d58b3f1bf600fc6f684890a4a41b43cc879f115a21642e1850701c603ac0ab8363283a1d1c52544a382ce39ec3728da90056203403a809d094612b42228e231cee3b6c23f803f1bf637b429288ad214120363728da902ce4b9473d46e5811e024c7118075088e461473b416782ce20322f1d13f007d059e2f1803f02ce353c01286e500ea11bc2cd8fd90bda0f5412d8f71260a05146f687d11c45178e2f1880d9cee1b941fd80748bc7059c6a78fd902ce353c372807515362d8c26d851908de32bc65684dd091a118c87b85e31c461e8434f85b5027e1bac8fe8ded0b1621540aa87e510192a6e0b38d4f0dca01d454d854d16c7111c9314a9b8b223dc412d88c7a3fa21347aa8fff285d1c6e37a94308dcb059c6a7809d012636a47118caf195a3a3401f913f224636f473b810d0f66111438d87cd16c5059e79781671b5200ac3728e77118e4282372cf2f00aa059c05185cb1b52119c6578cad090e1b9401f89e51bda147c09d918f08c6136c87f46e59e5e119c0b38055088a121ca0380a31b5200ac3728a9b1bd91b9628c85cb08ce04ec8c7817b1d36515426e92ef0dca1d7c38941679e5e119c02a8caf195a025c2458e2302ce00fc28c85bd08c63a1c73b84452566052c0c492ef11aa1bac809922682cf059c88dd13f1ced059e7978097088a4944270816699af167c0718a43139e50742e4854f02ae1044525874d1469059e71181231ef644ac3d487ab00063ce481988570fc602fc02680e30b3e40dc7fc941d0a0a059c66b4f2f80aa3cba88cd2411ced43de2e0851908be178c3d0869f035a1bac2c54f2f88d6353c03a8caf195a02b40538f2f0a3212448dc911921ee37b288cc5c10a32124409d8fa7017243fe81187a0a1ef4d1c9b74f2f807e166c6a78f2f007e11d47ae81171bda4f9c87b8f6b24a239da87bc42f0926015405388c520ae015c01f936f021a14647c081811bda03640825059a2fa4592797c03f088e3cba7a9c03f08ea3d4c247937123d6388a7a9c03f1e5f231473b4f11a31639ea76dcedb088a39da76dd33f09ca20e442c92c89dab0594a464e939db64462746ce8d1d233a1c73b4e8d8b7a00940cd8519195e32b47e784452566133458f9373027e36a48ae8dec9d0f00c48878d4f20ba024c6d48b699ea6428244fc5bd0a32025c0c090ff219e4bbc44f91b122792d8e2ef8dec943b46240958a1c866b2d8c5b4874516d507fe0ff8334841709dc1054e578dd61ca20fdc2f303f538b69b98b1e9bef22bc82c80869b67112c58f4ccb9eaa1932664d45d1121331e23d94be9157122c23144a1894218e431782350c1910e6243846286373dac010843901ba13d2186c31b061a08fa3a0c47911550e3624485c50302025c0c5808b071a1d042794cc599b6213424fc5a7093d1ad608a903c8bcb025c8e641bfa3f2459a0adc8131d4d019e0ad80671d2206fc2f2900b1ab117960338e910d6a136c0ad81bf1e2211ac2e592ed1b66331c6658cc51d2644fc4f28e871bee121c28f813b02ea46e43d084f10bca10ea662c15b037e3c440338e9108d6172c9768db30d6a13340158519229a199c77f8e5704d601647ce87ad0f521bd47b98f39206651543248045021a446a35ac15b037e3c440338e9108d6172c9768db324c648bc8c78d591bee279474984890a3244f435a86e71e5d279687b8ed5246d06fe74681bf13ca35647168e8700ce3a44788815b24a2123c01e8cc50b8214640c0858b1f5e4a0c8dc4cc582b63a4c7b584750b364f9c7ae81171bed27960338e9102b61b4c0dfd0d51b65019e0ad81bf1d1a4b946d9918b1ab200942368e7f011e019c6fb8715821a3e920dfcf1102b611944f28e87037e356409881db1b66025c95a8e9303af4cfc87991d0837f27947438031082e14b4788815b004a498c58f81d725c603ac35d8143037e1c540ab86ff14952796232852d1e22056c2438cc51ab200949318b1f013a4b8c9bc80eb0d764dcc25a92b5028606fc0d88df70e2a36cc749815702da1bfc4f24cc582b633143ab89331b6533168d28e9283af056c23292ed1b66066c6648cc5004a498c04e806925c64de4266825b021a050c6fb81570a223bfc37f8e5703ae15027d2c0b30a22)))) (q (q (ReplayFast.packedGroup 6 0x1d44be83b119e61d7c3b7864b1116178c19386590d532be457a8b732359196619383bb07de20ac41388b71e9a22fc486890f1656450c98c45e385d20b9c47f890115c62bac5779143065e46b47a793188b070ba4173858306d629c22c1c2e905ce29e41b38a7a8aff1a5c347810d0b0601d45908719028a15fa2c1c10d028615fe7c78c028a6f056c63f83e300ea0f7c34182e905ce15fc1d8870d0eea33cc2d5812714fd14c60ad83df0d060ba417386f51fb201d41d885310a6e15fe2c181490afd160e347830b0d3a0c6467980e509be135c4f8457f86160c642f145378d1e1a744be81431ece33cc60184d729622c5c2e38cf88a63056c2988697062a1a0c2c883df0dea1e0c39886a91fb201d41ef82e905ce1bd41d885910f0604341768b150afe160c0858c5f016619644be814319e6300c29b92ff21651966185831918fe03940cf89de8a631a0c31487650c2e1aa41ef82e905ce1bd47ec8075076229f44be814319e6300c2988537009e42cc4858b19163a1e9432c87e894fb0c2c18c80e513dd1aa61ef82e905ce1bd47ec807507621a3c185869d06323d9c63f85ab19e605242f1c0e5015a24ea0adc6831eb2056c314877b15f5056e53e80750e661a3c34e82e905ce178c5728af116061b7445f88b3116a21c44b1852d02b62c1c3b58aff0d52137c57e45e38e660ba417384050eda1df463f8a85159e2b8c5738aeb15de0e8436e86a10bc629e2542c2e90d562a1456c8af516462cac1d086dd1502178e29c85e30e012a1635588bf116622d47a68871150a2b4457c8af307421b6453d85390e012a164b18127150a0e8456e8adb15a92a1653f8a8515b716641e3932494fb01d439982e905ce406453e84050eda1ddc63f8b2d15ee2bb456d8b290dc20f1c1d088bf150622cc087932a94fb406403a873305d20b9c5698ae515e22c14581870d07561d7c45f8cf314fa2c1c459811b0dc20f1c9954f598d06400c7ac90198ef61dbc5824f598d06400c1b286970d1e0ba41738ab31e362c1458187750e322bfc2a884ff15f92ace1b28733062a0c2c17482e70eda1ddc3be840d165a2bdc5768b29164a0dc445f8a83116606bc7a68f591565400e1b2831506163ffc20682e905ce400c571837914f206f44f4500386e60e2c53d81bd13d53ffe17482e715ca0dcc5784b2185d20b9c5908fd985d20b9c1b6837f15c53e2e1f283eb18ed264e03386970d1e0c5418582e905ce103c3898cad0df6264c0794f53828622a279ec6fb07ca2c1279ac0232785266e4cb8c229327264c1b3899a9e63313c61783e501e537f67158dfd1c513cbe08b8df49d234e3c7488d2b021e34ea788c2651aed356637c8d588d231a4426f4edb9db21ef26ddc1151b753a460938f34843f11e494441e1a1fa078410f82509d1b09941308d489cf7147c28d80ba9cef04c410b9107018d388e00f82589bfb16642ca8e269bdb147c2a94da991964c626a7c59b1f153496099807499af115c22c858a995f0f3c0c94aa9955232bc0988dfc995f2aa46924b27802634da3bfc45b291d128624384a084df09bc80146c98d8e1b243bf4ab18b1215bc01f4aad82a650240a54aa9825e046479e4a778e6a2c9a53ad499020529ce0f0803b277521f613686ff0e8515be43e8a73155215bc5584a738ad2159c556487d94ea29cc2b28a768e0b00ec91645e3a41a3a9a1b1c34125ae163219ec4d727fd059e0b383631c460cf401f85e3212e22a473d810d026e37b405984d701821ef476b8ee50fa621f499f81551b5222bc73b45e39a9e178c03a833d007e11d46578e7b02ce166c9268f5d0e0a36a22f1c3631c46059c6578e7b23c239dc19e85e2995f353c19e91a5007d0cf61b18e2302ce32bc03a8cd71b5200ac23c92e5008e419c73d879b02aa170466d90971a9e4dbc02b8ded021a3e9c0e581cf067a3c8a66bccaf00ea0d8c711816724de45ec73b8477003600a41b18e2302ce335c73d909727ce353c82c8dec99af0d8c71181672316353c4548e7f021a3e946f64caf86c6388c0b387cf89121714232902a8e0b3d4c08b8dec89470564428870486c7128c6a7836300ea44642518d4f06c601d43e78da908f247aa3e7c7cf007e128c6a7836300ea16d40b388af02aa06247988dec8f9f128c6a7836328fe01d21b1ce8d007e446c3e78ded1d1a00fc1b18e7b033632bc65684452582043466b47cf9d1a00fc3e785de9d1b0d8c73d81671f76111474847cf8946353c08880ed06c639ec235819b0f9e40cc0a580b31d1a03040ae84cd26c93a363e790330946353c08880ed06c639ec235819b0166052c06084cd20d200fc76b87dd206d128e1b18e7b08d6059c4548025027e37b42518e8d007e057428985df0f9a21ac8f28e77090e153e2228fcf0a9a12d2251c0750b6a0d8c73d8167115204fc6f6807506c639ec0cd816701c61f444a6803f0b7e153c0ab841112aa25143a6868312a10d8e251836326d53a1e37c89b08947128c01f836300ea12240b38e87096a170c0ab86f90a5a4b1a743c36308ca01d2251c4a31b5205942cc8dbd0f6e1f8c96d44a386c601d40b3848b094600fc2858edb1d0e353c09591890f563c0482781570cf6119425b4edb807e0d8c76d80749d0f059c251803f0a1616641b1807508d2122c25b8667115229b49318b1f021a096c26685ed0a7a) (ReplayFast.packedGroup 6 0x2fc41f5945f114231b465087450b9602744c5407191420cd460980711e690cd639c943c80bf017c1458317062a0a740788351062a1a5c39586670a620adc15a83df045205bc3d98cdb1eaa2624258833519563b8c29a83c28a6343b43fb405f81e20c5418b829d0cce0c2c627805f081e104c17582e903f2096413c83a3074211845f294551f3a1be4620405f81e2199c02f8487087e00542998317062a0a7417582e904b2116c25e853103f114ce0788c4f062a1a5c39583510cce0ba417384b103f214cc61182290afe09e45f280a31f3a1bd437c83b1028e31022bfc2e905ce0a0c617806107ca3c6a299d3c304ea187c299405f81e20c5418b829d0cce0c640219475189e0bac176845b08c200840fc805f097a14c634b868f0afe2f9413c85308aff313c17482e71f3a016437a86f90f5a3cc46208f7307623b8c2a6934280bf017c5f280a31f3a1bd437c86fb188251c4617453793060d9c4c2435181e23bfc1a84533989e1a5c3478713185e0f9437d881d17661cf45d745318e263cc21e3c28b090a46ba1e1c05918250d4618b830b047d0b7613b938c81e30c5c078830b0c4618b411f86131ede056e34e868f09bd01de22d9474806b11dc4458847283622544008ed9051622846698077056e4c241e080010ada00d436f90a681e30b740ad80f106a208a49a492b9109a212c7aa8ed9285e05bc2f68be51e6a308a1bcc5db110a21a42f9435185ba056c078899706a208a49a48bf086a301ec0478e7f0452315c36988a90e2a328216ec15b01e208a44cb8c9a837b08a4649415b8cce32d434181bd06ca1a5c34782e702b60b7465d87190dfe04cc54b899717390b7603d847705ce235c2e68c5b00a602cc08c82dd08de0d44a18888f2066265c5ce88f319be03121a8c46f11ae316c08c80b305ce1bd42ab8559099a14241a8888b0f7a192406285ed1e6a2e721a8c11900a63b5c8fc900f06e623ca16ec8d718b604641b28bf31f1e1bd41e38b2e82b7199c65a8683037a0acc0ad8cba85670d9403d86970d1e0b9c29686ff0e3250c444588951fc642cc5f9813718b64f2448d891904ee2e720deccb500f6059c4be8405197606f4086814302722fcc62d85110a6242ca0deccb505d20b9c16e40f18cce0ba417386830e6603c465a807b037a059c4be840519760acc16ec3b1075a1bd4a1888951fc609e48598bf28567059c03d819b17c60b74086814302722fcc62d851121663ddc59d87a51f1e4f2435386dd08361064484887910520c1a0dec0f10d06199c34b868f06ca0d440ad8cbb0e321bfc299415b821a32d403d814517e61b6c02e40f18d06199c34b868f05ce056c03d80f106f20d9415981e507860a0c0a28719164214cc7ff81bd05e627a2299cb2120322acc58243c385d20b9c5688acf06ce0dcc569901915650ace086807b078614cc159899717e10ace1b286970d1e051438c8b2105661fe47aa90610c92328429ac5ed1e6914ce1b286970d1e0c2c17582e9050a0a2ca3a825108be0f1c0a2827700c21c646508c2301162c8437f93b516090f1e4cb8282878701743d68f731f0a192c7ec82b886f301ec1bc83c312fa0f1a298c7ab1e024d121e3c07b02860a1423b828b078e2f948e28c40878f01ec0a182eb05d2096423b807b08be434401e887f27062fea1e1c28500f60a2c617947508be434401e83c286f30de41e3899719250f1e1bc807b12fa050c4cb8ca124522fc21bcc3791e162fdc23b802514aa00a48d78c2f16e20f0e43f8ccc86f33c2c086807b12fa050c09c8c0b1f4a2fa2078c0f106a30ba417385831e361dec559835106e60de453c435185d20b9c571838b14f503c639982e905ce03c41a88af115c629ec3b6877b0eee1df457c8af515ee2bcc36c86a5117e14e4990435181e21ccc33385330a6a15fc298853707860f141e382b30ff23d543e6864b06a22c0c3b68b2a86a31b7445f88b510e20d443e989628aff1ccc33386f50eee1d7c3b7864b1212241c5838b03111646d445f937d1b5114de07885330a6a14dc7948b048a6f1db47538f29165914c6399877b0eca1de45838aff0a6e14c446145358e66205c40c88b7119222fc29b8b030eee14d229bc7330ef61de480c8aff0b4e258a29ac73316062a04594877d12c614e459145338e660b9c5728a790eda1dec3bb877d15de2bac5768ae70dc20f1c3508539069a483438040f180f6066c39982e905ce0f7c0788ae3077614cc57686dd069a2054467882907de3c6457587650ef22bbc573859b264d14ce1dd87330eea1d7c3b78ae715de2bac19783ef104e14c67a6859b263103c61ef807b03361ccc33383270a620eec1f7882b104e20a445b88131e9a21c445f80f10dea1d7c3b7864b121a243c595888b236a4df498c40f18e660c5c18a830b06320ba417383b108ee14cc66c896311ae24444898a8318ba03c48ca45339e5224444898a83165246543bc8533164914c61ef807b03360c5c18a830b06320ba41738ad114f614c457b83b10a6e336423b85348a6f0f7c174807b033614c457b83270e66173457985370eca2be42cd93271e9e46b229bc5cd05d20b9c1d887330d2e0c5457a8783032a1cc40f28f6108de0a0a29ac2e91206241433385390a6a45ba298c3270e661d7c3b786a882b71a0c399866705d20b9c0ad83df0a6214dc0cd857f0b06)) (q (ReplayFast.packedGroup 6 0x19f418a86970e560f0c15f8ce500261004138840f8d2e1a3c17482e7075e0eb40a38710857f103c0b182be881f103c9a481631825103e20b84d9081e4d240b18c0a881f11dc03d8317062a0c2c18c8f0d167a0fd49a48c0f17d6144c2d0805322dd0fd624885c103023f421e1c05f010219fc0de8eea857f4d245fd41bd81220254079c18d18fd03c601381bc8103020402f866701e203cc61c8c03090a0afc1388f9d00ea1bec33e8cfe857f0bac1748251050a0a762268058837b522c15f825081e719fc02f40f180be09cc02f82eb05d229b416282508103017c417807b00be20fc333805f0cfa304c7e2807b05d20b9c7aa943128d61bd45fb840104e20eba038c3170632010c52a821f17c9018e787905f0e721d2c3a78bda80bf03c433d807100be03c43338697062a0c2c395808101e6104c03184ab096206f4646829d0f5a4c5214ecf7323e61bd47c2804f062e0c2c17482e71e961e943d48f39053a34141958157075e09d4299823f11b625b44ba82b922864e7c753429d8b7a46ec836925119dd06f6185831508261a5c395869b062e06f41f589a7262a1eb47c29361050a46cc306829c837b0c5434b872b07e9018e185831501e6104c04086970e56018c038805f01e2199c1e181bd07eb0fd43d6805887eb0c2c18a84130d1e0c5c17482e71ee63e148f981ed0dea31dc1d7827518da08fc36b8530837b122c18b831506160bac18c82e905ce0fac54493150f5a1ea47b98f8520664d8415c8285044651d4128845b08c2192c32481ed0dea17b497b81bd04ea40a466c80150ab24ec48088824837b32840de88a30aa64d6c62b43c3878601c4646830b062a1a5c395805f01e2199c18c82e71e963e743d687a90dea3dcc8198ee320ae33bc5c992510c2e186407491bb081e34142d58a1d144627d41fa8a5c881f119c28c92ef0aa60624266935918d10f0e22580f081e70204038805f01e20f0c2078f4b0f4a3b94079844919de0e3499f8d06881f03c42e285cb1a0e52c468243c380be03c404b80810d2e01c434783c3095617142e58711237649447a587a51dca3a1c681933f19d50f0e02f80f1089603ce04b848b08ca12d2040c3150d2e1cac031807101e2017c24586671826020414280f30786103c29a8c0f212a226444d8f55106e24846058fdd08924cfc5fd45358302335c295c44b23b5103e2e285cb181e302c84a939128bd0f0e03183150d2e1cac609808101e601c4078805f09160c2c2098bed07d60f0c255840f1f76303c38f8b9e881f304c1f586970d1e302c388906e8787304c1f586970d1e0f0c25a846718161c4483a43c387d64142079c28500e203c402f848b0cce12c403f809717da4d841e187f90fee3d544238921212a302c28c8c0e8103018c60983150d2e1cac03880f100be1a3c18582eb06320ba4128808101e612c4257809708262fb41f5840f17f62e4c30b86191e1e08a45f8827517ee1c4c07086fb1475103e18a86970e561a6c18b842f0c1a103c32d8b98881f2fb460985b7174d0f0e18b831506160c6417482ed0216162c5f58c0f02ba1c7c2d28aca81e751d422d8c13062a1a5c395848b0d360c5c18591b3011618345fd844b01e6104c5f683eb134e0a7632d899e81e7055418b831506160c640c08177181e2fac289829c8103017c0788c1300e2122c3338317062a0c2c18c80812366022c5fd841708fa03cc0c08177181e2fac289909500a64fba14ec48b096a164445840f398260c54185841317da0fac4c3408198260c5434b872b00e2017c0788667061612c404b841317da0fac9b08b6716ca1fe439b8ff480c703c402f8093208603c402f809314da03c402f8093115203c402f830b01264004234848b0d2e0c5434e831900c62dc4040808b048a118c079840d081e39fc2e781450eda14ac279858881e70f0c18b80f100be01c4185823f01260a7407981bd12dd03ce078805f012603ca14ec3c3062e03c4038830b047e0a741f28b210cf614ce1148caa87871a5c34785490e310a76078805f00e21a5c34e867b02ae3e2c73f8145071a14aa040c0f100be01c4049900114aa0c5c34d806316e21834185823f08d21a5c347831501024ed433d872b0e260a741e18b2102ae3e2c0d8904687870ba417382a70a6e06f214ec29d01e606f214ecadf1602196c583407181e2017c0388bf3012611a424588a9021a19ec225806724c612d426685910a9a32ec37c945f1f26150a038c0710cce456a038c0f10cf6019c2f6866708ca112c21284cd281e510465d81671146316c059811725fe017202fc0f10d2e0c5c18a82eb05d20bb414e805f18521214015807107862fcc02c87a51db201cc0aa825908be11840858c5b229e48dc6398cbf0b8a162c33d872a878717b46d9407180be199c614915b17e6121407881f904f232b433d80670df6193c4458ed9132630a418a831905d20bb404e806118e629d48a78c5a80bf01c402f4351a6620162038c351062a03c433386970c2e19ec3958071189e0f0c5f280591f3a1eb47c2899b0a6308a497b87390e962caa038c31501e219ec1a88317053a199c038405f81e219ec078844b00bd01c6015828b078e14c415b822900e10f0e62786970d1e0c5418581f913ba09e4611840f0e2630bc1148f3c866b050c973407182de1ecc3dc8cdb1eaa1f0c02c80711956) (q (ReplayFast.packedGroup 6 0xc6418a80df032e03a410591890b561eac78084d702560ba417693810a7a1424288810b18cd082e18c8315032e26741058a2f043a319c8a28c46843b448c60c81cda03640f2074c319062a065c60e8c8b234a321c51789e518a9037e225846500be0c2c18c8489229a12cc2e180e90d1e0c2c36b859101be3074643802b039a315428891fa839b307418a831905d20bb453a8525021a042c02b8155057d037e2c8805f05d20bb406f8c41189e04ac8c48a1d0f561f8c78081a502aa07349c5886728e630620e6c74d0e96299a06fc591039a0874086811101be319210ec5910abe08740aa81a50fba3b64730421d941e05644f041cd8056017c17482ed025646243d487ab1e721f8c02281a5044605540ac86390bda09ac3a186f91fee31a20dec5c50f7503fe232805f01e7112c0ad40e180ca038417582e9043a019403880e1269201c402a82eb05d20a54128825b00b203cc0de87a501fe073462f42c585d20bb42929260839b0a5485890cf19ca4ee467c40e180ca038403881cd089a30e45fc82d519f2120c02a82e905da0b1402c87a51db223042098c7a889b20bc038441382aa0a14085846128e907360328071105e038461c8c5f039a33cc038840f9d3a0cf63d482c3a0660ace059833c839b2fe464d802b00e20c2c18c811713ca02cc67c85c100ae1e943d48ed91dae40cc3598155056610040a381cc8567529c03a40e180e201ec63f8c3900562fe464d80e118be0acc3d2909e85673b6476b8fde81c301ec61c802b18fe015405282b302aa03841618cf281c301ec185831905ce228c070807507870bcc4a042c3a3120afe3d28ed91cb50ace01582e905da28bc0858cf30a4a46247498cf88417310464391231a0503fe0bb90c305d20bb4a3b407180e2082c601844b00e2082c601846500be0c5c18a830b0632056c5f280ff229a303c15980a117da065c6de8a25145e1ecc5f587cd0a26229a159c0710416017c601846502b603fc8a68c0f0d361a5c18b83150d3a0c649b484bb17f613dc30687310b962fb40cb8a250565056e04c8efa81ff01c41058c0308ca017c17482ed01fe05545128bed01424ad4a25810b172903fe038820b18061194605805f01fe4da425b84bb17f612242c894b5181d03fe038820b180611940ad842717ca00ac00a8c0b00be0ba417680a117da0b0c09382bf090e03fc3ef84b3087a303c3e685790afa1f4c0858be885872fb45128be508ca2fec6db87b70fc60afe015805f024e4b6c07f859120d6303a159c4e5158a2b1c3288ac28417058c159820b14a90ace01282eb05d20b9c5b882b304e620447768251187231fc16082bd1fa6326c15f914518bd0afe34b868f05d20b9c4c8898f0e320afc03a42b380be1a5c34782e7013625ac786806b26d21c6467980751372326a038c07b107e01c403d8bfb216243545f24071856610bc335807085670acc03d8095052a433c3358303181d0ace41f807a84170c5c18c804280ef0a545fe406b81364d32032c2e900ca323c0358cb500f60acc614802700ee2fcc047820a80ef0194647802700ee32c401882c285670194647802700ee0c5c18c806f23fd01de159807718510ace03282b3191d01de0328c8f00ee009c7c8407780ee00ac5f98065191e0054161c2eb05ce265c2fe8223041a096c87242b3804e2dc2040c48b012e12da03bc065191e008c5b889dc80d7019477f8c8e80cb01ac12d82c3010201ac12d8077196a0b0c223866b00f62fcc0128071011e3efc03288a919760acc65642c380d6096c03b8cb5058650bc2f68b1f26922fca161ccb51ee6519a03bc44b00d6096c02f8315058632c424383c3197e46ec928843d087630a4988801500ee4d4425984290bda103c04e806104f231cc06f8cad2246044c62d440f97e6028c8ad85cf0cd2019a1e1c2c31962112c243805f0d2e1a3c185831908ca12cc8a685c30b8a32ec03380e90e221b92161c44b062e0794185823f00be1a3c349842f08ca44fc65f84890966170c36b85e081e3119c8a6406b8d2e1a3c17482e700d632d403d80f117e629b47b881450382050c6568719057f09a455e40f180d632d4173826b010201643d68f73285e2ccc0358cb504d601643d68f73285e0794a18805f062e0c2c31f823f15ad020622389ad196101ae02f830b05d60c6417481f904ae122c22d806b089612dc04b80e1140d01ae0fc826b01e22fca02fc05f04b6020416183c3057e323c135826917e6059c234806b03f10f0e04082c307860afc64743c38586020465a807b00be096c135826917e6059c0a1944d080a1a0a161c2c3057e020402f825b05d60ba4130826317e2324c0fc825708b601ac64d807b02863dc2035c08100be096c34b868f062a0c2c17482e70cf6024c035814902861c4420983ae8587099402f42bf80be096c17582e7132e188c5b740f1812629b2040c67f0102017c12d867d05860afc078807b058b326c1358c02858719f402f825b05860f0c03d42c38102017c12d86970d1e0bac17482e7193609a403a825105860b141d791d70e210afe15f826b04da324a1e1c09b14d90afe5f8826917ed03c6200840e8103017c12d82eb05d203c202fc05f010219fc18a86970cfa1cac33383c3057e11340b18c02889b017c040867f0cce19f418a86970e560f0c15f8cff28de017c040867f0cce) (ReplayFast.packedGroup 6 0x67c4d98ac105aa034458982b1054e07bc5e48b6b16a20f6403f879100c202a40c78489095203f4822482fa3560fbc56083b9077a0eec0d580d116d62e44416c0fb031e01fc4d9480386fa0dfc5528803179920962a88f14900713fc5db84fd0aa21adc401481d8682033e06780e683ff0e9c0ff480389be12fc5dd47df877a0fb23eec1ef03291f361218b508f77084c5c887a784862daa3cec5190ab11e369d2872a8edf44a40464765838a3ba23afce7920411b660b7828b090a450234dcf75213d1a5e34d869688bb117422c84b48973025c25c44138436104a354c5cd2635179e7a58f5b23ed155e76c87e9000e334a0ccc19901cd11fe22e9454822f155c2f381170246012436c86a91dfe11fa398d083272d1b9636686cb0875179e08b812300921aa436c855708fe00ac2f385cb11ee1e6c66d909f0e2a378a359c22925d511fe23f8e030056145c3ce826b1bd111fe23f913f11ee4894706879b0f320a1428c85c119b622b484f805908be3c946f445578db21aa40918117009204bc2ab86e5284637c403a8731012a1004018875f107a4264359804a8ebf4cfc9bf93eb1c191cc68588e028dcb1b6409181170092172c2ab86e51afa1c5633f844b24f11b9636c8123022e455c02445578aae179e132879c8aaf1b643548123022e0124086802900621b94a118e030bce318c62f8f4b0f5a11ac7b985570dea47ca2f3c2850a2e37a4114866d1e15155e24788d5254205f42ab855909b6137473d85812106494422185e7083e0082372c0311e961eb47b984670b96112c9768c1b1832360428e918123e51b663548123022e01240988e0b0db237cc1328f4b0f523ce49228d85012e3bfc6f5866d04523c2c8e980448db304c435481171c1619fc0918117009204c43548e0b014211949b481bd1c0a44fc70846a98cd6045c36c81310246012435486e5043e3612372c0950dca09ac8568dea8dcb449c9c18e0508ea49bc70846a98db21aa236fc4db0d3e2a9ca2d451d88d6146c28e8aa7084a137436f46e184be3b3236fc45d08c2420c30485eb003a10fa36dcbdb17ba1d2c5d346d9a69204bc08b812300921a9c36c94c504d600c46f185171bdd1b6636c94c50db600c48588df88db31b6436dc26b21aa42b46bd46d98802025495c884f1e720134359c22328911aa608b81311be61a9e23b86738ce609949c1469b8d362d1c39a8b448d371cfc39c8b5c8d2f2d845a4874b16bd1a4e13482f3285e23d4062415b84ee07740ad8fa08ceb142c37c910a861b0c347f64659827a09fc7b8465188de01b22c0c58124f908be22384db245d084e10982a7045d021604a93e702ee006c042460d88ca10922f1c519265103ce232867f01e5160e266934286a309941a8457f84c2059a2bec35f052628aa196c32d1d3d15e60da807f0145152691b816d0a26247229bc0b30f1914d695b804c8a6705048c1415ba18a0832024c04902b6375429982611ba514ce29a846d0a6a056c6ea804904c6375c96e8ddd1126043477f85328a6b01240ad8dd504ca347a299c80b1bb513667708192889b4cfc8798ebc809301246e9844d1bb23bfc6ed84730a6612644278f3909b2088c02644d98092374c26c8e7d1a3d14ce0ad86731ba9136622689ad1bb11136226844700923f1c6e9444d8092374c68f8eff02b637547a58cdb109a4ae46ed43c78cda4baa01ac28b0cf2222c44a8f73006a211c400885311420adc3a291fc8093056c6ea84d91bb208a402486751bb5012626c8dd90062056c6ea8229089a347c23680250896108c024866d078e35e424584b70c4625c2024c03102b637541148093009243bc6bc44d9889a347c2238b1f02b63754114866d09b24bac6bc44d982b637549b98b931bb6185430793e4889b056c8718dd482b7113468f815b1bb6136446690d51af114c68b0943089b311341398d1e889b136466d844c89b3427c8568dd2889b11346bc879b11ed11360ad8ddb089a056c6ed80131bb2145c9a58dd2894329b451388a882b7112c33f815b1bb23bfc6e984d90912377c2508d1f0a074cf484f44a1813e498c53688a9094212ea26cc67f02b637640188eff1ba603fc3d38d1e894309fc2a6814e82b719fc77f8dd3090e111407f8d1f04d611940ad8d7900b21ea442b8f39005612cc2c884a10bda10a48f88015099a10f427080450a06088c367925e8943121477f8dd304d601643d28ed911820a143d68f7300a2456c32686691bc217242e18ddd1bbe1bfc8a18dd7002209c477c9482889b462c6ee442388ca112c21442ed8dfe219a0efc1df0d3d08c605b823085bf0b7c1df880305d906760ce91aa88270f649de42ed8d560dfc17b42d586c607940ca40dd81ba487a15fc6ff28610876266912e841719fc9a842078b3a530a07fc09f23bd03a6242884881c308e410340df80ca017c070846501be2fe4225815b244601c402f846501d2325407f80a1037a44fc65340ffa21e31b2074c07100be11940ad8c2305d20bb42439369096602842c8899d18da015c3d287ab22423b6476b87e3194e3f7c0d2882d18ad037e0708065089603fc232807100be1a6c347831706160c6417482ed01be0284a19927926d206f425b944b0dae172c02184a11f22108c07481090362042a074c9a901d1037e070806501fe037c03840e99a0631044f28c6481bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa149504a85807a46cc86f80ac950711e48f191691f85136626c8086950305646dd806115691d0674187411bdd29fe2ca850b200a4a7a507c47508f2370a28dc84d1fb6283a26ac4d5216d13be99984ef0a36156a21bc031086d16360b2858c94fb037427a4535816614d253dce9d2312012253cc12b23d929d6177839294e744143e944c98042132405d4a71a27e355a52ec2231f45295e17c905b255529561368058945f09b4132816686ab500c08b42378802077414a835528c24f14873823708be3de2511c5f9144528ae9558ec6944f470405c9026944b048c08b94030c390e0e32383832739288e855802724864f4c8b94a0f8b2a514229fc5110a7d27c62e3858686bb04e41ae810693c3005c91e44cf89aa133c43c49df89ae141a4eec0b3023203124dcc0af1f4d22f60b68ab8847b1c3c08b4235892208d411e88bc936f147c2bc49b385e604bc06349a9810a045a4d3c6bf09bd03be077937e933f52ec085499d800652a24cdc7030ab110de21b8ef4869f124c1a749979db63bba4c9c137013622a24c7c36103f9262e7de8fbf1af92626099880a83ff050c0ff43d98b5e187212ec13304ba0bcc1ec825d05e6295a4c3c167130b050c8ce46bd8d7a4962466c8cd0f35260e047900c92eb04dc7e0461b8922186a150c2a116c925c69468d1292db25b410e865492df0d64478496d8dfe191a4b5d3cf24e5258e12d921b0afd24063df93de87cf240403383e702cd247628c849108c5246e8cb891e923309a437f8cca866709c41ac92b085fb0ccc17e4913824e40ea487c67d0bb1003600694a0911b223415f490d8dfe00942369263085213342f690810ca904f632c813d015622a215fc269057d242e66789509213162c99785848b73084414585b8920f011c8638798920b0bcc063490387c64e72480c3e3136d23fe0298e3086b709c4a41425586b60952365c6cb0d8e18d23f8c4dd0bf64962008c0110fe207da17fc499109a3f6c17f48f384c200d246dc2630dfe0b5246bcb4d00c22a8a467cf7310a64c0a466c7bf0fd6295a465c8612066031a461c26b04d234d213fc27f243522fe08c8548917b44dc3b748bb8a36136c93b461d8cd6187245bd13f1c5522d685592dd004a17f40ad48a7a27e34f230ec61d114d22c609a908e914f22c445390d51b2122ce0aa81890fa60122458ce250cf222c470c822908ee38d2458c8b108da22cc71d9341112522c64588d36916717f401390ab116234dc96e815a916342b43538e24914f124c0b18b2700aa229c2498b27002609ac8568e18914f124c9a48b26913704e41ac9386910b3a649c982b490ff44fc6b246bb8d763b3a43bc08f1ea521c698381668db319b436c47738ee61abc1ce486981be11ac55390831077136c2aa475d8eba3c9a166c2cd06191cb683193a50e5920be2358491070120b623384890b7a118c8118fb10d45201654d80669007200c0888f5090073d8c02447f5822e0172360c35902724db412c46a188ce1d7c24483808aff09a42bf4035806a1922197c6a1065e1b04465932686db0c4471f42018d420cbc10086c085931ddc164434d8dba0eec1b6834c8fbf086c90247cd9a761bfc69a46a988c2464a2bcc1470d510b0616085788bc716fc2f147bb853229ca1bbc38306ed1e9e08d8fa48f4312245b645f78bee43aa3cac46f205d1e462fe92668bcb122c2f2475f88ce41a22c0c09d28311316262858087a30f449f4470f967a1c3a352d26b24a11a8e22d87a08bc318dc2f0418d8336063234bc26d288916360b6804885930b24208453987ba3c9a254c089036a0232209c6bf06090f6600681f48773099498f439786223d221cacb3f1acd0e1e694811b1ad90e1634b8157070e2a2c5478a868703146426e84db0ebd0cc634694aa85ff144408d934483fb05ec7fd419d83fa04940ce42e79c460422042c29501090b569318b1f099a17b49fa8540855719b4132828b1e11084e23e883a84070f3c0d7840c84033cdc3ef41ff85023dc20fed385033a04cc69d41a19c52169c713419f824e35520cec19d0246049c6af419da70a34d20c7c099219503f629284911531033e5e58b9f065e03f45c080cf11761fd4526819d16a2063c1b2819f179a0e141b68aa517224efc9698b1303ca084c3d3419f866e0d9419791a903fe0bfc5528b1303ca0dac3dd418f833a2d4407e8b81149a2f2c5e1819f074e1a8c0c7419f833a2d445e580fd1702033c45a8871173e2f0c3aa8bcd0f061a840ab8395074a2e4455285391ed106765268bcb01fa2e0406788bd0f2a22cc4098b9f17861d54197819f033a2f343c1815703422a941cb8b9107763ca20d0c1a1060e0aac3228b1304022f120cec19f066e0b9c8d48aa5034206741f7830715820ef41dd82ab16d62e4458989b308260e640d98c78833f0e0c1c08bcd23522a92067ca4d173e2f0c3aa84ff176e0cdc90c819f16260cc45e281fd0406033a0cfc4fd1e3e2eea0c7c4ff176d03f65e58b9f17861d5445f8bcb173e2f0c52688030d4a1d5419788b5117a20143ca82f701fa2a940d0819d07de2b041de83bb16d62e444d980d10366163458981ef0f9903f645e8795179629344018755065e03f43ef8ec3060e0fb443b8b6b1582066c1dc8b9101a220b207ecbcb065e1a9440188b5100a0bdc45e8795149a1d5414f882f0336) (ReplayFast.packedGroup 6 0x4a8c0d784291726184437142ab838a0a046ab82ab014e0fec7428447079319ac4d742ab87f63a142238b9324a20c6c9a58e54838b0a041fd85e7015219e415581450fe2425c3698f7104b60f242238517163e498c46b81c51cea43246e841c58bea145c22385cd12fa00fc1828b7d07160dc41be8bc7171e2e6c38182e90ee6071435d921687931b4c47942ab85020aac053867907f60f2455a497d88d625f42bc84052876147255ac6791ad2370c132943885570a0405485e707f611ac15584472712145c92891bb0a3a2ad46bb90e31ce92ad633c89658af20a0c9088b4c91e74c046e145e78bce02a41408965156a111c58f85ed08da1e4433c8ab91a0237344798e7095732c7c2f68679093e21344c28f5527e200fa55ac3fb1d5e4b946e149659cfe2a5c1fd8964952f00942238b71163e498c92885ad8bea16b24b2ceaf0f4e381a2f3c965050219e405484470bce267605389ae8bcf111c9288b930cf23dac18d85e71ae63e246a5849f123626bc4948bbd109600049e481c30a123e0c696431b804e0c6a2f3c4770bce169c9a58e7092cb0a041fd86791d5e35a46628f4a81530a0405483fb1d0a111c071866b148d242e2f68b1e81530a0405480ab0cf241ca424c00d2951084605585d31a9e26d2054c0a90502084403d87f110924e2424784470a3a498c8dc88a189b6409a424c61d07f619e49398223045239f47334211850202a403d82110d93123c2239263163e00f421f860924a216b607586ba84230fec108430984c20f52108c61d1d5e16bc33c85d301c6296a054c281015238ac10892991b61084671583fb1d0a355c661807b091e11dc33585ad1d1e145c28e8e55015a46e4135821081530a040548f111aee392c33c83091ba211e480a8ebb07f63acc28b8e7507ff440c114802b20ed0c26054828107f63acc33c8e4b1a1235dc788807b091e11dc80a8ebb0a3a02b48dc8211a36609144bf40a9850219e4108830901520fec15583c9888e26ba184c67900f602b41fd82ab0a2e4e2424791b30a3a46e4122897f04c209946a542ab8d4e35a210ad027237108461408679042a0a041fd80ad0cf201ec15584472712123c01e9251172622bc770860b01b64cbc36a8309042217f4107863886130794130897f05060ffc2e986e2855719e423b861d1d5e41fc6b442158ba6353c55a42118cf2387c7388d4b08ee41fa019c2650cda0a2c24283510556334c45082110a2a4c243308215253a00cc1e4830885033a2c75c82810d9200944248fbf0f623722424c6c91d16390c33688491cda4b7401f80e304c6049448548498cda00941308229260e00fc1f182b90ff21fec3df8f39133a0112364ce8b1ade099442489651cda19b47a582290f523e741e38f390dea1b246e449658a2e26b475548499d1619b4394c0e3015a2542140ce8b1d6a1ca41408985007e3fac445888f1db240cc0b78dc91cfe0acc70648419fd6223c81987ed04b913e629f84f90a810316062913b0a810a0675a8e8b1c860a0401f86ff04c60f8c09688411cda08a433691c91fd5210623685fd0bd213342d5885e85033a2c1408e6d04c208a4336827915ae0d8c50842819c863ad42fe82810ba6038c2d58a588e533ae43948e8b0cda35bc1328f4b0f4a1ea47ce8ed91e721bd40b78dc90d9239b4013906d1d56111c9288b930637077418d46c999f208a478582851de63aac223848f007a2e4c305817f91aa4a840be817f0d911ca67458d6f04ca3ad4721930b0f4a3b64394816f1b911ca675a8e8b1ade390c132930b0f5a3dcc7f580750cda21043948e6c90833ad47458d6f1c86099498587ad1ee647cc37e86f71fd601d4771866d1f0a3f8c095804f19ee33ec2f780ad04524bdc4bf88e512ca0ad41cd8285133246cc1a68ff3102e210442447198e323c548544729815a09d44bf42bb857622ba376ce570e521bb42314443891e00f438f84750b42212c54b92cf108a0a1430088d523ea110a55ac0a913692ace9ba85131c152a5e33788530f864252507c4e517a5278688389b280f312140b691d9261e01e23acc75909f615c24efcf2114191cee39d8a9713be1d543a28bde93bf2a5c39d8bad0e7a2ea24e0c1392929041e09c8106934f4e24a0548b38b56277a416c5191059200e02a88028e7f060445942018e9608020e3c017038d1aee36686ba865f1cfc19744738a4244e21d1c473141d0b261d182c8870b0edc1c246c98d92405a2abc0510aad0e06235838085bf0c9c16f451d888e14720adc02302b503a602880e8934b117c5b1438d8eae0e324d1c03f00ea29fc74b47538e7e2d42151cbbf172e1cfc06742a185460a8457f474d934e278227bc61d1c71131e5ac8b430e722d5a0e3c4c701ba13da0e0c1c1038e15623a3c58d2922364a1b7c36f0e8e1d343a989c08e8f268c3a389a4954b37f42d193c095474b3403a437586ea01d254dc017276d26f67b2807486df26f44dd874b13410d9e1b7836694ef35740104995a0be29dc591498d87ba1cb236dc6db174a2f6439c8ba286df26341b7923a931b26341bd8994953343740824a978e762f5c5ea873f17410dde1b48abd06ee2de41b78b8c86d30f7c1b48abc951f3a143e88dee8a37146c71b4a8b80563802544c0ab0ba6353c4d5497b85e6059a4bbca6d1ee204dc055436792ee25e41b3897a950f)) (q (ReplayFast.packedGroup 6 0xc26054800b032a00d400f847507f6166c8fb884f1e720c242778e64861319e423a91f7109a3d54830850b109e3ce41fd89851cb209842288309021a3f0c454808f1b69007e2fe9259099a007c30e867912d5007e1fd867903fe126c74b8263003d126e236867922a629fa184c49b24b100d60ca802508da002c33c80a9006a0c2422387f124c6136c2a580ab115215349f04309832a00d400580a9028a3dc412d8447163e17b4108c59b07a900d60058679099208442648557032a02a40058985088e2c7c2f6859b0bce0c2401a45e7a4c6133458f85ed0cf229fc0868f7104b60f5201ac6791b46327c72e82630069132654b8194848300f4247802508da023c73f8a6d236622bc122817d048213242314557a24a0652283c5571095065600586790e52002c054819507f6179c2838d6a8bcf02a42f3800a832b002c05481950bce0fec33c85071a8a484c11492528a0f111c33c859b2426214c4d78bbd0f86029c0db8b9311aa18041428e98832b17f401381e5001619e405483fb0e8e179c2cd9213109a213c3df8f3910ae21fc6b385cd248626d4266804714b61bbc283800324ba030c5d0837d032921fe33c850b2426213c79c884b1047000402347478cf2111c140899c8dc7451c6fb46c9925e19ce49893a28bcf11d43394569a67e20f484c8ef28acf208c4574483a67a01620f0d0e100b9007e0ff846d004e09dc44981dd090629b45aa8137035a023c55b85670ad22d4c5ad801f01ba3b1c0f080430041120e23682771126070c53643c794e60aca1d3c1dd280629da1bac2f31cd50d5e09a92a9116105fe2a2921682f305e41ab8106828709dc50840bd875a0dd2005c0a9017a11b41d38447163e498c0bf800b028a1b4c26d8f7104b6120c1e38791088e088c11486371cde326c0a14483987a372c61c81438b9a14744cd8aa68017111c58f85ed08da1e4454b85e70286142c7b8825b0016120c2ab888b1dc5002e0058da08287142c086814300ea098c37f866d05a9179e73590c91b8d05fe2238b1f0bf6498c012846d02fe136c2a580ab19a206443a389668a974e242478b710a3a1b8a0bfc54b088e498c2668b1f0bda11b43c88a97015629b412d817e8a9711b43c88e6b19e6098411486c9078e371a1d3c0bd08da02a42a583a71ac211b42fe85e9099a0e9c2f38ea903fe01d434c886120663ce409986ee8bcf11b42fe85e9099a0e9c0ff8075267e20d47ed869911e50e9e2fe83a702b71fc496e815a874f11b42f493330ba6179c754859309ee038c1d345e788da17a426684e50bcd1a6628585930dfe14ea2f3c47b082e23cc071850b0b26179c52d43a7929a0e9c52c454b817a02a434c854a8f0b0acc89d91d08d331e1434c81451ee2096c3698229086e0f1c6df47858d3223cc26b8593130a01d437f813305e6232c2a1454b817a02a434c854b04520094495804d0f3e1f8c2cf89030f091e2609292548f0b4c1c03a454b8ba623cc071892b0b26152c34cd13f1cc5152e4a68261141a0e9e030812713a9002e240800a8637049c81d886510c21fbc8198eca82ff142c2408ee311223c0400589131c35002e33682290022002a05ec0a9017a05fc28b831b1ada19b4240850b0502029c68b88e311ca3a540b7431b8a2e013c7a587a5074e0a06223925106362e4a0e9c50b14f105fe2a58281017a111c05481d31806351c6b88c07045205fc34c8d6c82ff111c2858593180619b49758d17091e49445c9803d09c21804305878511161fdc32582b50dea0a140bf478589022114423857321723a620e9c54b050202f40548f4b0f4a3b643c28789014e0a04336816f12fe372c0e982828f133d2c3d687c31ee6111c92891bb091e4e2428e91b9088e2e4c3048601007a3b8c74c85ed050a08bc86892a10d451e167a587a5009e1e141d3c0a71db20e9c0b78dc68f0b3d2c3d288450f5a1f0c7b9844724a22e4c2708601007a123c336848123e63a6432e86f5050a1c7446a8a8509524a840aa8ab30f0a3df42b9469988d6147433689648a9702f405684470cda26ba1d3c66d11ca450a05ec0a910fe02a405e854b0bfa009c7a587a91e7240cc34c846b248613341d38ead0dde045c097851f0af201d234cc0a91e961e94132869929623aa234ccee5267e02a20e9c5cd028e1014386943503a61e241a280e68a9702a443f8f4b0f523ce41d38e6309df08a4026400b9dc61a64005888e817b02a405684ef017a038c2a585d30c7f167c4a6454b8bfa009c921859f12a225344a7854b0c7e255205ec0a909de02b405e85990a5a1b862e986e091af06443a389688dc3038c4a644ef9a7213dc1d3d33d1e9502f614080ad0152038c479892b12a224f414180bd2666252c1d3863f12aa15443868937024635c21d3c4e50dc102f614080ad01c624f4141895108d6445c2778949129e18fc4aa83a70756250405e893689df038c14080ad0bda189c31288d71292254449e895312760a0c27d82b10e1a252c4a283a109dd24ae89f84f691e744fc75446e19aca1b8473148d79ae21b847374773824a40da371d02708c5179e5e7892b239d0aaea528bb8838f3ea408b401f803e071a140c26104ca351a0e2c34101cd00ce3d687a51f0a1f0c76c803281530a040e2806701520fec74282ab0bce43546d845e7811e123c01e88a9115e3b842368447004a) (q (ReplayFast.packedGroup 6 0x462c33584770faa1874970884d1eaa3f6c1fd83d909264b9468a896d1b6a04f43d38d808fab0fec86a883f1a291f4641f8d448d2702cc349477381363d4a2fbc4a70c3911d604a829504e23f82118c4750b2a4d5a070c79108b617dc2fe8239088e1b2c889845704f603843ed80eb087a1afc767417982f614949388fb506ba02e42fc827b0a4a05e411892708ec74eb489d93588e8f049c46586548e833ca437e86f70d091ca626b8a3e8e37118436046f3a1620122364c6f308c516e633685b885ff0bfc68546b588d626da348c48d1cf11a1e08c816d016647643ea912c8ce712fc2a945df85e604bc05f45a382760d842ccd1c721e1141e8258db888f311e494f850b0a0d159e84f87ab1e0204c4845455d9efa17445de403380663d2a2adc6f90df636e22a5c275028e147c9fc835913824a34387863b03721a8a2a4c52109e50c96a1d83248a37169c5de435786ae219227cc6ff082e144447f87e9106a217427c44a382f604e40e7449788d6178a20ec5c702f63e9c09d841d01b2073c3b18588883b14640bd8fa726c60364a1343c9826a099402e87ad06af3dcc7f543558166046475241959b5a05b46f840a9832a00942368355001602a41ab83c9083a128c033851b0b360fec23a802508da125c426884f0f7e1fac79c8a8f008e04fc28f93a7000a000c12d8549099a49642ad85ed0bfa1c3472794a102cd15269ec88708a37009423684a30c391076012846d083a128e3f8844724c6136c2a5441da27e3a021e4c357032a0d5400580a90792107454b83fb08ea3a0c8f1884d10aa3f6c3f292930d6a059c7f88dee883b2a5c30e43c9832a0d5400580a91c4e3a242cc85d31c4e038c09384d7129a290c4ea8a51083a018452c4357832a00941aa800b01520d5c1e484a31b1a02ac66887d11af9128e1e484a302ca009491c88550fca4c1c3b981668947166c23a80250156125c4548cd11096043442880488793389c6d6859f015622a4086813f094637c21abc355001602a41e483571c522a2c6d7435780160d541e4819501520d5c2238a8886af0fec6d5861d06ae059c7f8874087930d540ca800b0152389c7448dad0b32142c1ab816500ea174c7f88df10322235c08a8a8110a22b2432191dc86af142c94992af10b90d560ca800b00ce02a41e4851b0a9209042ab85cd004a11d42cd8497109a3d542ae83571316014c28983548abb05147b8825b08da1c6c9b14557a1aa36ba2a4c5490da62314741454988ea0fec6d5859b22c6125a28dc0a90016065403383c90a92111c93184cd0a361bfc4c345498792165423a83fb23c621347ed848310ee39fc0b3853f1bdd120e1fd92e51b550f262a4848304f20f222a4d09711523a24086813723a237c4161886087930f2413b8483811e36b47b88977021a15246f843c982ce11b465c80df07923a242e68145227e3a043f884470a3a2c7c2ac85f50e0621a21e4ce5104d244fc74081cb888e2c7c93185ed099a1bfc8408698832b072c0ca80ad0cd641ca1b5c44713550d5e8b1855c86ab19ac3394195839602a423a81950016019c1ab83550b360dac3358d55092a142c425800124950d561ab81950016019c1aa836b8b9a25f21aac1cb01520654005847522da166c2ae8f5f109a09ac66d8e5300ae0d549268dae86af072c00583570152072c23a81950016019c1b5870d0b9a11ac9b183fb1bde166c8b2436b87f645b4741435787f63542184c26b2961072e0ca800b0152354c0e58e27015a0c240918f7b0f4a3b5c2ef91591be10c260e580a9001602b47138d531d12142c09591890f4a1eac76c87e31b7a36b41ab8d53009e397a0e5c00b032a019c0548d5303963a2438685cd244211ac26690411be2045c05991088397142c6a9859323f5065600580670152059c18481cb032a02b41fd846b079234cc6a884830b460fec6a8847502ce125c42588551db21f946de8d11115e46cc335815512fe40dc0d3824306d626621e4ca2f0792145c22388b8879328bc23a861d0b463d7a0cac3090396059c1fd846b032a35441e4848384d21e446a043c987f635442e68517088e0a0c2cd8b4a83970c240b38d53145e072c7138129015a4a443d287ab1db21f8c6de8dad227e0d5e2b38e808397354c517816700b21e943d48ed920660d5c74081cb0a2e111c72892511ed604bc17993e7282602fa0e5c5cd1aa636b4053855718f637c40aa813b2126072c0e784091e450d5e6a98a2f09050c261ab86871aaa1654285816707f635441e4828106110f261fd8d51088e029c1e443099a820a0c335826906111a1e1ab8195945e06521abcd53145e059c744850b0b260d5a2f3c3e302523fe22abd25b0f4a46f224ec3fb1a2911ee23d880e88a305bc8b89316874f135c34c4309922e24540df4195a96601620adcb8b109900d601383a6803f1a1c348400b832a002c0548035003e0c2430e8679093a21543f283fb0b4600940ad85fd08a113264818e5882b7187433c849d10aa1f941fd85a3004a056c228d2730452240c9838e58861311d42cd91f7109e3ce44268f5507f605147b886d30cf209dc4c2830908a217346e28fc31cd111463f88985060a05147b8825b155e2e1c1c59430861336d47e18e58803f00d40ca800b0cf202a400f83090c3a0fec228849ba5763992228c61d0b46142c33c85d30d91) (ReplayFast.packedGroup 6 0x1b941ec844704a619ac0cd8b1f0bf6123493180e309be13ac21d860f148d094e220883f21aa36520dfc2f31401033601684e7019905e620083ac81c3032c06f80e102f209bc0df82531efe1872129c49328ca3fcc856946507f64d2c733859b13523d720dfc493037e094a0e2d401111506fe06f826f215a025414a90cf010a19ac0df81c50606352a0e2c66b08ee11cc24a8591090609c40a384011f560b44a1a81c4890711dc33584950062124c2cd85b3154634b46bb82f3023202cc33e840b217a4072239c84f1e7211cc7798271080251b2239c84f1e72212c772884d0f7e00c420b933f1a5a00fc77980b300a604640f441bf812a0a5486780850cd635146938d6900a6144c2cd9213037e21344278007001e3d543df8f390096088c50c80bf0232528c6ad436193c20162137c477092609bc23983fb1d5e063471d809507f633b42cd8f5f26960d8411b8e6488e709bc6b388c51ae509be24983fb031a519471d417981c2032c06f826f02f1110e01e84db017613c4010841f24a109be137848f271214748dc844724a22e4c8588295290218f406d919b088e038c278822f0c1e0c1e5268a1b0cae291a137d38907b105e60bc8493031a0c1c2218101804e00f414a948121620774080826e888742c49a58e1c860f124c0c6933726964ae49a48e1d109a09b466d8e33052a015c9058e9082f3124c0c690b11a75038607090d5060e0fec9a590ad1b3d056e3d7909e81c30384065844301be43540ad851702f10d167d8838082f3037c246817908ee4d2c8f58d8a82f319ac28c846b0b823ec41c0934f0aa6051c37a944f1f39056e9a58da302b63dfc6ca415b891a0d140bc92b902b63612221c0df21aa34645f383d888831234223842b8dca0f66223846b091a0e0473c8427245e005c2398aa686d705ec9cd40e18196037c23b80e1047a0c1c1fd90d51b8619ac1fd8c350b364d249a591cb04da367c6da91eb022e152c30e4307a1aa127211ec3fb21aa3702070c0cb060e037c070847721aa08f462592b926924d2c426826d1b4a336c01f805723d6045c2a58d96847b08f49a5866b0b36145c9658d8a847b4ae44268cdb00ae4d2412d934b06d6100428b8c2704790dae95c934926962134427825b04da367466d8f391866009c85581dd00ae045ca62804d0052088c01090af017217e481385a281af3ea48e0829301ad0d762e6867d12f90c1e24980df01c20d7486a8d1b0b360c1c05283d90bae0daa1ecc493014a19ac223867d135d0c1e68d866b2426212c42288530f86166c23b8147060e347438f865d0c02111ca628029000e11049e584e11ed6342c87a8576875b09c4387435d8926435468d8d130cd60d7468e8307014a038c33e895086bb4a3c13490ad1a1d0c1e2cd866b0b9a111c33e8bbc843f147423585590aaa1c0c36f40e18cd60c1c1ae821f269603846d14361a15a09ac1368e5c86bb11dc18383450cd64a221a2c75b1b710c1e86a8d1881af035c0cb42ff8166046415fc2f3203906862cd8f888197032c0d082bf05fe0fec18387a71bdd0c1e73f85f685ff0fec8c58d5085cf04dc4c742bf8196068424142319f9619bc22141fd800644320d0c0cb03fa14b454b84930462111c05682bf03421a92118c44724a213845c98601007a14b454b82ff08ee08c49fe8285060e478a118c231050a0c1c173423191aa0554173884b108a202c1188f2f1aad0c1e42987c31d450bfe223925102ee26240b38139286e3dac97a42e785ae127a0d0c52d0926068215fc493015a14b455286e083fb032c0fe92e5094e36320d0c5af034107f60658477057e4b9433581fd1afa169c981884d1fb614fc4c341fd892625dc12d81fd1b62165446341c394da3dc40e181ad01d6137c35d85210b0d07f609b846d1d36092c0fe42bfa3160afa16bc4930cce19bc05442bfa5ca3442129c18d0c39039e09c840104e20d640b883ad0d721c4431e85988197039c0b180ca83c71bc436440cb83c6032c07390b10b4e124c0c691fd1096213c79c852f0092144441141e38926032c07390b10a5a174c6a7847701c623bc47692f119b647a410b84a71a79063e2fd8aa7082a409c1b082e681cf039c012846d26824542073c0e72316063a0e4c1e304a5063e9728d130cd611dc8568d0f119e0afa073c0cb0926039c05284470cd614b424985a7135e243c4d5417182724e62073c66b0196111c8c590d504e2039c68e867d124e146c49485c70ca6346a073c4770cd64c0c0738d1b286e0bfa073c8530f8621347aa8fdb0cea52f484a84cd0bda0a1421540cb87b2058c16b83d9031e124c009918b01962314a31866b08ee00fc8569303111a352a065c2d707b2063c24993c70026037c335918b08ee032ca3180e700a60c0c69640cb88020d94037852d0926037c07681770272072441881cf294a039c2e887330cfa24b449188fd060e0efc06588270fae05c2073c4170ca6100429684931f123044a1f916f109614242888ee51a5a4ce40bb813903920d7430081cf1f0605d40738341068a174405c867d154e18c216bc3d92316058c33584770926063430e9303109a3d5416b8d5b0f460afc3e842d788ee19ac2499303109a169c0c6861d012a14b420087db052a09c4a248fe105ae349c33e862d11fe174449247db812a0604953801b24e21f563d38d2687b3)))) (q (q (ReplayFast.packedGroup 6 0x1864300848f007a155c33c8d4b1f1208a4a34849d150e2c2a108c07b019619e414f84930d0615720fec6790465016e0fe821101960a7c249827709ce016a13bc1fd00f608441d180cb07f619e424c884b109e3b6479c816f09de367a108c1fd00f6111c8928b1f24c617b416e827705f205147b8825b04210be613b80cb053e124c05580e3115215342cd894c85bb111c89281fd00f60b7458f85ed05f2166c065845107aa09846d142f9a4c6133458f85ed15c10b7658f85ed04ef11dc0658679093221344258f551db23b8c0b782611b4908ce929921283fb07f41fd8493004a070c36984f7116a4c1c06583fb0cf23f542da927310aa08a43f284c883fb00940fe85fd05ba08ca0fec07b152e11dc0fe808f1cfe21dc53688a904b60434236802501960fec33c84930932203442685ed1eaa1efc3f59259099a268c7f58e651c0a08a454a41fd81960fec33c849304ee13da03dc49300f6032c14f8301014e0be422383030f22116c28b85570cf2238494b884d10963d5476c816f1a3207f47f589708607124c03d80cb053e0c0405382f9088e155c33c8303091a111c37289af00be0f62181c4770926032c14f80a70cf226bc24c868310963b640b78d191a1e169c11489ab24e6171c686430185f201ec22380cb053e124c9e68b93050a180416bc0cb0cf251a203dc2f900f6070c012844708de10a42f680cb0cf20a7c2208f91005207e412d8fb30c91070e0128b7105ad01ee18082f9091a00942368447084e10a42fa85fb00f617b4065829f060607e40e1407b804a0be4223846d085217d424684270602032c33c829f092602ac03d86910d7610ec30789ae86032a5c17cc55701960fec17c830126023452180c30108de0be40658679069e11dc1c181451ee23d8412d86f50a610e0e065802507f60a7c24984f70156038c983929904a636d41e18d9e869f0c0417c80cb053e124c273430185f2016c18080cb07f60d3c6e090c91cc90d3e23b80cb130a15da180c0cb07f6124c27b85f71b8216d4228405b81960fec33c830103fe016c24c884d10963d5476c816f1b823fac6da430181960a7c1a742f98aae032c1fd867906022ffc5fd847705f2359c1c18d4504c208a44179273101a3edc30e85ed050a490c00a93fc87070c041fd855705f2359c2358bfb17fe12442fe83810bd10be62ab80cb07f60c0417c8d4504520e0c065822904c211dc33c85a712362e247db43838aae032c1fd867924e634da17cc5570602009c2fe82f901960fec33c849f109a3d548308d5b286e1f5217cc47707f62fec5ff80cb053e124c69b80ad1526062c6ad81dd0f7609d417c92f886030c0496a80cb07f6124c27b8679116a4aec012930725aa01ec1fd849309ee325c72c882f225e0e0a180c30113fe152a180c0cb07f619e424984f700f608cc13bc5f7093508ce23680250bfa077413b8fa10bd2083411d82330d7e0c0426f801f09864be401c80208aef15dc2d380cb0cf22a448fb457787f636d45418e5886f30de430345578d4e032a2a5c08f22f514fe292846289a304ec11e44a79d22053449b449d81960a7c24980ad0ba6353c4b9448389521e0a239d24f0ec9110e14293cc85af0094297423180524f420fecd1922d6342a070c095219d032e16b847301c2032c0128fbf0462110c30e847725ba059c09285fd24b248fc0fe84cd24922132221d125046300947df823107f6393c30e847707f6009433592b903fa21344278f550f7e3ce40268a19017e030c08784cd108637ba118c02501be14ba065c2d708e6038406583fb1d0611b424980df088e2c7c9318b9324a209042fa860f0d7638a42218e8f046202a2221c3fb1d06123c73c42d788e6038416b844307f63544335847709324d244268a2f144a1342221c4a70a2e0b5e253847301c20fec16b849d1aa10b5e24980df090614bc00c8447172618049c4851d02fa0a1416b946882fb123c2358a8523662354056817d036e06b422185548a5f111c247846b0852109c2fd851b89b60852253c0e10196129c1fd8e8308e6111c5c986010a36032c07083fb1d060a04239451b8cd6038406583fb1d0611cc24993cd050a51a2253c0e10196394c07080cb26963552239c0e1094e11cc86a83fb1b56009406f8517088e11046cd8b1f1b620b5c2f69213109a3d544b18648842b111c372851d0429139e236889304ee4f52253c47301c20fec86a8dab1a22145c9a58d9a893b4d2c7274495828e4d3a241c0df088111ce07080cb0aad0eb67cb9232846f025411b87a2870719ac2da91fd07aa213442a8f550fca0e0a137c13b047a17ec2e6821e847b111c235822f245e516c21484dd002e44d2070c0e102c608f2129c30509ba1af211ec0e10196094c11e8f0d0c3a0fec012827f075a36d423b85b503fa48fc4268855024a3d543df87e504dd0eb678692990c390c0e12d880c85a323d4063425381c2032c129429782b2447c8a7426f817e09bc0d440f5901203d2129c25305a2009413f8fbd088e3f1c3f8830501c60c0c0128fbd0cd6124c2da82968607009413f8fbd21aa362c4f18d8e85a3094c2238b1f24c617b426682d1275647f41ea884d109e096c3df8f391ee2043437742d1888e498c2668b1f0bda3f1c86a8d951b46264c3b98d851b720464349425381be094a137c37f06f650c2129c48d088e) (ReplayFast.packedGroup 6 0x12f433d85a3028e51545558ef12666034435281750ea2055494a40d1a42e03b40b68abb01a206622d1c6a705061a4c45f86a50276168c7e446a79aae43246a546a59a464324690469382ce43246a141958b961c52000c001032902f600080bc86eb00041ba4687800226f233cc00126e90e1e00083868cdf0004692466b8002508a329c00128a518c60008c608c3b00046314075800201d2303c001180517de0008c008bd3000460245d1800233d22ddc00119e116d60008c3a8b67000464c45af800231f22d3c001193916860008c808b37000469c4599800234a22cac0011ae115de0008cfc8ae70004641455d800230f22abc0011d1115560008cb68a9f0004659454b800232e229bc0011ad914c60008eb68a5f000475a44ef800235ba274c0011d7113460008e42899f000474544c98002389a262c0011c8912a60008e40894700046c1449f800237a224ec0011c19126e0008e0a8933000470744938002380a241c0011be111e60008eaa88ef0004731445180023592210c0011d51107e0008e80883b000467443fb80023ab21f8c0011cd90f560008e508787000470d436b800239aa1aec0011a8d0c060008c9a85ff00046a942c78002301a151c0011b2509be0008dc8843f00046d041e78002371a0d5c001187105ae0008c3682d300046df41198002345a05dc0011b9501e60008dac8087000468b802b090a300c60380bb0086419c02381550f323b647778285215a01e46b7913f02da3594694851d0666046203cc0011a8e170428c802b090a011c3cc8ed91dde0a3c1428ee50f36419c0aa80511806301c60083d91aca105c86391e7238622b427084e908be16240b483d7092e01d4179826900f105a6000836b04b234a40ea853680f30a7c399840b0cfa1c241828b3716ee0b1c1f88ae88087000405d8d170086033c6b28517000235bc603811908020d746b8859d00f205e469440798056476403c886d050a3ce4025827128d9046600084471a8e35bc6018c0700ea0bcc08c85910b9a35c438f86fb0d0e34a426890f917023cec5bf4119800201d42238d6f023235c438f859d0df62f0c79d8bc0823300046a3807505e6111c6018c07081619f43848305144209bc10f8d29035622f2067c00103cd010e00080bb0086033c6b240d38b82146409d817502f61d42067c0011806301c1ec40bb8002345c01584551aa5010e0008d170086184c0008d47085e170428c802b00a211ac08c8d7102d210040a38fab092a073c2ac8ef126ce14e406980cf0e8a0a8a021d0ad000210bc23585c10a32345c01580511806301c6a3811902d210040a38fab09461254a1a85591dce136c20f80430176409497e4169800201d46b8846b082e170428c866904d21bec0b4934f0ab2133426e871306021ba43e287bd1e3a0dac7b9879f1a52193c77980b3292505a6000826905e6043409d8d2901660bfc05f87c50f7a3dcc3c581eb0c9d04660008d47053e10bc2e0855f0056300460287330816125c33e841d0e1201d41828d2905e6046417f80b3044608ac11280bf05b21ef41428ed91dca48548f3816b02d21f9c1f888750b762dd2180c00105e627741808d28874702744084383891a1464231434f88ce121c012854f11510cbe36c8d0e86071c7c03343019f4e02bc06142a188de0a8217cc1670df6019a150c51f05410b7626b94b8818b0bcc28880b301890b5e9089206854304fc2ac428191a64c6213bc4d705e61d1a119c139257d084626787c882e31004138817083ff108434886ba80f7261403d41fd94da42d445441a1822e44720bec46b09e2131441d40cb88da07fc05592de80f702ac821405ba03e013200cca17065e284a000c05b0aae0fec00c800121aa3452000c05b0002145c223849301960a7c00c80a700f6155c33c817d03fa068422841fd9a32238446f865282fb006402d807b0aae032c68d8f8908a100062238001019619e42ab807b00b611dc00c817d09260a7c05381fd04521ec42cd9273135e26ac9fd8d0c83fb43546874001819619e42ab807b00b611dc00c817d00023a346a486b31a31000602d8557019619e423c850b253e343c425884f045200047ab417d9a36352c015828b04c208a48d740198aae016c03d80cb07f619e400c8d6903fa351401385fd0422359c92184cd242605f4a62884d0446000c3df907b0185084602d855701960fec03d887f1ad107f6065822902fb016c06583fb0aae01ec0fe8d688033006403d82808033016c2238b93091e01ec2ab80cb053e124c108817d00321684054805f0c1e48bc117c22f036f137410a401988ee032c33c915f003105f602d821108d6111c5c986090c0249442709389091e155c03d847701960a7c24991f710a6212c3e1884500323a6414291b311aa2a140568155036e06b42b985090a2646e42aa8be909b61a8a00cc447172618049c480cb053e124c607852f0a3a3a8c00c828502f9084602d807b0aae06842238b930c020b5c142823301960a7c249807b04221ccc0548619091e00f423b827709524a8415080cb00f611dc8fb88530f8621347aa84471726124c14f87330152185c300848f007a19e496794311d461c7437a8285090509de06591f71096211402d844700f6155c14f8493015a127496c82290a163522119c0cb053e124c02d8447172601ec10887330152)) (q (ReplayFast.packedGroup 6 0x45746f24113804a4c1c18284db0522044a155c061037d0a4601293070f1201842bf81be822711bc148811318ae31642dc9083204e10e46f341758896498c0128423069e3eec0ba41a7804a066c0d380ab19a2059486491450905069e012846f2296009413f80750fe2066c13980e3060a069a089c3e302b2044c66e8514852345146f141a782ca09a40df4165a28a127a04dc09b019b14dc77f809b1a3203346aa90c91a91033604d8d491a3200dc148809b0a6e00dc68c82ab0892121c6b9859f02ca19fc14f8485181230340cd8465096617540158dbd22461ccc3dc87b50f6e1f0c79c87e3008a069c111822504560f7c167860105961994390819d06ca0fb441587e701620332165c19b050a0b2c16942cf890e10fc90180151f9d0b2e138819c858f17b421142ab872a35ca148c5370522359c2248485005619fc47b90670f3205540ac8ed91a563bbc29282850f420ccc6ba8d5f0e2e19a437d8bc68523121401585370cfe066c83690670f3205540ac8ed91dca431c6958eef08661494142865b0f42112c1998bc907ae42120dbcd6b227e35da0cac5c92935026e04d8037033606dc05181950522010c68a4291a27e417468d4195832a010e233935100be121c0214195a0ba06520dbc467033606dc07f8d1b0b3e0a44243867f0892404c68e86690e3e08f4927872f17910a4668d8d1509ca00c499f8839107a19fc42c90990a0a012c367822308961784071831f09ea29020dbc0ff036e19fc0cd80e31daa119c2248487096616448098d770cd2507211ec6ed14d507ee340933a836f03fc33f802b0336112c071818f808e291c76a8799218e35a207fc67f089603c2068c5bd0f39026e08c809b05fe03440b787b51e72145c836845081a30bfc08c90c906b9026e01b90ad03360294071835d0232181c16380d108a203fc1ec827102320b1c0cd84ef02ca167c49c894d0322175c386809a81ff181c1638075024a448c1ec84ee81a312148369067228a1e6c3cc81550b32206c8638fa912a201d433e8269024a0bcca3c8594816f09a4424409b86b205047d488e923820ed41d983cf052202dc7dc4037800200dc04d80d11b2a37fc7148eff21923872068c001006e026c04e80d1200203fc6d78da318820274234844b004a22a421190791ea616042fa90f901d620946dc8dcd0cda1aec17981fb1b8213945c18b850cf6141a07fc09d20020274225802508463d4c2c0937921f203fc234809d0896009421190790bf6137c25f81fb0b023d4c0db818e83f7121c9a8860f087506de8648e8316f6059a0c7d0c91d1d03fe7298e711cba0d546f540d1800200dc1d1809b8952079c41f87b10aad00de0008d191a7600dc04d87b11aa9026e29b80a126b900de0008d3b1a3214dc6b387b11aaa19fc050844b2866510c6ba8d730cd213941558a468003000404d803701a203fc2248487183a1fc428d926281ff034407f8449090e404c77f87f124c6136c0c781b7051619b48648e1f1c4200ac96141b781be08520c7c449163e17d493184db0fe23bfc1a784870dca404c23785bd01e20e0c02f8aa70e621b9c378814900c23d1c129837702ce432470b40d181fe03420b6c229078503fe0b68487089219fc07f416d888e00943f8912504fe038c18283c313c601d201bc09b02da063c6c881b7006e112c0fd41b7a27e365a0c7c18f006e06dc0fdc0e301e2017c244846f0a32118c2de8fb124c62c7c26d861f154e485c3758f4101b64bba0dbc7b1033322dc712418f889600da0bac0c3266612ec30f921682db026c01b81458cfe027c22584bb0187498c2a688a8806f0a8c27b80c301a200dc0a2848508de038c02387991db23b948638edd2516291c32d82cf059600943f88fc724c645449838a4d146a4e9c182855100ea3b1c1b4414588de475c53280e300ea0f0c1348273140d030e15180c301a313243d882a2818713dc012827f00ea2044061803701c6011c3cc90c704e642b450882690785030e012827f00ea0b3c31086290cfa0b2c92c84c50ca215342a880e30df6294c52f87551475026e686859b0896026c24390131a7e19a407187b1148e19fc699409b8b36112c69b87b11a6619fc07888a68087468c26d81b68003010c8058001212e026c03c8145018609bc89f81691ee2111c892825b163e087c2f68229009a1e6c13c87eb03f601d2061d1b708de05147b086b70dea133403c866d03563dc422084db04b605a423e8031008e1e6c3cc8f550f7e3b9432784330bda18042ae81ab04f2440403a869f28420b9c2514001828a425c04d80c30f6200ac24280df0a96133c023913f20ce1e6420f815500023b648498eef01720a140c7823c81871ec48db84cd00560514023879b0f7e3dc4273827907aa01d41799421018626e424140438086172c23380d102ea066468d913f1a2a121c224901302da34720ccc1991a2a2f9c5f283d88333122428c85cb08ce11f401880470f361e643df8ee5238613842c391d50b0a06b4685875f1ec2133429c94210bc6344a0bac0a10b9605d42338195090e112480987b11aae05b403341958f6229c46a841758142172c2338175089241ac02f84890a323ec41ec41758f6200ac5b48d5082db1c7c2ce86ed178503460ca8eff23c241740688d111a2a346c21b8d0e81a3417435385cb089647847ee845d0976) (q (ReplayFast.packedGroup 6 0x1d437f852d01d604cc18484f90086120c284817b026e04144ed829d06823c8a1aac07507aa15fc37f84d702660bcc02180c70a221f14241882102f604dca63434f907e01ca1a2c2b3093d0ca633d806680e7066c03780728613009c38c42f9882e11ea167c5ab0a0108de22282ce80ef01dc11b400b853e002a15ec52713810a76261874c81d3010c074428f945e01620edc519068901ce03981759dfe00ca0adc6e70e21034e198855280e701cc01980e7014e24cc0ad85170f62107c89f87af099e015c069811681cf42b4019407380663bfc01985fd215a0bfc0b787b31eaa026c7f5807502de1ed479c802b004e297402240438dfe04cc2a0885d10c21fa4819800f018100ce02180e702ea01cc14782bd0066112c23281db090e0a740519351096a19ec2ea429da34a076c225848708ca19fc25982bd090a1754135909f00560a743d482851e720114111835b075a00fa0edc2bd0612076c71e403388961194242803304d619fc17c848709661754015909f053a1ea41428f39075a0114719822306b50be672385031c750af670e91a51c3d0a3e0ba804301ce01cc04d8d310056112c2328d3d00a243246638d331a6e19fc24384b30baa0b3c14784d70b262fb45f7848505f211941ac8271057a17ec30a841506b610e414290271dde02e476c810910ba49ea15ec4650cfe4d44243844b08461094769801504a210f427182bd24bd0be6243844b0a1612143e688c30a76219442e8f731db22114325864d1dde17b432b84230ae2005466a428f82ea01cc69e80e7089600ac02481910b1a23ec8c64033990a32240198e2880e7010c073817505f21e841478073069e432471440738f42112c232867f20d61644194802b090a09ac84f9065053a1e943d482851db240cc0398155075a47ec15981570a120ccc02443298cfe392413586691f3a4124719827101c62842147c7a1089611942448e1d18de31ac71086690df200cc1478e1485f3039c0ba8043013634c43d08d3f0896119424490c90cd21be4699828f8cfe41ac0cccbc70dce1c4491585fb084905d60ba80e700860a3c17c832907fe0d548d2819886ab32a465280328653039c0218175051e0be41aa8329234a44fc7418487065e019c38f848708961214135909f0cd21eb48ad87c30bda1974211860123410ca674790d91d0a121c197832886ab394c8d28e5486a709ac334869a85f30be4864809b1aae164c285844b090a01446638d51090e0cbc0338d590cd21c7c16786010cba226444e8fdb10de216c3ac8674865f173c3ff42f99a82352c0b787b5106e4cfc6a284451a820cbc30082ce851f039c0ba804305f20a3a1a7d0c90653419403342f9890a4a942e2848908961e8403385a90df20b02165c511056644ec29d42c188ca2f043738edf0e221adc306428f8136066486485c50912119422584b30cce1e84135909f1f3a456c3d482f90bda40cca1b860d1be608ce26681a08333394c6518c9f006505d60ba80e7008624cc23280a10cfe112c9a881bd286626bc0cc913f0cd23ac20ccc6691d7505d602180e70136028402884650cfe112c9a89279288650cc26b81751ad6331c6bb41758cd21be45da9323178d056e2dd85d10066155a073c0e70b4216bc2cd815b006613220adc04301ce0f0c0ad859b0952135c13880a501c600ac10b8e77127a1ea40f78f5682b712a426b81990b35039e02180e702b608cc26b82170f4a1ea476c9033051e05d48d282170f4a3b643d4903302de0acc267943709050a3e0b783d484670dac864855683e3135c0ccc1990f5205c6819817482b7010c073815b053e12141b585a70b6604c426b802b00ae39dc3d287a91db23ce481988c1008a0304146828f065202c43f940e780860d7407390c905fd039e04d835d0bd217dc26b81f1080212140288271058204341c3943701ce0d640b8823309de1bd43858f3f0a16164c19b917f11d60fcc26f42c186ca135c2fb85e901d21664a1b823309de0bbc4658ebc81d3135c24282b30a221ef481987c701d2428c8488861083610641e287410a8107c6343807502ea09a417986ff0f8a40cc7b9882110c219341c983910a8217c42f783bb0a221434287868506a50666343923100e905d6343890500e9010e165844b02ea14b400082c1219207c40518fbb008606620f8c02b075a43240b3844b028e172c0158467090a09ac84f87ad0f4a1ea47b98ed91e7240cc566804502aa07c48ad864d0cce1bd423f84b2858314b400082cb02ea0b0470a8c6f18d600ca160c3b9069e49146488065028e096c3508e5513ca44fc6f18e4f1f521c3c95e82c123c10d3e7269244859705d4296800102b61ec41ea41758a5a00040ba867f089607ec071815b05950b9e13392330f5a1ea43f79033001b26cc2c1800c8597112c07884671c3e44fc70c848720263884148c6690e3e08f20fdc5cb24f105d629681750001003600685de83e311ac2f681f1245e10a42668017018e424c08b41c78dea50f20bac7af252a05540ba41a788ce07ea0bad24504da01d40e38056828b09b402e4113806e026c0cd81a701c6044c09f8175028a00943f89307060a43243c4816682eb009408981450896498c26d813f13224c1c41687b102ce395409291228227066c0718175028a112c9318025084617d43f884cd004a4c1c08981672192) (ReplayFast.packedGroup 6 0xf2403a417180ea0e640b885370666155c1b583751cfe023c2368241004a22a4114849b0842043477980b3119905c603a817105fe0f5473f81330dfe0314241417180ea05c473f846d04820094337907d0772127c1d18476878b00c427c43b9845221021d1c03100a613e20b8c07506ba3fac26b8171111d0e6603a80551c9a1a1c1cc855706d60dd402e82290f523ce4819937700890e6602a86871c9a01d402e87ad1ee63fac0f883d480b711b4449810d0bfa45dc7d084cd0446016a1cacfc70bfa4f721c9cfeb0dfe0f8c1c8889104463fa453a8ffc872319b47f583e323910dee03a815307c62584818893686d3414c0ab434b80ea15fc13183d4868f3c4c022433588221c5c55043338aae09841b5432d8b8a41aa182c4690669031626b80c485bf1bec37f853081cf005c07380d885b7103c24142d1881e124a163c13109ae1e4c859428f867a3d2a146cf9d0df601d2145d2471e0622c2139c26b0fe9095637c9006845f04944e6419588ce065208ac12d0b56135c08a41758b6e19dc1c1407b80f601d20b2c5d3129a167c2d5852e82b316f428c903525dd04561f193da82273e4c58d40cb9e66017205bc52d0b56054c0d2839b217d01ce296812b033d01c67f8848280df048c99640518f5a3dcca5e4033891214fa015c7b10056032c019807300a23bfc70a405180e600ac0198c7118ea0454012806f02b200dc06582c700a2135c0248ff102ce15fc37f813305e60b44326402b81963bfc08a80cb02b2044c3d88025005600cc21185ed00e2394c8a280471be61e6c7f887bf0fd602dc0b34071804a112c83c84cd00e10456019806f00e6028c11780ca822701bc296811280e312142d58115006601c46f18ff102c901c624285ab022a00ac0198071234e05d46fa407180663fc4038816682eb05bc3d08066819700cc03980cb0f621322065c159006601bc065852d0136139c08940cb8f6205d4019806f0aae0bfc065816582ca059a0bac7b1006601bc03980ab0aae0f5417f8a6d00e209e403a415982ea0562117c44b222d0566015803300e6056422a84c882b308bc019848511ee4894833879b051605540ac8cdb09063ea4147422f845e05d6844805500de05d2117c03300e6121411792a5099108be0198485266a48941458556808316ac0718382806700cc8448040843b16ac50e40b98282470406b80b91059035e06b88e8840309c412a418f888a121c117860c82bf04a413686fb1f1d04f686e843881d31ea43d5850920661f8c78085ab05ba180c0d28075015e2afa073c44508ca3f3c2d68428808300cc02a806f01cd00ce01980251dda0102038c6ff025a16ac47b879b1fb6246410e8542808303a4019807100e601bc16d804102be04f403a81658b5638bc16e415f890a16ac2368ce7021a063c0af81e5022a18c426b922511ee0a343cd879f1fb61efc3f18543018e0b7c84640418b5614b403980e300de010409e8075025a1bfc0b2844724c62c7c48684cd01d643e442f8f1506f628b20ffca0d142a17643ba8a1082cb16ac16e827710c2461c23b4041890a16ac08a852d00e6038c236802b02ca187413b84d7024e469c03a816f031e1274139849902aa100c100848d0d22111c33e9263163e1a2c55381ff0982161c2c7843d08761d9c39380410c2a0d1ca3e82ef050a265c063420180ea100c24285ab022a049c26b807301c60a7c249867d20da48943cd87990f3e3f6c86388590a8628e410088b285b742b403980e300de044c1b59145093609cc7f8807506ea09a45008297a1f20c1435f925881d300cc037803700e603a485683c281d3135c03985af0b4200ac0378051009204f403a813305e64d54063405189ae12140288511023603a2019c0331dfe01cc037809b00660a5c05285ab0a5a038c4a681270bb224dc16d8152852f00cc0398eff0b35063e88f8acc822b045414b403380e6038c037809b006616ac1c8867f031e112452183830a5a0da42428dfb005619a419685d51a5e149402392950f32055476c8ec506650cb62d5844914860e0c3d08237080628d41b28271140e190c3208a4b148a1d843b88615149a29244f783c1065a1f744138a2110260e641a58a30831f01bc019809b0b5601cc0718383031e19a41c9418f88961e840c743938056241c6b5418f80de00cc015818e8723038c037809b0a5a00ac052894d128e011c2ec84470f3219f422890c712a10e0e1c18a4714b612b44a843838cce507425584af12990da60a9819d139e27542568936853b34b42e18d2e83e73fc403a41cb891239e20b7c1270cd21be458d886510c23dcc819945f0c8e07cc063410585661272039c06f033601cc02a803702de027408280251ea622a45369379021a096c225842324c617b42669287090a01440e591791d7a003c3e08860839700fc37f864d11223c042a185410b521444709416f839601bc0cd807300aa00dc14e816f0f660d3e7aa8fea8017199c338800a839701cc236834f00de066c02a8037020a01442678cc7083e1e441a7806f033601cc02a8037020a133c0288cc7083e26141ea80750afe072a1adc0af12e90d5609980c086133fac37f8cc8820b1ec4082429d930a01d2082c073020a04de2258580820b01cc4c2848500e601bc0cd8055006e00ac028834f08da0d543c885fd083e0094236842d099a))))) (q (q (q (ReplayFast.packedGroup 6 0xb460158c2c835700ac0d5416b805605aa0b4c02b02d10b2e0158c20823300ac08c42c78056313a05dc02b01750b0e0158c4c80f300ac03c42bd9416282427d8a1285171c349688605032509de13b81170b3509de08781170b3103960158141054601e40918937275203949898337068225844ad83eb054e02ec4af870d27c5093e38f84810b4a15d2120c69700e908ee0098492842f14b40354035a3121eac3f1803480d700ac035420f94d21cd4533413184ca04c2106c86b113252b48ba80e883ff12ac5dd41f183e2118a0f9c66905e107c635481bf0b09075e14f819b0a5a1c5c20883e720e20da20e4c3351e8e1f2a0dfc5232749050e42e888b297a160c33a40c58e3e031209cd02703921a7a09ac61f0c2e3b4c2f5413180ba3b448f9411582724fe4905835904ea4a343ef82bd08c2409c08482fb153504162438445085503f61368ef681d319a484a40e186b24fdc36040c59f0e26fc1ef8f3b237e0dba038c44b253501ae00c81e700e2008403586590ee60382035c02100e200640f380750dfe01ac15185ab04ee03a2035c133132601ac25180c5043d03a6856821e81bb04d417640718032079c03c802109ae037415185ab00e2006401081e701ba038615185ab09ae1d8c25140dd80f20374251807b09ae04cc7f58309111e142c819826f06b6030206ec4d700f2144408d830900f501c60f983570ca9008600c81e7023204c426b80dc8033006401081630a6e01c4210801301d20a5423a80e100ea14bc99e8a5481d310840098537009e126c06394650a5d031e28982f880e3063485884a8804300640b18019004202bc03880b1831a010a057c18d0b3501c600c818d00320084071804f026201c4a4081890ba613442c9850b23a21204477847080e3012419e8a7a80b7004c2284043802613da01ac5ab03490086010847528ca00d42cc83870f0a13ba01ac131009e19e4858803508f2041472f87bc806b135c8e8844d10c20b0c249402180424ba4a328687006a13bc0eb8450806b1e8c03a826d296207c41f840218d0e519403a86790042166427784d700a61204021402180ea1e8c8588ff3009e008424e83c508f1008602786790b26331c1458476803300d400c802101c601c413c8ff1093602cc057805b066502be2ab866d14220e541b5822913ce18b45034071895201d4092855704c611b43368071015e0e540a140af80ea0dac14b8375037e1e1c4a040718aae12a403a83e3139a224c186836b0452270a010c4a90a6e048c2ab80e30162031a00cc0350042006426485ab09ae02bc3b18070815f132417f85ab09ae1d8c241812723de03a410b4019806a008407180af01623fc4336802101c602bc05882790b56006413080fd01c6008413c80191ee200940ee83950bfa298c1068645075229a207eca97022900665068a1103fe17642e9877d0ed61de42af8019140902c605680fd12de02c2057c0e3004202bc7f8804900a6144415987bd1cbe2a5c27b40af8b3602b41328131234a24f449b80af09a1059633682b7264e198a08ac477041e0d1207ec0ad094d02c60568164815f0e6c478814c804303f403a84c90b560b74430903309ae1d1c177827707aa217405882ff004a11b437f854b00ca0b2c1aa8483015e003c0049143099e12440c485250216118c127802100723ff41af823b114903f603a81151fd619b4445889109ae04cc76b8ee5108e3c04184869905ba113c28884d10b22012439f80fd0bfe1c742708663050a23548e184f6841f3c743cf906c82e327448188a9c818f02b41bd40b180ea090426485ab0dfe28bc1634035818e02c401a88770a6d00d62ab866d04ca26b4210855700aa00f4247844724a200d41b582291e160a1446a8a85279a055424d8f430a5d02c606380b102e221dc17f417190ee05c41078451286e033a107c48f150a0a140bb848f007a04e4336940306b250dc1ae810309de08a41308f6b21f622120b8c4d70c0e19b41c3859900a6144415987c50f7a40cc3e18ed71cbe21843e9845123a209542a0853d02aa235427785950dea16441428405088e2e4c92886010c16182427684eb0cbe0c9438e86170f0502c606380b102e2500c16d41718162500c0b890d905a105c67a587a9206602c4013803d09ae04c410740b181620f5413584d7026252c485984cf0f5240cc15980c1292e120a058c17102ee02c4142871b113502c61328f4b0f5a3dcc77187a920661f0c7c2866d1f3a1be437b86fd21b20adc98482b5044e08a41bc85b30b4e197c74c84d7026203041e08723016242920b8d0d905a20154207849f0cda08a48d28f0b0886127206ecb39042d031e0b880c701ba260c29b40dd804e155c336807504c6013c02a8f4b0f5a1e943d48f9d1ee640cc16f8ee30bda0374210803d0d0e111c7b784cd041f03040578fac81bb3b9472f933f26fe142429784e1092206044f840c7818e03744c182fe81bb01d47f588911e023fa444790331e72222c423866d04c61bfc0cd80dd1cfe05dc2f485f70d0e135c16e83a706aa15042c885a909de02bc00180b1089e142407e810b0e3a0d243318347071d037615989830b31031e03a8135048201942a584d714aa1a5c0138a2f0dfe1ea43d5806729620b1c8198f01099e16442fe82b3018e1504248848305de14242ff818303ba40a406e820e8483) (ReplayFast.packedGroup 6 0x331c7094149891611844d281bf0b1d04b607590868243122c97d4119941a282c27e8a12806711a4245818911e200cc126808a81ef122c04991de8157112ca19409f82da132203dc3db0e590106267913f083d00de1078a6a804700440118037043e010427381e6804700440358011006e087c13e802308de4e9c96e86510856043402980b30f2245dc2fe8169099a0824060803103aa1ef420b878a806f004401b80790082079c786802504fe01d417981e504a6038c15589408083004410b40378022085c0208055006d0106130866d053e00440cd80ab0082079c3ca8075004a03dc668842a8083004414f822904c20e4403d401180820044130844b0452242c750409d800a0112038c2291dfa0302008cdff0022034409380410336112c93184cd02de019c3d08369059a05c2020c01101a201c404e866d0022066c02080d0813b14b40cd809d1dfe0f3a04ec09f0cb21282038c0711dfe37fc1e7407180e23bfc1e4407181a20044336829f033614b409686ff07c6098c7ca839306121e840eb871703910046008802526f201c477f833c80e300447f88011004a4de40388dff074d01c6008802526f20dec068846907710046068801100e214b4090809d02323d4c04e881102cd04861d3809f0941046606881210dfe144404e8a6d04b6009422584230332498c2f68667099a521415440719bfe10da008c0d11dfe01c4336814900223fac44787ed206611a4012822904b90046130866d0452009422584230bda004408c419988960b520a4c42907920484288844b11b501c677f866d053e0c1413c833d01c629b403882610452284431189e681a3015401b8dff1dfe03441e7844b0cda066c0718383148e16dc33d83348237121c28d40d19bfe015401b811b033606640328443004a112c21187f124c617d407184cd09b61a7c06886670cd203c403383690b921c0c81682a1086d03463f880650886009421185f52106112c93184db0bda11a40e2814925fa22a42ac80d1096212942e48369060608f20e2c1e512f6059c20982f1065228a20ccc66d0336066422580e3038a1224a0e859f0b6e0d5a0e2c44b24c60e0c2cf85b7058e0d5c16e8380833319b40cd867b08964a1208dc055006e07946ff844d004a112c211866d04c208a42f68199072a19ec08d8b0c83330fac9d782b9094e1ff413c87e31ee2043481c411b8846066c14f862306c6291a08cc3c906f609849bc85811dc610fc0e2803e82271b9c91540cd8d6e056a04dc09b1dfe046204dc113071e026c2858119089603341ff84e5068200c49bf8207107220f41d188592132046c167848482370464a19891f0731044e1a081990732046413087a10746044c04d945f0b521be44488f0109ae150c093811b090a50dc21c4199813614b408c848908ca112c33f87a120d60e8c37c86690331044e04d84d7082a044c1cc80cd07fe0d04018891f069e1e6a089c0cd07fe046408980a1090a41b42d588630ca9044e08c848908ca08bc242811307461a047f7422f8f9e0462089c34104d204b408940cd819a14b404d40cd823211941a080cd045e082c0508485023209541d187a1071e049c26b8ebd059b2174430903301820026007800922850aa6840853a84ab135c0b7422f873208bc08c844508ca121c9b484b5234619ec2c884cd0746098449086f911223c0433a8543071e4ad40938484845f0e641148119090e028c19783a304c219dc11791a3099a517c44888951e02200412a867505720ad4288838f07ca0a1421c841502f60382117c119090e0cbc1d1844508ca0cb41c782370c0212040a1871f276505c61d3903b06d1049611783e301c60d9409289cd08220c344e182fd139205c420683cb079a272c4e383730552276c3bb89d682e308bc071812506ca0f8c4e6830d138608a417e806b126e02ac1b684110daa2764166817109b6070c279847713a644fc27e83f10b7e2752166c4d7086a13fc27d836b088e27544e985bf09e908be071836507aa049414b92548267038c1b292ad059a08bc1f1878907a902461b28413055602441a5841d024a04cc2b98c7f095220bc268913f038613da20ec0e305e6225c92a42ab8546087c071878904d20aaa089c11328bd0d869c4841c84cf099c1b044ad9406413450240f787c608a415c89010ff100ae007845301ed00860158020895700ac28344a78056156a251c02b0cd5126e0158c16893300ac61844858056343223fc02b188911ee0158c4688eb00ac6c444718056361222ec02b1891115601585b4889f00ac2ae4173805605ca226c02b1b5d110e0158c2a888300ac621443f805635fa21cc02b1a1510de0158d7c886700ac6c0442b8056128a214c02b1af510860158d86882b00ac6894403805636e21ffc02b1a290f9e0158dc0879f00ac6cd43c9805636721e2c02b18490ea60158d98874f00ac6c643a3805634721ccc02b1a210e560158dce871f00ac68d4387805636d21bdc02b1b1d0dd60158d94854700ac151436f8056370a1b4c02b1b610d7e0158d9684df00ac137435b805637321abc02b1ba10d560158daa868f00ac6c843458056371210fc02b043d0d060158d0e867b00ac6c543358056369a199c02b1b3d0c960158da2861300ac6d241e78056079a17dc02b183d0bb60158c5085bf00ac62542dd8056314a16dc02b187d)) (q (ReplayFast.packedGroup 6 0x19243e18f9d0dfa062c0b2c8831e9a05920e2c0230136013c7a587a5035a143472f82650cda1eb47c281c91ee619243e18f9d0dfa07141de83c106f2197a0e4c287044e0ad20e2c1830046026c132866d1f3a3d2c3d68f850f863dcc32481c5104e3d34415888702ca0a9c8704115801a0b7c23d811508410716336802301360cac7a582650f523ce47ce86f907de08b402641ad8046060c14f809b04ca19b41958f4b0f5a1e9476b81af1ee619247ce86f70dfa06b20e0c2a7036906f6184800d067906ee01f800d06f506d61f492f30f9105963368165056e0ad423e9416835f026c17082e508fe0b2c168849b001a09d41ac80a312f106b63cb818b90f617ca0c1c023234a026a0c0c547115505ee1898321047e18da0acc677272904e65c98f40826f16f489e83ab13bd041e188831d063e1e3448440d981e601aa05ec44b03f5023e232906a801b02f4047800d026e026a006c0bd0b8a122400681390a4a05ec2c580d904ca19b41958f9d0df21e840ab83d7020d036605e800d01b2023c3d08eff00ce41941e74139801a03640478139081e10da09cc0bd0b8a119409c844520d6199c006808f04ca3e7437c8159051e003209cc00d011e04e47a587a92066060415984328303003433682651f3a1be47a587a5009e02f40478e5f0a2205663d084748273003402780d9017a023c21b83550a22397c42e87a11009036605e8465030502f610b800d811e0034011809a801b02f43d080d9017a023c24b807514aa09b43d687a90fde40cc0068447135a05a2006c46b001a184c10f410584ca26b40b4846b0f22111c173821e81df00440f340d9811e079c3d080bc81a714642448fb10ebe12fc35140bd811e02f406981e70046023c06c863d0d12026c2e080bb0cd203bc100824081df026c05d80790d06029c13289b51f3a1d3c3a486fb134226ec03a83fd0dad036604780bb08d6023c04d81ab089e19a406c869700ea125413884db09ba04e206cc08f013601e413280d90519034e04785c501a6119c0e580ef06160c54347805f058e1b5c39581bd0e7606d497740ef8b8a119c244851903e2072c7d886a1028e04140a884f302b20c7439540d388ca023c1ca80ef0306034a077c08f08e250dc20180110d2e026a069c08f089a004404d82651e961eb47b98ee30bda1ea481980ed089608cc30640bd811e02f407780d3072a072c2e28285244e19a4008809b030211340c1c0a10cfe06f20c0c3951e9609943d68f9d1f0a1bd425582b7056a0f7c3a78229098e09d419240d383961714244808f0a32118c0f8824501a607e49138181097e12540a84181905a122497781ad1f7611240ac4151866219ca069c1cb053e0a4c05080df0e5612242e285191f62478435081db02b2051c06940ef817a0a14047844f0356079c05d85190b82008c04d86690d2e01d40a38495286e156437a870703b6136c251845f091a3e3c0b4826b0062084c10f8601144503662e08519028e156437a86771f3d02f6047845708b2116c23291b903cd023e05e808f0719035627080ee817b02f4047849100d614642e08f81237211ac375872b063a3ebc01e84f31e82154c24a8330817b0fd4035408f81b202f406f808f060208a417582e90cda035422d846d04b2505430340d581aa247403540d581aa02f434e83190b8e06047b6824511aa13ca06ac0bd01be017c17582e9011e171c06a825708b612e4130830081ab02f404785c706160c5c06f829f047e017c17582e904ae116c25c8301045219b456b40bd811e06042e393f3092203640a8806b0a323f5c0c19465035e0a0c1a580bd0672035420989de81ab035419b88a4817b062c04780d9092206040358fd728ca06bc1a5828300ea14640c185c71fa202f476393e700364ff412691b8817b01ac05e836683170364248818100d614640c185c71fa24fcc20483d1114a062c23581c0817b02f41bb81bb0eba15444ef41af830203640358151011e051c386840524424c7490c9367076e0ec412188d482a303640c085c7232201aa06cc5c70cf6119425c408f8302171c9f98491011e03643ab80970e0a062c90781d107f2073c2a48183012e45ec00e80150036433c0c5889f288e20748008337040a090c13a88f102a1036604781af0302171c9f98491004e01ac7e890ab0e4a03645b881da81b312fc06c8f41063200e40ef41af80d611ac8bb408f8302171c8c8808f22f6025c035408f8b8e0604248858708b21624047801d0a42148c7b6919123aa4fcc0d78a2b04b106be01c801d002a01f40d7825707a60ba42fc8a56835f09d403584b90eda05440e7408f802a023c91a41998d5e1c420b7c1af195d05b623286ec80df071473a835709d205b472580f300ce08a40cc8eb3006201143cd8cdb02de01bc6bb416f8896024c58f80f70c4605ba0ccc35709d203cc033844b02da392c0e28e7500e238b46bb40718452097c091932d0f5a1ea43f78f39206601140388005099a07dc2f691f082df038c49d416d86ae13a40b680f300cd05b60cc8eb302de13a41ab81c51cea08a4779879b19b6112c0908ebb1e9605b46bb419989d20d5c04b91e103323aea0e2ceff09d106661ab803d09d2025c2f288af1c2605541e341718c1e108a0b6c3571d66105c73f816d0a220acc9eb87bc82df0d5c02780531aee39fc709416d9c12) (q (ReplayFast.packedGroup 6 0x2e40ab4023801e0154243844508ce028c25b823700be183c0c74001801e00b40088445090e00bc233852d06be038c000805520260ea438f8669047a19fc03c80a30da2255a008c02f005a00441af913f068d00460088031004644ac04d4011805e038c016852d001e0044091803581a2026a008c00f1dfe0ccc1b7844b0022108c3068b1f002e133404d902d04ce10cc1c38533028206547968833068900460078eff0666112c23385ed0022026c135803f05ce3ddc21983870cd206541a2402f805e00d400780371dfe0cca01bc00f0b96066c0168467090e111425991a31dfe404c03c81bd011e0cd2017c035005e003c2e58467006e121c22284b3234600bc01a8059006d023e2ce871f0da23c5c5304059801e172c2338445090e12cc02f805880f31114243843d087600540b8405989ba046a01bc52d033600041aa825f006e133400785cb08ce19b47a58f9d0f521bd48199363034210ca01bc00f0896172c233918f245e045c2f69148806b14b40cd8001005e003c016913f06d23bfc184825f135900be007867f017a003e0168023013600bc137800303ce06ac227846b001e01e4053800b1e961e947728105267e01d40b4851d0af202ec34180c4801f008c04d803500ea016400786970175003e00181e708d600bc2e6918f0856008c04d811d028a1e94137848126f6003c3d490330bbe00da02cc023013601d42668a550f5240cc4d98037a15a087a01ac00303ce11ac011809b005e013c13781ab089e00d435a85790856031c28e8168806b000c0f3802f089e05e413780bb0e3e000c0f3802f028e008c04d8481085600d426684a3016603043de8f1d26f61eac47c805d04b63e6a01ac0230136013c137842b018e05a405d86690006079c23584a3006a45dc10f40358046026c00181e704d63ddc2239198805f000c0f3802f00f200dc03a803501ae10aa01ac0ed006900de01180a50546026c1378365025200dc215819102ba052c4ac403f8d5a237201bc2a30046026c09480a504de120400181e70a3e09b402e87a5006e038c02788d90fd200fc9d08939111215b44ab403f82aa036c0658561129500de151826f0902008c04d80a5025209b402e87a5009e038c46c87e9006e05540cb80cb07ba158c4ab40378546008c04d812904da017401b826f014a1eac3f1836501c640dc2b5856d1296255c7b58889155900de01180a5222900d601182a3013609bc899842a805f0a8c137802301363d2c3d286ad08561eac3f1829f005e179c03a402f8046029404d800301ca079a016c003005a008c04d81e7001a0a8c0d5844f1ef61ea479c906d07b205a2016c00d000600b4017844d06ea1e8477f8395064a004433683eb04c208a404d8f0500b100be016800d0006112c7dd80d1014500b6244800d0006004404d80ff0cfe1e8477f844b005a0e54192866904d6427c86d8f9d0f5a0f9c37a8f730c9217b4211860d002a10f4071857b09c600da016c67f0896023a001c0230136060c016800320ca0452016c02d000714b4035818300063bfc0c540038006060c011809b0cd20cac017826f007e0c241b482390cfe09ec7a2803506bd00be011809b030600bc01ad18902561eb43d58f731e0252f458d84cd0bda14b4035844b0c1900be00681bd1dfe0a8a016c0230136419400181830046026c05591890f5a3dcc064802f01fa17bc06480ab23121eac78087a91e7204ac2d58035009a011c10e80dd0caa0efc112822b005a143c10840c982d611fc3d082c2805f008c04d8183000602ac10e809b015646243d48f390192089401780448193026c055812b016a0efc01a40b5a3121eac3f187a91e721eb43f7812b04d60014022822b07da20ac41487e70b56069406480b50dee143c43340b5809e46243d28529025609ac05a84d524d102d6135804f08a614343c581d903d621e437e8742815702d4137835706be02ac1b440b5801a0a8c3d083a8800b001404e822b064e07d204ecb3507d9000e0c1802301363d2c132866d06563e743d687a90dfa1bdc37c8f731f0a1fbc79c90330c9207240018f8d25ee08a42f782b50512045405a809d03e902d607c812b036a21e426980b50181045622a845d0f420bb207cc32707de209c07c845d001a0bea07cd2570089000e3368023013609947a587ad1ee619243d28ed70f863e147ce86f906560a7c0c181af02e6000c20d85dd0bb6062c0ee80f9037609d40b28285241609441a481150a22047c8074115822a01220b2c66d26120adc0b2865f104e46b207cc09b1e961eb4132866d1f0a07243d487c31f3a1be437b832b053e013c296819b0256028c07c828526120adc32f83e10e4623443f3802d0f1e032401a418b843e0c243d0833481f303e477f807482e7026c14f852d0d861b1424c845d078a197c006828501460bec09580f9a41609d4a4e40038046060c14f809b04ca19b41958f4b0f5a1e9476b81af1f0a3dcc3248f9d0dfa013c0d6841900060ae415b822d051202d407c878b24ae062a07cc023013619b41328f9d1e961eb47b986491f0a072437e82e3110217ca001c02301363d2c3d281ad0a1a060c14f82650cda0cac3d68ed7035e3e140e487a91e723e740e2812b07c20fa40e582a703824bcc3f387d9008a000c0e88815071203e40b941d1825600d20e5c2650cda3d2c3d68f851ee6) (ReplayFast.packedGroup 6 0x16c2718311047e18e2015c00f0c6618bc10d86d5047d004e00080950846112c306801f0d1603ac03d807f002e3bfc04b809308ca122c3ff940d1e56017c00990e914661ac42718199067e018c231824d048a50b41bb83af029a3a4455840138cce038c017802b021a054c90b8001001e3cac14284cd219a12fc9998311063e0e5c93a84df172608fc02183590d7e180403783af04b6004a015c001001e017c795801f0d1601fc0718a9902061afc35b9217219a0e5c015824300060e12017c00101c60534748812d08c60a6c122824d242e12fc93a802f00062a3204ac00100f6024c01640878c6618bc1a18a3280f7112c58f807b1f7600b203dc0010916119403d844b0c1a12dc33d811308460054764805f002e2c7c77f80870baa15342a2846301320934191810909b1021e0008ec90916021c2e585e5037206c40968463049a09141d9800315522572042c00111521534536800d1cfe06c40968fe480f70004232852a80ef00042328099030101c64fe89f513e627ac2b282811d4d000e007800280c7130484184de80b7000422291f1219a494202ac001131a01ec045404b92a6253427e894a80871b6c02187490e7a1d545d9404380861d143a78be080872ebc39b8bb08027004c01f86db00861d2439b874f1761004e007806300ce004c15a4043801e165c2d28e29026234ea01fc00f00ce01bc1148e211ce6074c6a6402f801e0ecc9af83b48057000403f92f48043003c9324013801e019c3fb88471d31003e0008021005e00ac0068577001e127404a8013052a42c403b847907e200c4021827100ea21cc3d687a91ee63ce40f684e9081619f401f404380020084015800d005e15dc03b83f1052a003c24e80950026010c03a88730f5a3dcc0f684e908165322021c00100260084015800d005e15dc03b83f104d60a5403580950802016c04d814728f618ac31684e91f362d3c3a98b40805700040178043005613dc01084d106c20a7c06f83d900d5010e000801300aa00bc0c6402b805e10bc0258001085e00bc042804280430004010802b014200bc038804280430004015802f0026028c1b080a504d60082052c0a1005e028c01580b30026003c08b806b08d6144c3fa8b3b0f5a1ea41a48f732066030405f84cd05de45dc23b85df00ea10040a392210762071c1fd40a38142004c02780c680570004858802a80fb00047b5807c8057000401780a100e2157c0158101078500ae000802f0026028402a800f04d6427c3d28ed7280209dc071802b02aa0aec47340a1801e00bc00980a109264cfc41a8cdb215a09cc24f40a18002003c017801300aa0634379409ba9460002047c71f00b2283a042c0130222434a03cc001091616f428c81f080e344cc009405b80020a5404a9424804301dc23b4013800203cc00081630002004c0078599015e003427785130cfa1654010820708a1004e038801280970004007823a80270084009800100421144018800f0b32003404a84ef0a264cfc41e9099052a081c2ca840b007f0b64111804a8043000401f8095015d006618891308027016c000400f800200bc0078e7f00420004042800f801e01c4047400f800201f4000809b0032003c0098407030a13c4866868d0d2a01e44e287128027000414a801280f30064017800f0bae0292009c001001e3dac00c802f0bae123c009809b053e037c03c88d509e243340c38ebf0146182c4d380a1014b11ac6f640a18d2a1a3400c8713014249b2051c001088e2e4a050c6950d1a1c4c1ce853281370364000401380260002047c001005e02c200cc02f00d645540178019031a000200cc001052a000428f8019005e010c24791b902c6166c2b9829f01be01e446a8187011e026626e88a0811f11ac14580750ca629543d4903322ee0f0c1799377075901f6223925080330004017809502ee102c00c813b0b9a073a03cc00106220c740c2876e8027004c1b0407182c6000202cc71f09ca07fc5e8403f9dd6000201dca6114be1ce451b401d800200b404988a9000200340168093003a410c0a7403792a22514158893a806b13fc4a9402d801a00740a68e9101c600b200ec001001a0624162852508ca008c00e80338002024c019402f81e6000200ec0e7003900b622589ce8047000429288ab031212442ff858f0292170c1eb881e803b267ca6040119aaa019c6ac85b12115003e0008011003200042488189001d00460008011052a186a008c00101fe124429281891f6a0b14006801b002a0074014803d007600e4a60810b021a0504008807d08d624740f18043105e15f4125842d084e08d43108aa705a622ec1ef83f702a216440d4909b0fc10046000818909224302007c0992181000e72682d6800300b4000800f00060d6c23280ef013644fc1f38487088a3bfc19282e704d6427c3d687a90f561fbc3e18f390fc6008c114801104620112011c00f06b644fc1f3848705b61104226867f0416028425983750baa048c81b8ff90e660efc0b0800504320112008c00f090e1204038866d06ea1974197871f07290006007852d006a00b401780110002003c0718023088a121c0d384671dfe19fc2598591006e0c2403781231ef609ac33487ab047a3e743f18739035100de0078011090e119c222802d005e00040718023053e037c0d38291066a048c0e682e708ea)))) (q (q (ReplayFast.packedGroup 6 0x122c3ff87330012005400282290a5a006400185fb033617b4071802309be44fc26084c30a6a3f9c1308127053a1f8450380b7139d00ae22580150012066c0718728804708a46b4826109ae0c6a010c0030c2a112c0028229002a066c07189ee803f001400c8eff089600540cd801f1a9a19ec0718020803f000400480150b56000c29680050bf6112c232848b0e660fac33b86f902b6007c4d884b10581007e000800f002a066c232848b096e29a42398baa8013000400280191dfe112c00a819b0916002400f8d492026038c0ba8d4c803f001411482610012006422580150336000c2f680e30022056400f8d750cf600863368a46803f00540cd80e30002122c2259013000a098400c801f0cee008200fc0010916112c80980030bda00141148011003217ec2fa801508ca0ae41f58c151826420c2318099204e109c01680171ad6132c06a906c80231fe43fd87eb1ac5002600f8005801e000400c80030bf617d477f844b002a119424580650022019c809867b0ffe1e840bd8591000a35547298e8f004609ac09181cd24a2032c6f98f6b02aa04f4a16824d11a900160078073005e0014007802b23121ea481980090f490016000800f143a46243d587e3034a0efc78087a5108a0f7c2f6887d00ce2e4c928861109c200142858ce30dea1e0438e84810ae1001600791890f523ce43d687ef1caa32f4660826b000a02d41128044805f003c0398d5723a22174430903300130024301402ba5023a12011c00f1aaa394c86d8e828023004401987c51ee600ba008c001001e005400185ed00323bfc0158d410022008c0f9816708ca122c2fa85fb00ca2fd484184630e6600ec6ab824f144e348a01dc00f0002119424580030bea17ec032801917ea420c231844b002a066c07885bd00f2038c30f860f01a6041c09c8136806700040078015000617b400c8eff005635042258011004607cc0b38465091617d42fd806517ea420c231819b0132109c00b91c11a46043c12790091aae07bc07880e30c4627ba017c001001e005400185ed00323bfc0158d410022008c0f9816708ca122c2fa85fb00ca2fd4841846328ae1bd404c877f25a244f40868d23039a355a015c001001e19a400185ed1dfe0064008802300ca17ec2fa801508ca122c0af81671ef61eb47b994570c921bd41358c910246420c231809925a244f46f181cd1ca9008e0078d5506a6394a008c003002a17b400880512311004639980030bda52f44488f01001e00642968015033e004200cc001002a066c04988a9089603dc33d846523b6498c2a6802a802b0004232848b0046025c00a844b25da021493140158002122c2328023001a025c22592ed0b9e015400180810c3e048400c8eff0bf6188c307815b17261b8c00a800f0cce00bc01982291aae023c03340339a9601646a6402f801e3e646a84015805e35a46b38d6b0df2050c4888014805f2c3c5898b1116121cd4272806e8047003c00080230126006469980030bda3bfc9008d30805b00040018b93234618544fb40238002119422591db091612dc33d8023018600ae2ea803303f9008e000800f0896000c2458465096e183c5c98eff003234c46998d37045200c40118f57111d008e00780191dfe34c469982f50005006600c801f800617b41a840198002006404b8001001e000c77f8e15213e1eb47b9826b089617b424586490cd2019c3d090131c56469471440198032000400780030bda1194245844b1dfe12dc70a86670c1e19ec1358b9300ce1924712888b112a3d54018847d1dca3f8c106843100ba38ac2708fbb0046200a00cc001001e003400185ed08ca122c2258eff0bf60cbc25a84b70242019c02a85910c1e056c5c986e300323a0c02c8e8e8033003c006804f0df252f444580150ace395200ac6f922861c7c49a4013905e0002001c00100f6025c245844b0846183400a8013011a000c3d090130cf603ac8cd80e3060d000e000844b0c1a108c00a848b00260234015927f08ca01ec04980971dfe000c00c84dd09b6007c0718ed3005a0ba404c817f115500b6007825113020a0c18c83151146064a00fc321008500663638a330616006404c8ce080070004232848b00561bb421180150026023403d8097089618342668eff01261a2c00f85d5281a033402f802d21d218ac51986b109c60cfc00c84df00c6118c01783f306b2092c001819d151900be2ea80e302a603ec1b2920904b600bc01d803f14de1d3c51e403f8e6e1d1451d402f8baa00fc038402d8002112c015807b012e1754245860d08460054009808d01c6024c02d802d005e053202dc0010baa3a44017c185219a485a016c001089601ec04b94288057000403d8093005a0004225860d08ca136c26e807901e22474366805f204d004e000844b00f61194245807f0026404c01592ef037e489a015c0010916112c00990130c1a01ec232802b005e016c2588545290e021a02dc001005600bc03d809701c6112c306933308ca503431d8135242d00be000848b0896004c809860d00f63b04043805f096200bc187821b146618d2017c44b0026183477f802f0087003c189823f0d9500be00084dd09b6119424580770e6100ae000844b0c1a004c26e84db091649448dd821480270004007844b0c1a3bfc03d80970d16025400984b10baa00ac760822124a2) (ReplayFast.packedGroup 6 0x11ac13a81dd0296007c00589510a2e45dc3098a7d0a9a18a402540118a5a00f41b283ab07420e6c1d28955128a250c4a086ab0dba0c9c1a688171032201c46482f70e0208a433b874b127625443158952801b0004003806f08d6038c49b82770a3e003401e91c1048e3ea400b801b012a091400c8462801b001c000806f01c6096c006893704ee01cc026879b19b600440918517009d00460048f4b0b35003600380e3000201bc49b800d001e166c4d6851709ed003e003800101c601bc49b800d04ee01cc091851700a50036004822906ba048c04f4001800e038c012930700ea22d414b8011001a004c000800f013d004e003800d115222d4012930700ea02d41e1809124c6189c92c400180ea11ac4f489c306fa0e2c1b889ed13f627ac01f82c904961ccc00080a680230094235806d001b00ec09f810d000e009498388b501620a5c03a80e300120034270801d07c60054052803f09ea3d042df802f13be0184009894c801b22d4003846b01c60034000813f021a009498380b1052e01d4004801d07c60054005801100b21dec3be804b00c2046200ec04909ee027c1e180b300620afa00aca05143e018401582f30785004603a8009014e1ccc1f2803f1471003600380e3001a00941248061048a025401c845f005a4c1c03a80090fe2004426d854d002a00ac025833f0145005663f8573204d0046030813f24c6496431086250c4e00dc527816f0b7e0202006c0070c7a009498388b501620a5c03a846b01c601a4010926324b2189415e4007801a145c003400d88d602840038009001a45dc00184cd00a6009c0018f4b06a21ea42f68f39009a2cc4111812f1f4601d2003c003001a002c050800900aa001c114835d07e23d2c89f87ad08ee1f0c00a801d0136024c3008029050a120433040078006003400580a10012004400e804f04ca3d2c4d687a908ee11e479c80511e16011403a8285000e008c85d849280230154001800d00160284004801109de0d740278261002a026c049860100520a144424029801a019403d8077008d0046008805500060034005800904ca3d2c3d687a91f0a3ce415a8045050a00a4032807b013201dc0d98117008e485c4e1862b13ad004602a8003001a002c23580a10012021c00882651e96045c3d48f071e720a14022802900e10046001800d001600241ae804f04c2024c03c808324fe0a1421282b50bda004202ac0030142002402a835d001a08a4223804e80ab000c13290e3135a111c23b4053819e1142028c12f03c1013e277856908a100ae00483e31289007e015800d003e01d403780e3005a02341218035127900be006803f067e01fc051802e80430d94010404781b605f2020c01f03b500ee05680a8800b001400440238046038201ac263001100be00f8fcc8017002c004402180c204fc2a88a1514020dcc1bf84ac8027252c7a0926324b2252431280348013000c035800300120144009804f010a0084011800d00aa025c047813b11123dac01780750d2e04bc03385cd0add00be001800900a2004c055804e8027000c0358003001201440508021001a01542898053002609ac017851705f200ea009c00301da0024028800d00aa120485d8f430fea105c0aa87ad00761f0c044828501d2029c2238667280a026a004c00300d6066c07180410336000c009806f0042048c49b800900aa153431f40418006066c009806f00420024020800308d645dc017805b01be0074041851d237209ac122893c802702b400180410013000c0048013015a00ea009c0090026498c92c800300ae013c059810f00a611ac0cd84170062011c3cd879922ee189c31287bf1dca00bc07180c103d227e49bf40138006037c02d80128013000c02d80df0026000c0cd806f0042015c02780b3021e014c235805d00c63dec3d28ed7011600ec03c81550011022e3d490331e721e940018417006201140f49177005d015e23580010006066c02b806f004a022c9d38245015d015e015801f011a093401640098222015c3d587e3034a16dc0d187a9206602cc8cf9009077603d4193809d22550016132859a8007000c2f6800906a20012007c00f0249027e007809e8003247400040b5801e04ca020c00f008102c6007834a815f186c00040ad83860002055d3ed000102a654b8000814f003c05440a5801e0db2051c00f0405019e007806681431b4c000409b9726000204cd0df0001025ea088000812b4eec0004093a4a20002047d3e700010236478800081174444000408991aa0002043d3710001021673f8000810746cc0004081801e4c3203fc00f0ed101ee950800080f322bc0004077a1a20002039c831000101c6044800080df003c0564065811a000201cc0390001018e007855480bb003c2a7405b801e152a02cc00f0d05015600784ce80a3003c264404f801e120a021c299000100fe0078410807b003c141403b801e107a019c00f047d00be00783d4805b022c000402b83120002011c1770001008600782fe803f1244000401d891e000200cc0830001005601e800080130004004852d0006112c00a819b08ca122c01080191726183c259801d0ba90066004852d003a000423280030bf6122c004852d0042056c00a85ab000a007c11480190896066c2ea81b7281a187c311816d13290086000802b0896007c0108b930f42)) (q (ReplayFast.packedGroup 2 0x8a4132835c80230004003806f01c60024005893d006a01d4006801112a2017c235862d0c4618ac30c809b084a136c2a680412439004615682af054a24ec4a2893f0676010c019400d927a002401381dd001a25441578945073e2a7a006c0270bfa184c3168fa28017001c00480e3000201bc0068011004e) (q (ReplayFast.packedGroup 1 0xc00380e3000201bc005893d006a001403a8009126e003c13b8073238201f4091804e80130004003806f01c6002c49e803500ea002400680111276) (ReplayFast.packedGroup 0 0x300d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34784 : (runProg 6 (evenMask 217) (s34784,get4 s34784 0) p34784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 49] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h36 h38 h44 h54 h55 h68 h74 h85 h98 h108 h116 h119
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u12 := (R u44 (R u10 (R u4 Z580 4) 10) 44)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u53 := (R u55 (R u54 (R u37 Z2703 37) 54) 55)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s34784 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3551,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z924,(R Z4953 u12 12),Z924,Z924⟩,⟨Z1646,Z6069,Z1646,Z1646⟩,⟨Z2594,Z7352,Z2594,Z2594⟩⟩,⟨⟨Z343,Z3783,Z343,Z343⟩,⟨Z1138,Z5085,Z1138,Z1138⟩,⟨(R u55 (R u37 Z1972 37) 55),Z6319,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨Z2905,Z7652,Z2905,Z2905⟩⟩,⟨⟨Z656,Z4263,Z656,Z656⟩,⟨(R Z1356 u74 74),Z5368,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),Z6653,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,Z3181⟩,⟨⟨Z759,(R Z4811 u8 8),Z759,Z759⟩,⟨Z1514,(R Z5616 u36 36),Z1514,Z1514⟩,⟨Z2421,Z7059,Z2421,Z2421⟩,Z3312⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3603,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z980 91),(R (R Z4981 u12 12) u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 Z1755 98),Z6113,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u116 Z2685 116),Z7410,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z399,Z3824,Z399,Z399⟩,⟨Z1202,Z5146,Z1202,Z1202⟩,⟨Z2042,Z6378,Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z7711,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z681,Z4531,Z681,Z681⟩,⟨(R u91 Z1391 91),Z5394,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z6918,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u55 Z3231 55)⟩,⟨⟨Z793,(R Z4855 u8 8),Z793,Z793⟩,⟨Z1540,Z5734,Z1540,Z1540⟩,⟨Z2443,Z7087,Z2443,Z2443⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1069 85),(R (R Z5013 u12 12) u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1815 u97 97),Z6146,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u54 Z2766 54),Z7462,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R (R u10 (R Z481 u2 2) 10) u12 12),Z3868,(R (R u10 (R Z481 u2 2) 10) u12 12),(R (R u10 (R Z481 u2 2) 10) u12 12)⟩,⟨Z1235,(R Z5276 u36 36),Z1235,Z1235⟩,⟨(R u121 Z2096 121),Z6475,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z707,(R (R Z4738 u8 8) u12 12),Z707,Z707⟩,⟨(R u91 Z1428 91),(R Z5454 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2354 u38 38),Z6947,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3272⟩,⟨⟨Z817,(R Z4901 u8 8),Z817,Z817⟩,⟨(R u27 Z1560 27),(R Z5772 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2465,Z7139,Z2465,Z2465⟩,Z3415⟩⟩,⟨⟨⟨Z287,Z3745,Z287,Z287⟩,⟨(R u54 Z1108 54),(R Z5041 u12 12),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨(R u101 Z1901 101),Z6263,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u55 (R Z2829 u53 53) 55),Z7521,(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z4011 u8 8) u36 36),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5333,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,Z6529,Z2170,Z2170⟩,(R u57 Z3118 57)⟩,⟨⟨Z731,(R Z4757 u8 8),Z731,Z731⟩,⟨(R u85 Z1493 85),Z5508,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2383,Z6987,Z2383,Z2383⟩,Z3293⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4927 u12 12) u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1614,Z5872,Z1614,Z1614⟩,⟨(R u121 Z2516 121),Z7306,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,(R Z4957 u12 12),Z932,Z932⟩,⟨Z1651,Z6077,Z1651,Z1651⟩,⟨(R u116 Z2623 116),Z7369,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3789,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u55 Z1157 55),Z5090,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨(R u101 Z1986 101),Z6327,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2931 121),Z7661,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4271,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1377 27),(R Z5374 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z6688,Z2276,Z2276⟩,Z3196⟩,⟨⟨Z765,(R (R Z4816 u8 8) u36 36),Z765,Z765⟩,⟨Z1518,Z5636,Z1518,Z1518⟩,⟨Z2431,Z7067,Z2431,Z2431⟩,Z3316⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨(R u4 Z1001 4),(R Z4987 u12 12),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6122,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u116 Z2690 116),Z7428,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z403,Z3837,Z403,Z403⟩,⟨Z1208,Z5165,Z1208,Z1208⟩,⟨Z2053,Z6383,Z2053,Z2053⟩,⟨(R u57 Z2952 57),Z7770,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z685,(R Z4575 u36 36),Z685,Z685⟩,⟨(R u27 Z1396 27),Z5415,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2322 101),Z6924,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3258 u119 119)⟩,⟨⟨(R (R Z803 u8 8) u12 12),(R (R Z4859 u8 8) u36 36),(R (R Z803 u8 8) u12 12),(R (R Z803 u8 8) u12 12)⟩,⟨Z1545,Z5747,Z1545,Z1545⟩,⟨(R u44 Z2447 44),Z7107,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3375⟩⟩,⟨⟨⟨(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36),Z3670,(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36),(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36)⟩,⟨(R u85 Z1075 85),(R (R Z5018 u12 12) u36 36),(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u116 Z1850 116),Z6151,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u54 (R (R Z2776 u38 38) u53 53) 54),Z7478,(R u54 (R (R Z2776 u38 38) u53 53) 54),(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u27 Z524 27),Z3879,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1242,Z5294,Z1242,Z1242⟩,⟨(R u121 Z2109 121),Z6491,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z717,(R (R Z4742 u8 8) u12 12),Z717,Z717⟩,⟨Z1447,Z5463,Z1447,Z1447⟩,⟨Z2365,Z6953,Z2365,Z2365⟩,Z3276⟩,⟨⟨Z824,(R Z4908 u12 12),Z824,Z824⟩,⟨(R u27 Z1572 27),(R Z5785 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2475,Z7147,Z2475,Z2475⟩,Z3427⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3750,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u54 Z1113 54),(R Z5052 u12 12),(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u101 Z1935 101),Z6290,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u55 (R u54 Z2861 54) 55),Z7538,(R u55 (R u54 Z2861 54) 55),(R u55 (R u54 Z2861 54) 55)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4069 u12 12),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5348,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2179 44),Z6572,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z735,(R Z4777 u8 8),Z735,Z735⟩,⟨Z1502,(R Z5544 u36 36),Z1502,Z1502⟩,⟨Z2392,Z7004,Z2392,Z2392⟩,Z3297⟩,⟨⟨Z885,(R Z4939 u12 12),Z885,Z885⟩,⟨Z1623,Z6038,Z1623,Z1623⟩,⟨(R u121 Z2532 121),Z7312,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3579,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z938 27),(R Z4962 u12 12),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1656,Z6084,Z1656,Z1656⟩,⟨(R u116 Z2675 116),Z7383,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z382,Z3814,Z382,Z382⟩,⟨(R u85 Z1175 85),Z5115,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1999 101),Z6356,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2937 121),Z7677,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z673,Z4305,Z673,Z673⟩,⟨(R u91 Z1381 91),(R Z5380 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),Z6889,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3205 u118 118)⟩,⟨⟨Z772,(R Z4831 u8 8),Z772,Z772⟩,⟨Z1525,(R Z5671 u36 36),Z1525,Z1525⟩,⟨Z2435,Z7073,Z2435,Z2435⟩,Z3323⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3620,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1016,(R (R Z4992 u12 12) u36 36),Z1016,Z1016⟩,⟨(R Z1787 u36 36),Z6127,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2695 116),Z7436,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3854,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1219,Z5177,Z1219,Z1219⟩,⟨Z2057,Z6458,Z2057,Z2057⟩,⟨(R u121 Z2975 121),Z7786,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u10 Z689 10),Z4659,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1403 27),Z5432,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2332,Z6932,Z2332,Z2332⟩,(R Z3263 u119 119)⟩,⟨⟨Z807,(R (R Z4866 u8 8) u36 36),Z807,Z807⟩,⟨Z1549,Z5751,Z1549,Z1549⟩,⟨Z2451,Z7113,Z2451,Z2451⟩,Z3382⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3692,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5022 u12 12),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z6167,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u55 Z2811 55),Z7504,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R u91 Z544 91),Z3883,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1248,Z5315,Z1248,Z1248⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6501,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,(R Z3074 u52 52)⟩,⟨⟨(R Z722 u74 74),(R (R Z4747 u8 8) u12 12),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1472 u21 21),(R Z5472 u36 36),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2374,Z6973,Z2374,Z2374⟩,Z3281⟩,⟨⟨Z828,(R Z4912 u12 12),Z828,Z828⟩,⟨(R u91 Z1586 91),Z5822,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2482 u108 108),Z7166,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3446⟩⟩,⟨⟨⟨Z320,Z3756,Z320,Z320⟩,⟨(R u85 Z1123 85),Z5062,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1958,Z6301,Z1958,Z1958⟩,⟨(R u55 Z2868 55),Z7552,(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨Z628,(R Z4107 u12 12),Z628,Z628⟩,⟨(R u10 Z1321 10),Z5352,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R Z2219 u108 108),Z6605,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z745,(R (R Z4789 u8 8) u36 36),Z745,Z745⟩,⟨Z1506,Z5594,Z1506,Z1506⟩,⟨Z2403,Z7015,Z2403,Z2403⟩,Z3302⟩,⟨⟨Z898,(R Z4943 u12 12),Z898,Z898⟩,⟨Z1630,Z6046,Z1630,Z1630⟩,⟨(R u54 Z2559 54),Z7335,(R u54 Z2559 54),(R u54 Z2559 54)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),(R Z4966 u12 12),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6106,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2680 116),Z7402,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z389,Z3820,Z389,Z389⟩,⟨(R u85 Z1186 85),Z5127,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6369,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2942 121),Z7700,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4363,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1385 91),Z5385,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),Z6895,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3209 u118 118)⟩,⟨⟨Z776,(R Z4845 u8 8),Z776,Z776⟩,⟨Z1533,(R Z5712 u36 36),Z1533,Z1533⟩,⟨Z2439,Z7081,Z2439,Z2439⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1028 116),(R Z5008 u12 12),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1811,Z6138,Z1811,Z1811⟩,⟨(R u116 Z2699 116),Z7453,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1227 u8 8),(R Z5237 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2061,Z6464,Z2061,Z2061⟩,⟨(R u121 Z2979 121),Z7811,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z700,(R (R Z4734 u8 8) u12 12),Z700,Z700⟩,⟨(R u91 Z1424 91),Z5441,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2345,Z6938,Z2345,Z2345⟩,Z3268⟩,⟨⟨Z813,(R Z4888 u8 8),Z813,Z813⟩,⟨Z1553,(R Z5764 u36 36),Z1553,Z1553⟩,⟨Z2455,Z7122,Z2455,Z2455⟩,Z3388⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3729,(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5036 u12 12),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1891 101),Z6240,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u55 Z2823 55),Z7513,(R u55 Z2823 55),(R u55 Z2823 55)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3975 u8 8) u12 12),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1252,Z5324,Z1252,Z1252⟩,⟨(R u44 (R u10 Z2133 10) 44),Z6510,(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z726,(R Z4751 u8 8),Z726,Z726⟩,⟨(R u85 Z1481 85),Z5493,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2379,Z6981,Z2379,Z2379⟩,Z3285⟩,⟨⟨(R u1 Z840 1),(R Z4918 u12 12),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1596 91),Z5850,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2487 u108 108),Z7298,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3463⟩⟩,⟨⟨⟨Z326,Z3773,Z326,Z326⟩,⟨(R u85 Z1129 85),Z5075,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1962 37),Z6308,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u54 Z2875 54),Z7635,(R u54 Z2875 54),(R u54 Z2875 54)⟩⟩,⟨⟨Z643,Z4187,Z643,Z643⟩,⟨Z1344,Z5362,Z1344,Z1344⟩,⟨(R u44 Z2224 44),Z6610,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u54 Z3172 54)⟩,⟨⟨Z753,(R Z4801 u8 8),Z753,Z753⟩,⟨Z1510,Z5606,Z1510,Z1510⟩,⟨Z2409,Z7053,Z2409,Z2409⟩,Z3307⟩,⟨⟨(R Z908 u2 2),(R Z4949 u12 12),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1642,Z6065,Z1642,Z1642⟩,⟨(R u98 Z2577 98),Z7344,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,(R Z4954 u12 12),Z929,Z929⟩,⟨Z1647,Z6070,Z1647,Z1647⟩,⟨(R u55 Z2606 55),Z7362,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨Z346,Z3784,Z346,Z346⟩,⟨(R Z1147 u118 118),Z5086,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u37 Z1973 37),Z6320,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2909 u118 118) u119 119),Z7654,(R (R Z2909 u118 118) u119 119),(R (R Z2909 u118 118) u119 119)⟩⟩,⟨⟨(R Z665 u69 69),Z4265,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1357 u74 74),Z5370,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 (R Z2246 u12 12) 44),Z6654,(R u44 (R Z2246 u12 12) 44),(R u44 (R Z2246 u12 12) 44)⟩,Z3187⟩,⟨⟨Z760,(R Z4813 u8 8),Z760,Z760⟩,⟨Z1515,Z5628,Z1515,Z1515⟩,⟨Z2427,Z7060,Z2427,Z2427⟩,Z3313⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3604,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,(R Z4984 u12 12),Z989,Z989⟩,⟨(R u98 Z1758 98),Z6114,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u116 Z2686 116),Z7423,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z400 u68 68),Z3830,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1203,(R Z5153 u36 36),Z1203,Z1203⟩,⟨Z2044,Z6379,Z2044,Z2044⟩,⟨(R u57 Z2948 57),Z7718,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z682 10),Z4537,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1392 91),Z5400,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),Z6920,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3234⟩,⟨⟨(R (R Z798 u8 8) u12 12),(R Z4856 u8 8),(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨Z1541,Z5735,Z1541,Z1541⟩,⟨Z2444,Z7089,Z2444,Z2444⟩,Z3359⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3665,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u85 Z1070 85),(R (R Z5014 u12 12) u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1817 u97 97),Z6147,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u54 Z2768 54),Z7463,(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R (R u10 (R Z483 u2 2) 10) u12 12),Z3873,(R (R u10 (R Z483 u2 2) 10) u12 12),(R (R u10 (R Z483 u2 2) 10) u12 12)⟩,⟨Z1236,Z5287,Z1236,Z1236⟩,⟨(R u121 Z2100 121),Z6476,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z711,(R (R Z4739 u8 8) u12 12),Z711,Z711⟩,⟨(R u91 Z1429 91),Z5457,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2355 u38 38),Z6948,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3273⟩,⟨⟨Z818,(R Z4905 u12 12),Z818,Z818⟩,⟨(R u27 Z1564 27),(R Z5773 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2469,Z7140,Z2469,Z2469⟩,Z3417⟩⟩,⟨⟨⟨Z290,Z3746,Z290,Z290⟩,⟨(R u54 Z1110 54),(R Z5043 u12 12),(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6264,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨(R u55 (R Z2830 u53 53) 55),Z7531,(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R Z4033 u8 8),(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5340,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2172 44),Z6531,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z732,(R Z4761 u8 8),Z732,Z732⟩,⟨Z1496,(R Z5532 u36 36),Z1496,Z1496⟩,⟨Z2385,Z6991,Z2385,Z2385⟩,Z3294⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4933 u12 12),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1620,Z5907,Z1620,Z1620⟩,⟨(R u121 Z2519 121),Z7308,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z933,(R Z4958 u12 12),Z933,Z933⟩,⟨Z1652,Z6078,Z1652,Z1652⟩,⟨(R u116 Z2630 116),Z7371,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3810,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u55 Z1158 55),Z5091,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1988 101),Z6330,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2932 121),Z7662,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4279,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1378 91),(R Z5375 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),Z6885,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3197⟩,⟨⟨Z768,(R Z4819 u8 8),Z768,Z768⟩,⟨Z1519,Z5656,Z1519,Z1519⟩,⟨Z2432,Z7068,Z2432,Z2432⟩,Z3317⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3616,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z1003 4),(R Z4988 u12 12),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6124,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u116 Z2691 116),Z7429,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R Z404 u68 68),Z3839,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1212,Z5169,Z1212,Z1212⟩,⟨Z2054,Z6398,Z2054,Z2054⟩,⟨(R u57 Z2953 57),Z7771,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z686,Z4621,Z686,Z686⟩,⟨(R u27 Z1398 27),Z5416,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z6926,Z2325,Z2325⟩,(R Z3259 u119 119)⟩,⟨⟨Z804,(R (R Z4861 u8 8) u36 36),Z804,Z804⟩,⟨Z1546,Z5748,Z1546,Z1546⟩,⟨(R u44 Z2448 44),Z7109,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3376⟩⟩,⟨⟨⟨(R (R (R u4 (R Z165 u2 2) 4) u12 12) u36 36),Z3689,(R (R (R u4 (R Z165 u2 2) 4) u12 12) u36 36),(R (R (R u4 (R Z165 u2 2) 4) u12 12) u36 36)⟩,⟨(R u85 Z1077 85),(R (R Z5019 u12 12) u36 36),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6152,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u54 (R (R Z2777 u38 38) u53 53) 54),Z7482,(R u54 (R (R Z2777 u38 38) u53 53) 54),(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩⟩,⟨⟨(R u27 Z531 27),Z3880,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1243,Z5297,Z1243,Z1243⟩,⟨(R Z2112 u97 97),Z6492,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z718 u74 74),(R (R Z4743 u8 8) u12 12),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1468 u21 21),(R Z5466 u36 36),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2367,Z6954,Z2367,Z2367⟩,Z3277⟩,⟨⟨Z825,(R Z4909 u12 12),Z825,Z825⟩,⟨(R u91 Z1580 91),(R Z5787 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2476,Z7151,Z2476,Z2476⟩,Z3441⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3752,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u54 Z1114 54),(R Z5053 u12 12),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6293,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨(R u55 (R u54 Z2862 54) 55),Z7540,(R u55 (R u54 Z2862 54) 55),(R u55 (R u54 Z2862 54) 55)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),(R Z4087 u12 12),(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5349,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2207,Z6578,Z2207,Z2207⟩,(R u121 Z3142 121)⟩,⟨⟨Z738,(R Z4784 u8 8),Z738,Z738⟩,⟨Z1503,(R Z5550 u36 36),Z1503,Z1503⟩,⟨Z2395,Z7008,Z2395,Z2395⟩,Z3298⟩,⟨⟨Z887,(R Z4940 u12 12),Z887,Z887⟩,⟨Z1626,Z6040,Z1626,Z1626⟩,⟨(R Z2537 u97 97),Z7314,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3589,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u27 Z941 27),(R Z4963 u12 12),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1657,Z6098,Z1657,Z1657⟩,⟨(R u116 Z2676 116),Z7391,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z383,Z3816,Z383,Z383⟩,⟨(R u85 Z1176 85),Z5116,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2011,Z6358,Z2011,Z2011⟩,⟨(R u121 Z2938 121),Z7681,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z674,Z4307,Z674,Z674⟩,⟨(R u91 Z1382 91),(R Z5381 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),Z6890,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3206 u118 118)⟩,⟨⟨Z773,(R Z4836 u8 8),Z773,Z773⟩,⟨Z1526,Z5691,Z1526,Z1526⟩,⟨(R u44 Z2436 44),Z7074,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1019 116),(R Z4998 u12 12),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1788 u36 36),Z6128,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2696 116),Z7438,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3858,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1223,Z5206,Z1223,Z1223⟩,⟨Z2058,Z6461,Z2058,Z2058⟩,⟨(R u121 Z2976 121),Z7790,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4719,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1421 91),(R Z5433 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2333,Z6934,Z2333,Z2333⟩,Z3264⟩,⟨⟨Z808,(R (R Z4867 u8 8) u36 36),Z808,Z808⟩,⟨Z1550,Z5752,Z1550,Z1550⟩,⟨(R u44 Z2452 44),Z7117,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3384⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3694,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5026 u12 12),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1882 37),Z6168,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u55 Z2813 55),Z7506,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨(R u91 Z546 91),Z3886,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1249,Z5316,Z1249,Z1249⟩,⟨(R u10 Z2124 10),Z6502,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u116 Z3089 116)⟩,⟨⟨(R Z723 u74 74),(R (R Z4748 u8 8) u12 12),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1473 u21 21),Z5484,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2376,Z6974,Z2376,Z2376⟩,Z3282⟩,⟨⟨Z829,(R Z4913 u12 12),Z829,Z829⟩,⟨(R u91 Z1590 91),Z5834,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2483 u108 108),Z7293,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3447⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3757,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1124 85),Z5065,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1959 37),Z6302,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u55 Z2869 55),Z7556,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z634,Z4139,Z634,Z634⟩,⟨(R u10 Z1324 10),Z5356,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2220 u108 108),Z6606,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z750,(R Z4792 u8 8),Z750,Z750⟩,⟨Z1507,Z5596,Z1507,Z1507⟩,⟨Z2404,Z7022,Z2404,Z2404⟩,Z3303⟩,⟨⟨Z901,(R Z4944 u12 12),Z901,Z901⟩,⟨Z1631,Z6054,Z1631,Z1631⟩,⟨(R (R Z2565 u34 34) u52 52),Z7337,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3599,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R (R Z4969 u12 12) u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6108,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2681 116),Z7403,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z393,Z3821,Z393,Z393⟩,⟨(R u85 Z1188 85),Z5131,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6370,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2943 121),Z7704,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4463,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1387 91),Z5387,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z6896,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3210 u118 118)⟩,⟨⟨Z777,(R Z4847 u8 8),Z777,Z777⟩,⟨Z1534,(R Z5713 u36 36),Z1534,Z1534⟩,⟨(R u44 Z2440 44),Z7083,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1030 116),(R Z5010 u12 12),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1812 u97 97),Z6139,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7455,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z455 u74 74),Z3862,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1230,(R Z5269 u36 36),Z1230,Z1230⟩,⟨Z2062,Z6470,Z2062,Z2062⟩,⟨(R u121 Z2980 121),Z7836,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z701,(R (R Z4735 u8 8) u12 12),Z701,Z701⟩,⟨(R u91 Z1425 91),Z5443,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2350 u38 38),Z6940,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3269⟩,⟨⟨Z814,(R Z4898 u8 8),Z814,Z814⟩,⟨(R u27 Z1554 27),(R Z5767 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2459,Z7123,Z2459,Z2459⟩,Z3390⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3739,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1095,(R Z5038 u12 12),Z1095,Z1095⟩,⟨(R u101 Z1892 101),Z6246,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u55 Z2824 55),Z7514,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R u91 Z557 91),(R Z3987 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1253,Z5325,Z1253,Z1253⟩,⟨(R u98 Z2148 98),Z6512,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 Z3111 57)⟩,⟨⟨Z727,(R Z4752 u8 8),Z727,Z727⟩,⟨(R u85 Z1482 85),Z5505,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2380,Z6983,Z2380,Z2380⟩,Z3290⟩,⟨⟨(R Z852 u21 21),(R Z4919 u12 12),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1597 91),Z5851,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),Z7299,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3465⟩⟩,⟨⟨⟨Z331,Z3775,Z331,Z331⟩,⟨Z1132,Z5076,Z1132,Z1132⟩,⟨(R u37 Z1969 37),Z6314,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u116 Z2902 116),Z7637,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z647,(R Z4215 u36 36),Z647,Z647⟩,⟨Z1351,(R Z5363 u36 36),Z1351,Z1351⟩,⟨(R u44 Z2226 44),Z6611,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u54 Z3173 54)⟩,⟨⟨Z754,(R Z4802 u8 8),Z754,Z754⟩,⟨Z1511,(R Z5609 u36 36),Z1511,Z1511⟩,⟨Z2414,Z7054,Z2414,Z2414⟩,Z3308⟩,⟨⟨(R Z909 u2 2),(R Z4950 u12 12),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1643,Z6066,Z1643,Z1643⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7345,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z930,(R Z4955 u12 12),Z930,Z930⟩,⟨Z1648,Z6071,Z1648,Z1648⟩,⟨(R u55 Z2613 55),Z7364,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨(R Z347 u69 69),Z3786,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1148,Z5087,Z1148,Z1148⟩,⟨(R u55 (R u37 Z1974 37) 55),Z6325,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u57 Z2929 57),Z7655,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4267,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1358 u74 74),Z5371,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 (R (R Z2248 u12 12) u36 36) 44),Z6670,(R u44 (R (R Z2248 u12 12) u36 36) 44),(R u44 (R (R Z2248 u12 12) u36 36) 44)⟩,Z3188⟩,⟨⟨Z761,(R Z4814 u8 8),Z761,Z761⟩,⟨Z1516,Z5630,Z1516,Z1516⟩,⟨Z2429,Z7062,Z2429,Z2429⟩,Z3314⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3613,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u4 Z992 4),(R Z4985 u12 12),(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6115,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u116 Z2687 116),Z7425,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R Z401 u68 68),Z3833,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1205,(R Z5156 u36 36),Z1205,Z1205⟩,⟨Z2046,Z6381,Z2046,Z2046⟩,⟨(R u57 Z2950 57),Z7722,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4563 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1393 91),Z5401,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),Z6921,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3240⟩,⟨⟨(R (R Z799 u8 8) u12 12),(R Z4857 u8 8),(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨Z1543,Z5736,Z1543,Z1543⟩,⟨Z2445,Z7090,Z2445,Z2445⟩,Z3372⟩⟩,⟨⟨⟨(R (R (R u4 (R Z162 u2 2) 4) u8 8) u12 12),Z3666,(R (R (R u4 (R Z162 u2 2) 4) u8 8) u12 12),(R (R (R u4 (R Z162 u2 2) 4) u8 8) u12 12)⟩,⟨(R u85 Z1072 85),(R (R Z5015 u12 12) u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u98 Z1845 98),Z6149,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u54 Z2771 54),Z7467,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3874,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1237,Z5288,Z1237,Z1237⟩,⟨(R u121 Z2102 121),Z6489,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z712,(R (R Z4740 u8 8) u12 12),Z712,Z712⟩,⟨(R u91 Z1430 91),Z5461,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2356,Z6950,Z2356,Z2356⟩,Z3274⟩,⟨⟨Z820,(R Z4906 u12 12),Z820,Z820⟩,⟨(R u27 Z1565 27),(R Z5778 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2470,Z7144,Z2470,Z2470⟩,Z3418⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3747,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u54 Z1111 54),(R Z5044 u12 12),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6270,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,⟨(R u55 (R Z2832 u53 53) 55),Z7533,(R u55 (R Z2832 u53 53) 55),(R u55 (R Z2832 u53 53) 55)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4035 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5341,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2175 44),Z6570,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3136 121)⟩,⟨⟨Z733,(R Z4764 u8 8),Z733,Z733⟩,⟨Z1500,Z5535,Z1500,Z1500⟩,⟨Z2388,Z7001,Z2388,Z2388⟩,Z3295⟩,⟨⟨Z883,(R Z4935 u12 12),Z883,Z883⟩,⟨Z1621,Z6030,Z1621,Z1621⟩,⟨(R u121 Z2525 121),Z7309,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,(R Z4959 u12 12),Z934,Z934⟩,⟨Z1653,Z6079,Z1653,Z1653⟩,⟨(R Z2646 u119 119),Z7372,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R Z352 u69 69),Z3811,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u55 Z1167 55),(R Z5092 u36 36),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1995 101),Z6346,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2933 121),Z7666,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z671,Z4301,Z671,Z671⟩,⟨(R u91 Z1379 91),(R Z5378 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),Z6886,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3200⟩,⟨⟨Z770,(R Z4826 u8 8),Z770,Z770⟩,⟨Z1520,Z5661,Z1520,Z1520⟩,⟨Z2433,Z7070,Z2433,Z2433⟩,Z3319⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3618,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z1006 4),(R Z4989 u12 12),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6125,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u116 Z2692 116),Z7433,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R Z405 u68 68),Z3840,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1214,Z5171,Z1214,Z1214⟩,⟨Z2055,Z6450,Z2055,Z2055⟩,⟨(R u57 Z2956 57),Z7775,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z687,Z4633,Z687,Z687⟩,⟨(R u27 Z1399 27),Z5417,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z6927,Z2329,Z2329⟩,Z3260⟩,⟨⟨Z805,(R (R Z4862 u8 8) u36 36),Z805,Z805⟩,⟨Z1547,Z5749,Z1547,Z1547⟩,⟨Z2449,Z7110,Z2449,Z2449⟩,Z3378⟩⟩,⟨⟨⟨(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u12 12) u36 36),Z3690,(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u12 12) u36 36),(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u12 12) u36 36)⟩,⟨(R u85 Z1083 85),(R (R Z5020 u12 12) u36 36),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1878 37),Z6165,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),Z7501,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨(R Z534 u12 12),Z3881,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1244,Z5309,Z1244,Z1244⟩,⟨Z2117,Z6498,Z2117,Z2117⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z719 u74 74),(R (R Z4744 u8 8) u12 12),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1469 u21 21),(R Z5469 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2368,Z6958,Z2368,Z2368⟩,Z3279⟩,⟨⟨Z826,(R Z4910 u12 12),Z826,Z826⟩,⟨(R u91 Z1584 91),(R Z5788 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2477,Z7158,Z2477,Z2477⟩,Z3443⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3753,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u54 Z1115 54),(R Z5054 u12 12),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6294,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨(R u55 (R u54 Z2863 54) 55),Z7541,(R u55 (R u54 Z2863 54) 55),(R u55 (R u54 Z2863 54) 55)⟩⟩,⟨⟨Z618,(R Z4093 u12 12),Z618,Z618⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5350,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2214,Z6580,Z2214,Z2214⟩,(R u121 Z3143 121)⟩,⟨⟨Z739,(R Z4787 u8 8),Z739,Z739⟩,⟨Z1504,Z5587,Z1504,Z1504⟩,⟨Z2398,Z7010,Z2398,Z2398⟩,Z3299⟩,⟨⟨Z888,(R Z4941 u12 12),Z888,Z888⟩,⟨Z1628,Z6042,Z1628,Z1628⟩,⟨Z2541,Z7332,Z2541,Z2541⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),(R Z4964 u12 12),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1658,Z6100,Z1658,Z1658⟩,⟨(R u116 Z2677 116),Z7399,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z387,Z3817,Z387,Z387⟩,⟨(R u85 Z1177 85),Z5120,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6366,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R u121 Z2940 121),Z7697,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z675,Z4353,Z675,Z675⟩,⟨(R u91 Z1383 91),Z5382,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2294 37),Z6892,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3207⟩,⟨⟨Z774,(R Z4838 u8 8),Z774,Z774⟩,⟨Z1531,(R Z5709 u36 36),Z1531,Z1531⟩,⟨Z2437,Z7076,Z2437,Z2437⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 Z1022 116),(R (R Z5002 u12 12) u36 36),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1791,Z6136,Z1791,Z1791⟩,⟨(R u116 Z2697 116),Z7439,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3859,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1224 u8 8),Z5215,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2059,Z6462,Z2059,Z2059⟩,⟨(R u121 Z2977 121),Z7803,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z691,Z4731,Z691,Z691⟩,⟨(R u91 Z1422 91),Z5436,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2339,Z6935,Z2339,Z2339⟩,Z3265⟩,⟨⟨Z811,(R Z4885 u8 8),Z811,Z811⟩,⟨Z1551,(R Z5757 u36 36),Z1551,Z1551⟩,⟨(R u44 Z2453 44),Z7119,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3385⟩⟩,⟨⟨⟨Z247,Z3696,Z247,Z247⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5029 u12 12),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u53 53),Z6234,(R (R (R u37 Z1888 37) u38 38) u53 53),(R (R (R u37 Z1888 37) u38 38) u53 53)⟩,⟨(R u55 Z2814 55),Z7507,(R u55 Z2814 55),(R u55 Z2814 55)⟩⟩,⟨⟨(R u91 Z548 91),Z3890,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1250,Z5320,Z1250,Z1250⟩,⟨(R u44 Z2129 44),Z6503,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u116 Z3096 116)⟩,⟨⟨Z724,(R (R Z4749 u8 8) u12 12),Z724,Z724⟩,⟨(R u85 Z1475 85),Z5490,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2377,Z6976,Z2377,Z2377⟩,Z3283⟩,⟨⟨Z830,(R Z4914 u12 12),Z830,Z830⟩,⟨(R u91 Z1591 91),Z5847,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2484 u108 108),Z7295,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3449⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3760,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1126 85),Z5066,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1960 37),Z6303,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u54 Z2873 54),Z7560,(R u54 Z2873 54),(R u54 Z2873 54)⟩⟩,⟨⟨Z639,Z4147,Z639,Z639⟩,⟨(R u10 Z1327 10),Z5360,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R Z2221 u108 108),Z6607,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3158⟩,⟨⟨Z751,(R Z4798 u8 8),Z751,Z751⟩,⟨Z1508,Z5601,Z1508,Z1508⟩,⟨Z2406,Z7026,Z2406,Z2406⟩,Z3304⟩,⟨⟨(R Z904 u2 2),(R Z4945 u12 12),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1632,Z6056,Z1632,Z1632⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7338,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3601,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),(R Z4979 u12 12),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 Z1752 98),Z6110,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u116 Z2683 116),Z7405,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z394,Z3822,Z394,Z394⟩,⟨(R Z1199 u119 119),Z5139,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2036 u8 8) u36 36),Z6371,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨(R u121 Z2944 121),Z7706,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z679,Z4471,Z679,Z679⟩,⟨(R u91 Z1388 91),Z5389,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),Z6900,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3211⟩,⟨⟨Z780,(R Z4852 u8 8),Z780,Z780⟩,⟨Z1535,(R Z5714 u36 36),Z1535,Z1535⟩,⟨(R u44 Z2441 44),Z7084,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1033 116),(R Z5011 u12 12),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1813 u97 97),Z6140,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7456,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 Z478 10),Z3864,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1233,(R Z5270 u36 36),Z1233,Z1233⟩,⟨Z2063,Z6473,Z2063,Z2063⟩,(R u121 Z2981 121)⟩,⟨⟨Z705,(R (R Z4736 u8 8) u12 12),Z705,Z705⟩,⟨(R u91 Z1426 91),Z5447,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2351 u38 38),Z6941,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3270⟩,⟨⟨Z815,(R Z4899 u8 8),Z815,Z815⟩,⟨(R u27 Z1558 27),(R Z5770 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2463,Z7127,Z2463,Z2463⟩,Z3412⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3742,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1106,(R Z5039 u12 12),Z1106,Z1106⟩,⟨(R u101 Z1895 101),Z6250,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u55 (R Z2827 u53 53) 55),Z7516,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4007 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1254,Z5326,Z1254,Z1254⟩,⟨(R u98 Z2160 98),Z6514,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 Z3112 57)⟩,⟨⟨Z728,(R Z4753 u8 8),Z728,Z728⟩,⟨Z1483,Z5506,Z1483,Z1483⟩,⟨Z2381,Z6984,Z2381,Z2381⟩,Z3291⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4920 u12 12),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1598 91),Z5852,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2497 57),Z7301,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3469⟩⟩,⟨⟨⟨Z332,Z3776,Z332,Z332⟩,⟨Z1133,Z5077,Z1133,Z1133⟩,⟨(R u55 (R u37 Z1970 37) 55),Z6317,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u116 Z2903 116),Z7638,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z648,Z4237,Z648,Z648⟩,⟨(R Z1354 u74 74),Z5364,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2229 44),Z6612,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u54 Z3175 54)⟩,⟨⟨Z755,(R (R Z4803 u8 8) u36 36),Z755,Z755⟩,⟨Z1512,(R Z5613 u36 36),Z1512,Z1512⟩,⟨Z2415,Z7056,Z2415,Z2415⟩,Z3310⟩,⟨⟨Z918,(R Z4951 u12 12),Z918,Z918⟩,⟨Z1644,Z6067,Z1644,Z1644⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7347,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3566,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z931,(R (R Z4956 u12 12) u36 36),Z931,Z931⟩,⟨Z1650,Z6072,Z1650,Z1650⟩,⟨(R Z2618 u52 52),Z7365,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z348 u69 69),Z3787,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u55 Z1155 55),Z5089,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1985 101),Z6326,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2930 121),Z7659,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4269,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1363 27),Z5372,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),Z6686,(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,Z3194⟩,⟨⟨Z764,(R Z4815 u8 8),Z764,Z764⟩,⟨Z1517,Z5634,Z1517,Z1517⟩,⟨Z2430,Z7063,Z2430,Z2430⟩,Z3315⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3614,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u4 Z995 4),(R Z4986 u12 12),(R u4 Z995 4),(R u4 Z995 4)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6116,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u116 Z2689 116),Z7426,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z402 u68 68),Z3835,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1206,Z5161,Z1206,Z1206⟩,⟨Z2047,Z6382,Z2047,Z2047⟩,⟨(R u57 Z2951 57),Z7726,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4573 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1395 27),Z5402,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2320 101),Z6923,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3247⟩,⟨⟨(R (R Z802 u8 8) u12 12),(R Z4858 u8 8),(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨Z1544,Z5737,Z1544,Z1544⟩,⟨(R u44 Z2446 44),Z7094,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3373⟩⟩,⟨⟨⟨(R (R (R (R u4 (R Z163 u2 2) 4) u8 8) u12 12) u36 36),Z3668,(R (R (R (R u4 (R Z163 u2 2) 4) u8 8) u12 12) u36 36),(R (R (R (R u4 (R Z163 u2 2) 4) u8 8) u12 12) u36 36)⟩,⟨(R u85 Z1073 85),(R (R Z5017 u12 12) u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6150,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7474,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨(R (R u10 (R Z485 u2 2) 10) u12 12),Z3875,(R (R u10 (R Z485 u2 2) 10) u12 12),(R (R u10 (R Z485 u2 2) 10) u12 12)⟩,⟨Z1239,Z5291,Z1239,Z1239⟩,⟨(R u121 Z2106 121),Z6490,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z713,(R (R (R Z4741 u8 8) u12 12) u36 36),Z713,Z713⟩,⟨Z1446,Z5462,Z1446,Z1446⟩,⟨Z2362,Z6951,Z2362,Z2362⟩,Z3275⟩,⟨⟨Z823,(R Z4907 u12 12),Z823,Z823⟩,⟨(R u27 Z1566 27),(R Z5784 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2471,Z7146,Z2471,Z2471⟩,Z3420⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3749,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1112,(R Z5051 u12 12),Z1112,Z1112⟩,⟨(R u101 Z1933 101),Z6274,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2859,Z7534,Z2859,Z2859⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R Z4063 u12 12),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5345,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2177 44),Z6571,(R u44 Z2177 44),(R u44 Z2177 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z734,(R (R Z4774 u8 8) u36 36),Z734,Z734⟩,⟨Z1501,Z5541,Z1501,Z1501⟩,⟨Z2389,Z7003,Z2389,Z2389⟩,Z3296⟩,⟨⟨Z884,(R Z4937 u12 12),Z884,Z884⟩,⟨Z1622,Z6032,Z1622,Z1622⟩,⟨(R u121 Z2529 121),Z7311,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,(R Z4960 u12 12),Z935,Z935⟩,⟨Z1654,Z6082,Z1654,Z1654⟩,⟨(R u116 Z2674 116),Z7376,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z381,Z3813,Z381,Z381⟩,⟨(R u55 Z1168 55),Z5100,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u101 Z1997 101),Z6354,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2934 121),Z7673,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4303,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1380 91),(R Z5379 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2284 37),Z6887,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3203⟩,⟨⟨Z771,(R Z4827 u8 8),Z771,Z771⟩,⟨Z1524,(R Z5668 u36 36),Z1524,Z1524⟩,⟨Z2434,Z7071,Z2434,Z2434⟩,Z3321⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3619,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1011 u52 52),(R Z4991 u12 12),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1765,Z6126,Z1765,Z1765⟩,⟨(R u116 Z2694 116),Z7435,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z406,Z3841,Z406,Z406⟩,⟨Z1216,Z5174,Z1216,Z1216⟩,⟨Z2056,Z6452,Z2056,Z2056⟩,⟨(R u121 Z2973 121),Z7782,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4657,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1401 27),Z5431,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2330,Z6931,Z2330,Z2330⟩,(R Z3262 u119 119)⟩,⟨⟨Z806,(R (R Z4864 u8 8) u36 36),Z806,Z806⟩,⟨Z1548,Z5750,Z1548,Z1548⟩,⟨Z2450,Z7112,Z2450,Z2450⟩,Z3380⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3691,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1086 85),(R Z5021 u12 12),(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u37 Z1879 37),Z6166,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u54 (R Z2779 u38 38) 54),Z7503,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨(R u91 Z541 91),Z3882,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1247,Z5314,Z1247,Z1247⟩,⟨(R u44 Z2118 44),Z6500,(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3052⟩,⟨⟨(R Z720 u74 74),(R (R Z4745 u8 8) u12 12),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1470,(R Z5470 u36 36),Z1470,Z1470⟩,⟨Z2371,Z6971,Z2371,Z2371⟩,Z3280⟩,⟨⟨Z827,(R (R Z4911 u12 12) u36 36),Z827,Z827⟩,⟨(R u91 Z1585 91),Z5817,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2481,Z7162,Z2481,Z2481⟩,Z3445⟩⟩,⟨⟨⟨Z300,Z3754,Z300,Z300⟩,⟨(R u85 Z1122 85),(R Z5056 u12 12),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1940 101),Z6295,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u55 Z2867 55),Z7545,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨Z621,(R Z4095 u12 12),Z621,Z621⟩,⟨Z1307,Z5351,Z1307,Z1307⟩,⟨(R Z2217 u108 108),Z6598,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨Z742,(R Z4788 u8 8),Z742,Z742⟩,⟨Z1505,Z5591,Z1505,Z1505⟩,⟨Z2401,Z7011,Z2401,Z2401⟩,Z3301⟩,⟨⟨Z894,(R (R Z4942 u12 12) u36 36),Z894,Z894⟩,⟨Z1629,Z6044,Z1629,Z1629⟩,⟨(R u54 Z2548 54),Z7334,(R u54 Z2548 54),(R u54 Z2548 54)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z947 27),(R Z4965 u12 12),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6105,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2678 116),Z7400,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z388,Z3818,Z388,Z388⟩,⟨Z1182,Z5125,Z1182,Z1182⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6368,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2941 121),Z7699,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4355,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1384 91),Z5383,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2299,Z6893,Z2299,Z2299⟩,(R Z3208 u118 118)⟩,⟨⟨Z775,(R Z4842 u8 8),Z775,Z775⟩,⟨Z1532,(R Z5710 u36 36),Z1532,Z1532⟩,⟨Z2438,Z7077,Z2438,Z2438⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1026,(R Z5005 u12 12),Z1026,Z1026⟩,⟨Z1800,Z6137,Z1800,Z1800⟩,⟨(R u116 Z2698 116),Z7443,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3860,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1225 u8 8),Z5218,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2060,Z6463,Z2060,Z2060⟩,⟨(R u121 Z2978 121),Z7807,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z699,(R (R Z4733 u8 8) u12 12),Z699,Z699⟩,⟨(R u91 Z1423 91),Z5439,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,Z6937,Z2341,Z2341⟩,Z3267⟩,⟨⟨Z812,(R Z4887 u8 8),Z812,Z812⟩,⟨Z1552,(R Z5760 u36 36),Z1552,Z1552⟩,⟨(R u44 Z2454 44),Z7120,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3386⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3727,(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5033 u12 12),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z6238,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u55 Z2815 55),Z7511,(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R u91 Z550 91),Z3892,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1251,Z5323,Z1251,Z1251⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6504,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R Z3101 u108 108)⟩,⟨⟨Z725,(R (R Z4750 u8 8) u12 12),Z725,Z725⟩,⟨Z1476,Z5492,Z1476,Z1476⟩,⟨Z2378,Z6977,Z2378,Z2378⟩,Z3284⟩,⟨⟨(R u1 Z833 1),(R Z4917 u12 12),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1592 91),Z5849,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2486 u108 108),Z7296,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3460⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3763,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1127 85),Z5072,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z6306,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u54 Z2874 54),Z7634,(R u54 Z2874 54),(R u54 Z2874 54)⟩⟩,⟨⟨Z640,Z4175,Z640,Z640⟩,⟨Z1329,Z5361,Z1329,Z1329⟩,⟨Z2222,Z6609,Z2222,Z2222⟩,(R u54 Z3166 54)⟩,⟨⟨Z752,(R Z4800 u8 8),Z752,Z752⟩,⟨Z1509,Z5604,Z1509,Z1509⟩,⟨Z2407,Z7030,Z2407,Z2407⟩,Z3305⟩,⟨⟨(R Z906 u2 2),(R Z4948 u12 12),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1641,Z6058,Z1641,Z1641⟩,⟨(R u116 Z2571 116),Z7342,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3602,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R Z4980 u12 12),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 Z1753 98),Z6111,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u116 Z2684 116),Z7406,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z395,Z3823,Z395,Z395⟩,⟨Z1201,Z5141,Z1201,Z1201⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6377,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2945 121),Z7707,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z680,Z4499,Z680,Z680⟩,⟨(R u91 Z1390 91),Z5390,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),Z6917,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u55 Z3219 55)⟩,⟨⟨Z787,(R Z4854 u8 8),Z787,Z787⟩,⟨Z1538,(R Z5716 u36 36),Z1538,Z1538⟩,⟨(R u44 Z2442 44),Z7086,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1036 u68 68),(R (R Z5012 u12 12) u36 36),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1814 u97 97),Z6145,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u54 Z2764 54),Z7460,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u12 12),Z3866,(R (R u10 (R Z480 u2 2) 10) u12 12),(R (R u10 (R Z480 u2 2) 10) u12 12)⟩,⟨Z1234,(R Z5274 u36 36),Z1234,Z1234⟩,⟨(R u121 Z2093 121),Z6474,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z706,(R (R Z4737 u8 8) u12 12),Z706,Z706⟩,⟨(R u91 Z1427 91),Z5452,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2353 u38 38),Z6945,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3271⟩,⟨⟨Z816,(R Z4900 u8 8),Z816,Z816⟩,⟨(R u27 Z1559 27),(R Z5771 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,Z7137,Z2464,Z2464⟩,Z3413⟩⟩,⟨⟨⟨Z285,Z3743,Z285,Z285⟩,⟨Z1107,(R Z5040 u12 12),Z1107,Z1107⟩,⟨(R u101 Z1896 101),Z6262,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u55 (R Z2828 u53 53) 55),Z7517,(R u55 (R Z2828 u53 53) 55),(R u55 (R Z2828 u53 53) 55)⟩⟩,⟨⟨Z560,(R (R Z4009 u8 8) u36 36),Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5329,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6516,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 Z3117 57)⟩,⟨⟨Z729,(R Z4754 u8 8),Z729,Z729⟩,⟨(R u85 Z1487 85),Z5507,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2382,Z6986,Z2382,Z2382⟩,Z3292⟩,⟨⟨(R u65 Z866 65),(R Z4921 u12 12),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,Z5870,Z1606,Z1606⟩,⟨(R Z2511 u53 53),Z7302,(R Z2511 u53 53),(R Z2511 u53 53)⟩,Z3470⟩⟩,⟨⟨⟨Z334,Z3778,Z334,Z334⟩,⟨Z1135,Z5081,Z1135,Z1135⟩,⟨(R u37 Z1971 37),Z6318,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u116 Z2904 116),Z7642,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z650,Z4261,Z650,Z650⟩,⟨Z1355,Z5366,Z1355,Z1355⟩,⟨(R u44 Z2235 44),Z6626,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u54 Z3178 54)⟩,⟨⟨Z758,(R Z4809 u8 8),Z758,Z758⟩,⟨Z1513,(R Z5615 u36 36),Z1513,Z1513⟩,⟨Z2420,Z7057,Z2420,Z2420⟩,Z3311⟩,⟨⟨Z920,(R Z4952 u12 12),Z920,Z920⟩,⟨Z1645,Z6068,Z1645,Z1645⟩,⟨(R u98 Z2587 98),Z7348,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34784 ok34784)
