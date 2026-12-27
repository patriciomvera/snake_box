import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s31460 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 107213927612460) (lf 90119) (lf 90119)) (node (lf 11208532131) (lf 8486213926217247342616) (lf 11208532131) (lf 11208532131)) (node (lf 9371810785588751483038) (lf 8486511182484352008250) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 558506284292014124) (lf 693631311650439180) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 1155085) (lf 1026927928967725100) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468488) (lf 9298275989428408090648) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430150867) (lf 9150612004428334268512) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 720654008926339086) (lf 8389566517) (lf 8389566517))) (node (node (lf 88520954929289) (lf 1035953271707844708) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 9150620974244193681436) (lf 1482805) (lf 1482805)) (node (lf 1135028616763703452) (lf 999897533097164814) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139104664527069) (lf 9445624763136495632410) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18144022454287) (lf 1008900884195442732) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311931) (lf 1035937876733116456) (lf 68723839311931) (lf 68723839311931)) (node (lf 134705812644005) (lf 9445372551661757775880) (lf 134705812644005) (lf 134705812644005)) (node (lf 9482761497348356702400) (lf 8707854084876131860516) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9463472261) (lf 878304192119652376) (lf 9463472261) (lf 9463472261)) (node (lf 95119098552453) (lf 9150359763266782461976) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197728417) (lf 8855473088855513284672) (lf 141300197728417) (lf 141300197728417)) (node (lf 139654084739246) (lf 9445453618654073847820) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 2877899257575230226438) (lf 1080971125033140276) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 59926672416781) (lf 8412471988117571960860) (lf 59926672416781) (lf 59926672416781)) (node (lf 118211661586583) (lf 630578718045208584) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040055) (lf 1044913185855242254) (lf 2040055) (lf 2040055))) (node (node (lf 120407060603027) (lf 711652313672171544) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515687) (lf 9371720695450234617886) (lf 1515687) (lf 1515687)) (node (lf 122610245099679) (lf 1112516662316040228) (lf 122610245099679) (lf 122610245099679)) (node (lf 17249067199) (lf 8560027928508030550048) (lf 17249067199) (lf 17249067199))) (node (node (lf 8191075032088930599054) (lf 109964048859200) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570745373) (lf 9150611973642008690728) (lf 68723570745373) (lf 68723570745373)) (node (lf 15503777959) (lf 8191075019440519381000) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 1044943972181000240) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 1008913529384468508) (lf 10134610055) (lf 10134610055)) (node (lf 6912548903) (lf 8486340027006813945880) (lf 6912548903) (lf 6912548903)) (node (lf 118210990497927) (lf 1144031966519083094) (lf 118210990497927) (lf 118210990497927)) (node (lf 17248952553) (lf 7305757406889440149516) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715081) (lf 1080971125838446656) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 8264952078723155656732) (lf 1433647) (lf 1433647)) (node (lf 6241869851) (lf 1112510063367127048) (lf 6241869851) (lf 6241869851)) (node (lf 8389615675) (lf 8707908115977032499214) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241361947) (lf 774704907478728732) (lf 6241361947) (lf 6241361947)) (node (lf 3825639449) (lf 1117009266424610846) (lf 3825639449) (lf 3825639449)) (node (lf 70925010313249) (lf 1153024867290767420) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889590897) (lf 8560181050895361425440) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 432363708182921240) (lf 136353670103160) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 139101174472877) (lf 116561655726124) (lf 139101174472877) (lf 139101174472877)) (node (lf 132506789404901) (lf 1152996279987863560) (lf 132506789404901) (lf 132506789404901)) (node (lf 3547567) (lf 9445624781828193304636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454789) (lf 878307491728326696) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728186064937) (lf 1080980469002928152) (lf 57728186064937) (lf 57728186064937)) (node (lf 58280156708874) (lf 1144050658216755320) (lf 58280156708874) (lf 58280156708874)) (node (lf 2007219) (lf 8707863078881247084556) (lf 2007219) (lf 2007219))) (node (node (lf 5838725143) (lf 131955624009840) (lf 5838725143) (lf 5838725143)) (node (lf 62126769446959) (lf 1080973872201596956) (lf 62126769446959) (lf 62126769446959)) (node (lf 558499136593936412) (lf 1112497969007476748) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 114852675792889672658288700) (lf 891797393312710682) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 103914654638235) (lf 1134993977180651550) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622825) (lf 8855247895680004816936) (lf 16711622825) (lf 16711622825)) (node (lf 6913024035) (lf 7305541231908302716936) (lf 6913024035) (lf 6913024035)) (node (lf 141304358969537) (lf 999889283538354212) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 123705863938201) (lf 1144052853481914492) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228341807) (lf 9298194936729743179822) (lf 4228341807) (lf 4228341807)) (node (lf 132506789159081) (lf 8707908112678497615880) (lf 132506789159081) (lf 132506789159081)) (node (lf 3449251) (lf 8560289170271767347292) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 18692905713670) (lf 107215269789760) (lf 18692905713670) (lf 18692905713670)) (node (lf 1859747) (lf 6862945483724127797272) (lf 1859747) (lf 1859747)) (node (lf 70922862567457) (lf 963880284305670208) (lf 70922862567457) (lf 70922862567457)) (node (lf 139104396091565) (lf 8191048000041778364428) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86321394720901) (lf 878307492130979886) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550774947) (lf 6862900449926877265948) (lf 12550774947) (lf 12550774947)) (node (lf 14430134419) (lf 9298276029010826690656) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 8560009904213916385294) (lf 16712114389) (lf 16712114389))) (node (node (lf 101165808427158) (lf 1144039662764933220) (lf 101165808427158) (lf 101165808427158)) (node (lf 134702591025317) (lf 9298275991627431346204) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690001951) (lf 999897533902471194) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131228) (lf 9445723842328297963546) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 52228882915343) (lf 1144008873016803372) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064438813) (lf 963886879764824104) (lf 33539064438813) (lf 33539064438813)) (node (lf 1062977070778040484) (lf 6936669400828223897608) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359007) (lf 9445732855025110859812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 963877532842246168) (lf 1105927) (lf 1105927)) (node (lf 125905424130181) (lf 9150368770466037219352) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933595545760) (lf 9298276011418640646208) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1974385) (lf 8117306059743079727116) (lf 1974385) (lf 1974385))) (node (node (lf 95667176464518) (lf 878307492936286266) (lf 95667176464518) (lf 95667176464518)) (node (lf 59927477723149) (lf 9297915703657241051164) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553853078) (lf 639585917299965960) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 8117414147233648443406) (lf 2039929) (lf 2039929))) (node (node (lf 837756402579759250) (lf 810731505474502680) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466535) (lf 9150395795362336374814) (lf 1466535) (lf 1466535)) (node (lf 1008928926708973726) (lf 103366105989168) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445881521099733975230) (lf 891800691847594016) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140077751713934) (lf 1116998270368809024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187741) (lf 9150666016837537234984) (lf 106115557187741) (lf 106115557187741)) (node (lf 66527500755045) (lf 738665108900970504) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424567) (lf 1044956066809086000) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 1116999920441557020) (lf 13356032135) (lf 13356032135)) (node (lf 11745435815) (lf 954868684319883288) (lf 11745435815) (lf 11745435815)) (node (lf 963880284776317062) (lf 1144037464077221984) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175177961) (lf 8707709956493916209164) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403111059) (lf 14228717763) (lf 10403111059) (lf 10403111059)) (node (lf 11745419407) (lf 9297996768450533867548) (lf 11745419407) (lf 11745419407)) (node (lf 16846135515) (lf 1153019920025387016) (lf 16846135515) (lf 16846135515)) (node (lf 16980598971) (lf 6936696432321592819738) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830093) (lf 1008892088102420508) (lf 2214830093) (lf 2214830093)) (node (lf 8120705081) (lf 9150620975343705309214) (lf 8120705081) (lf 8120705081)) (node (lf 123710025212065) (lf 1044956071842349148) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889525313) (lf 8560280130087163756576) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 88521357631641) (lf 1144031962760986710) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905971869) (lf 1117009267364134956) (lf 139100905971869) (lf 139100905971869)) (node (lf 132506789404841) (lf 8707709954294892953608) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359079) (lf 9445723861019995635772) (lf 3359079) (lf 3359079)))) (node (node (node (lf 110511187435657) (lf 1026927928699289640) (lf 110511187435657) (lf 110511187435657)) (node (lf 89464347826477860678582280) (lf 8412724187497681911832) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5302181903) (lf 1117010369560117334) (lf 5302181903) (lf 5302181903)) (node (lf 2056419) (lf 9445795892225754628108) (lf 2056419) (lf 2056419))) (node (node (lf 14429659287) (lf 1026938375871692886) (lf 14429659287) (lf 14429659287)) (node (lf 62126769446953) (lf 1080980469271363612) (lf 62126769446953) (lf 62126769446953)) (node (lf 139103322218715) (lf 999876091076919308) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224768237) (lf 1062934181702926362) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 121508719730843) (lf 864783497096069160) (lf 121508719730843) (lf 121508719730843)) (node (lf 94905178124558541550665754) (lf 8264979106917989695528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1035953273856082082) (lf 8707493781512778776584) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 141304224751841) (lf 7305757420083579682852) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 106113677861009) (lf 6862891440528599253016) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341871) (lf 9150422829054728552500) (lf 8523341871) (lf 8523341871)) (node (lf 8855486620552901755048) (lf 5903597691702104670220) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391869) (lf 9445777921807710224476) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 123158389719136) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 8486258962213521129496) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288241696) (lf 1135017070146060352) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957302001836) (lf 6051252709085342334988) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 85771571798148) (lf 1135014320159031342) (lf 85771571798148) (lf 85771571798148)) (node (lf 12483657890) (lf 8412426952121298173980) (lf 12483657890) (lf 12483657890)) (node (lf 14765695186) (lf 9150621013826612281444) (lf 14765695186) (lf 14765695186)) (node (lf 16980549813) (lf 6936714440123032567822) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 1144040762276560998) (lf 1269787) (lf 1269787)) (node (lf 1098981675520925874) (lf 954855490582806558) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 3542202753600629358622) (lf 87968916570144) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 9335178535360133824700) (lf 8707908122574102265882) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 88521357615247) (lf 116560313319476) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977629) (lf 1117009267095699496) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 8559982879317617229832) (lf 1892455) (lf 1892455)) (node (lf 3375401) (lf 891816085010481200) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4764803079) (lf 1080971123154092056) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 7896017195049270280216) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 123159531028576) (lf 1630403) (lf 1630403)) (node (lf 70926084153393) (lf 9445471633052583362572) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 88520417992845) (lf 1116999922454822970) (lf 88520417992845) (lf 88520417992845)) (node (lf 12684992653) (lf 8412490002516081475612) (lf 12684992653) (lf 12684992653)) (node (lf 8120885273) (lf 1112477078017802248) (lf 8120885273) (lf 8120885273)) (node (lf 141303956283577) (lf 8117459183229922230286) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 981886983952621714) (lf 963853892805378072) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023615) (lf 9298023791147809767454) (lf 2023615) (lf 2023615)) (node (lf 6510338141) (lf 127555362160688) (lf 6510338141) (lf 6510338141)) (node (lf 70927023841377) (lf 1062937480237809696) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 53328528793629) (lf 123158725263456) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021045) (lf 7084360466799689891884) (lf 139100906021045) (lf 139100906021045)) (node (lf 66527500754985) (lf 8560027915313891016712) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359035) (lf 1062971565098647600) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1610686470) (lf 878307491057238046) (lf 1610686470) (lf 1610686470)) (node (lf 11745419399) (lf 1008916277895102488) (lf 11745419399) (lf 11745419399)) (node (lf 13490512009) (lf 1144039663100477540) (lf 13490512009) (lf 13490512009)) (node (lf 974947) (lf 8560181039900245147660) (lf 974947) (lf 974947))) (node (node (lf 3557007385) (lf 126457260564582) (lf 3557007385) (lf 3557007385)) (node (lf 1433743) (lf 8265006121918684200988) (lf 1433743) (lf 1433743)) (node (lf 14967070875) (lf 639588120886624268) (lf 14967070875) (lf 14967070875)) (node (lf 1144052860663316666) (lf 8707583863400931000346) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 51129505521677) (lf 1144000076923781148) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526453) (lf 8412490009113151242280) (lf 12953526453) (lf 12953526453)) (node (lf 17248821469) (lf 1153049059969204328) (lf 17248821469) (lf 17248821469)) (node (lf 70926620958785) (lf 8707863089876363362336) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88521357598865) (lf 1144037460319125600) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808194401632412) (lf 8486313017503677579310) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136905372803301) (lf 9445624753240890982408) (lf 136905372803301) (lf 136905372803301)) (node (lf 3441009) (lf 8707908141265799938108) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7379382255801213173892) (lf 1135014319756378152) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 9371954879332323426328) (lf 101716168319113) (lf 101716168319113)) (node (lf 16174882961) (lf 1080989269122482276) (lf 16174882961) (lf 16174882961)) (node (lf 1859763) (lf 6936669404126758780942) (lf 1859763) (lf 1859763))) (node (node (lf 14429708439) (lf 1135024766928781398) (lf 14429708439) (lf 14429708439)) (node (lf 504438345926279208) (lf 8855446047466539712540) (lf 504438345926279208) (lf 504438345926279208)) (node (lf 139103053766813) (lf 1062947927746248716) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067180221) (lf 8191201130125690634266) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730829) (lf 1035920282936459304) (lf 121508719730829) (lf 121508719730829)) (node (lf 16845873339) (lf 9150422822457658785832) (lf 16845873339) (lf 16845873339)) (node (lf 7047258149) (lf 6051171642093026263048) (lf 7047258149) (lf 7047258149)) (node (lf 141304224555201) (lf 8707709969688055742500) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 7084274890716363292816) (lf 8486204919017992585240) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575583) (lf 1135023666410520628) (lf 12953575583) (lf 12953575583)) (node (lf 68726792478765) (lf 7305550241306580729868) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359103) (lf 9445795937305731367006) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335443) (lf 136352529252472) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 954857689203441688) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691421857) (lf 9150593972437638709312) (lf 106115691421857) (lf 106115691421857)) (node (lf 16175128751) (lf 8117288045344570212364) (lf 16175128751) (lf 16175128751))) (node (node (lf 1171471) (lf 116561320247348) (lf 1171471) (lf 1171471)) (node (lf 26941055082509) (lf 6641584557038233780252) (lf 26941055082509) (lf 26941055082509)) (node (lf 16376365269) (lf 9298276037806919712880) (lf 16376365269) (lf 16376365269)) (node (lf 991351) (lf 8707601871202370748430) (lf 991351) (lf 991351))) (node (node (lf 3320675157441081655306) (lf 1135043458626453624) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 516135) (lf 8855193846986918133790) (lf 516135) (lf 516135)) (node (lf 140202833862871) (lf 1153057305031344160) (lf 140202833862871) (lf 140202833862871)) (node (lf 14093889002893577470014) (lf 6936714450018637217824) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 122606352326799) (lf 1008908580776837178) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311901) (lf 8486511172588747358248) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257863) (lf 720650710391455752) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 1062952873400696880) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 878307490923020316) (lf 9597689991) (lf 9597689991)) (node (lf 8412526037914533249156) (lf 9150395792063801491480) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47284235067398) (lf 139652205445246) (lf 47284235067398) (lf 47284235067398)) (node (lf 13577380161132188991536) (lf 999876089398820876) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10805715087) (lf 963877535526600768) (lf 10805715087) (lf 10805715087)) (node (lf 130304812884133) (lf 8855220867485170778140) (lf 130304812884133) (lf 130304812884133)) (node (lf 8053768216) (lf 74774777036808) (lf 8053768216) (lf 8053768216)) (node (lf 1153058410315284664) (lf 9445723835731228196878) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537319477275) (lf 1116976280136253464) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653869361316282518) (lf 1080973872335814686) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510338081) (lf 1044938479656304700) (lf 6510338081) (lf 6510338081)) (node (lf 70927023808577) (lf 8560136014899087638560) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 35736342732825) (lf 117661972430934) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138605) (lf 7084387488397454164012) (lf 106115557138605) (lf 106115557138605)) (node (lf 66528037642281) (lf 891787497708060680) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375425) (lf 1153051255569743920) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92918464454791) (lf 1116999920575774750) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128487) (lf 1144024266716463128) (lf 57727649128487) (lf 57727649128487)) (node (lf 745551) (lf 1117024662405972080) (lf 745551) (lf 745551)) (node (lf 2023669) (lf 8560280119092047478796) (lf 2023669) (lf 2023669))) (node (node (lf 3489890328) (lf 139651400097918) (lf 3489890328) (lf 3489890328)) (node (lf 35737416622125) (lf 9371810766343270563868) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810525) (lf 806232303625043980) (lf 1810525) (lf 1810525)) (node (lf 70926889361469) (lf 8191093043734633545754) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6241624093) (lf 1008893187614048286) (lf 6241624093) (lf 6241624093)) (node (lf 12953526441) (lf 7084360464600666636328) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564941984) (lf 5903588682303826657288) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304359002337) (lf 9445795903220870905888) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 123705863954577) (lf 1135039057157390448) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592315) (lf 1144024268192858158) (lf 4362592315) (lf 4362592315)) (node (lf 136904835899561) (lf 9445723832432693313544) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539315) (lf 9445723866517553774662) (lf 3539315) (lf 3539315)))) (node (node (node (lf 7379454317793767399556) (lf 878307491996762156) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 828755251310133384) (lf 9298194924635115274264) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16107765904) (lf 8855446079352376918102) (lf 16107765904) (lf 16107765904)) (node (lf 8389599349) (lf 8559982882616152113166) (lf 8389599349) (lf 8389599349))) (node (node (lf 2214797321) (lf 1080987068958376032) (lf 2214797321) (lf 2214797321)) (node (lf 1482931) (lf 8486529180390187106332) (lf 1482931) (lf 1482931)) (node (lf 139103053717661) (lf 806232303759261710) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719037) (lf 8117459189826991996954) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117414157133615939724) (lf 810742500590780460) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548349) (lf 8855301938875533361192) (lf 1548349) (lf 1548349)) (node (lf 128108474425509) (lf 8117206978352254140424) (lf 128108474425509) (lf 128108474425509)) (node (lf 9482770506747171700928) (lf 8707755005684329529380) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 8265006124671624741008) (lf 6862900447727854010392) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325179) (lf 1144024268998164538) (lf 17114325179) (lf 17114325179)) (node (lf 68726792429613) (lf 8707502790911056789516) (lf 68726792429613) (lf 68726792429613)) (lf 107212585435160))))) (node (node (node (node (node (lf 155655) (lf 107214061830190) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 9150296712871999160344) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 9150611983537613340730) (lf 1581121) (lf 1581121)) (node (lf 558507933760782380) (lf 6936669403027247153164) (lf 558507933760782380) (lf 558507933760782380))) (node (node (lf 1879154698) (lf 1080971124496269356) (lf 1879154698) (lf 1879154698)) (node (lf 1044936279962452104) (lf 9372062965723380514840) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14698586323) (lf 9150666047623862812768) (lf 14698586323) (lf 14698586323)) (node (lf 7852564533) (lf 6936696425724523053070) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715631349897) (lf 1080989267981631588) (lf 101715631349897) (lf 101715631349897)) (node (lf 4094074917) (lf 9298194926834138529820) (lf 4094074917) (lf 4094074917)) (node (lf 1135030266232471708) (lf 806232304564568090) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664527037) (lf 8191345245313766752282) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 52229017165851) (lf 1080958478233501740) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064504365) (lf 1080973873006903336) (lf 33539064504365) (lf 33539064504365)) (node (lf 134706081079461) (lf 5903651732698609958920) (lf 134706081079461) (lf 134706081079461)) (node (lf 3547567) (lf 9445723847825856102436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 878307490654584856) (lf 11074084997) (lf 11074084997)) (node (lf 125905692598437) (lf 9297933715856727310360) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197695649) (lf 9150666030031676768320) (lf 141300197695649) (lf 141300197695649)) (node (lf 16108011694) (lf 738667307924226060) (lf 16108011694) (lf 16108011694))) (node (node (lf 87420906365063) (lf 1116999922052169780) (lf 87420906365063) (lf 87420906365063)) (node (lf 33538124849165) (lf 8486258964412544385052) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568553951430) (lf 806221308240166920) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089207) (lf 1062927584633159694) (lf 2089207) (lf 2089207))) (node (node (lf 120409073885339) (lf 756688309945958424) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515671) (lf 6862999530218191224862) (lf 1515671) (lf 1515671)) (node (lf 140202699612319) (lf 1062947929356861476) (lf 140202699612319) (lf 140202699612319)) (node (lf 17114816735) (lf 8707601881097975398432) (lf 17114816735) (lf 17114816735))) (node (node (lf 8191210140627843104918) (lf 116561118625856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4575080794194715181084) (lf 9371972902526925963304) (lf 4575080794194715181084) (lf 4575080794194715181084)) (node (lf 9076843046387410583718) (lf 8560009900915381501960) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473717) (lf 1062958370958917680) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11208351879) (lf 1026927927893983260) (lf 11208351879) (lf 11208351879)) (node (lf 6912532515) (lf 9150422813661565763608) (lf 6912532515) (lf 6912532515)) (node (lf 127007083520135) (lf 1080987069293920352) (lf 127007083520135) (lf 127007083520135)) (node (lf 1974505) (lf 8117414146134136815628) (lf 1974505) (lf 1974505))) (node (node (lf 720655664502898824) (lf 1116999922857476160) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 34637904994319) (lf 8486313007608072929308) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376087579) (lf 1044933528968298504) (lf 6376087579) (lf 6376087579)) (node (lf 8523833403) (lf 9445795893325266255886) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537051025421) (lf 864776900026302492) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639541) (lf 8486511167091189219358) (lf 8120639541) (lf 8120639541)) (node (lf 8657838113) (lf 1153030368271532102) (lf 8657838113) (lf 8657838113)) (node (lf 70926889590881) (lf 8707755003485306273824) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 432380750814494748) (lf 138552693358716) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 139101174472861) (lf 1144024268058640428) (lf 139101174472861) (lf 139101174472861)) (node (lf 136904835916005) (lf 8117414143935113560072) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 8191345264005464424508) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325701) (lf 109964250382376) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128457) (lf 1117009266021957656) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794243) (lf 1144052857240010876) (lf 1794243) (lf 1794243)) (node (lf 2056439) (lf 9445732841830971326476) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 136353670520952) (lf 10268893331) (lf 10268893331)) (node (lf 35737416605737) (lf 1117002669220626460) (lf 35737416605737) (lf 35737416605737)) (node (lf 68175962783772) (lf 1112510063635562508) (lf 68175962783772) (lf 68175962783772)) (node (lf 114852675792889672121417788) (lf 990876586591256602) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682651) (lf 1144001176435408926) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622809) (lf 9150395800859894513704) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 8117197971152999383048) (lf 15504023779) (lf 15504023779)) (node (lf 141304358904001) (lf 1044925280483147812) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 106113677893777) (lf 5829873772398985314328) (lf 106113677893777) (lf 106113677893777)) (node (lf 4228341791) (lf 7084387492795500675124) (lf 4228341791) (lf 4228341791)) (node (lf 136904835670185) (lf 9445777875628221857800) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473785) (lf 8707863122861712195676) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 13423370384) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 7895963151853741735960) (lf 1351717) (lf 1351717)) (node (lf 70922862469153) (lf 1008916280579457088) (lf 70922862469153) (lf 70922862469153)) (node (lf 139104127590573) (lf 8559982881516640485388) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743109) (lf 109964250431534) (lf 95117487743109) (lf 95117487743109)) (node (lf 102266259734690) (lf 7084261378811794538524) (lf 102266259734690) (lf 102266259734690)) (node (lf 14698569875) (lf 9372063005305799114848) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 8707583856803861233678) (lf 16712114357) (lf 16712114357))) (node (node (lf 101165338640520) (lf 1080990367493259366) (lf 101165338640520) (lf 101165338640520)) (node (lf 134702859460773) (lf 9372062967922403770396) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825498701855) (lf 1112511164086730778) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345131196) (lf 8560289133987883630618) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 52228882882575) (lf 864786795630952494) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860077) (lf 1008922876038610984) (lf 68723570860077) (lf 68723570860077)) (node (lf 1099005867797004452) (lf 7305604282303086018568) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3440927) (lf 8707908128071660404772) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 1008913529116033048) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 9297942723055982067736) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151776) (lf 9372062987713613070400) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 70926084186217) (lf 8191093036038052151308) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 95668115996815) (lf 109964250529850) (lf 95668115996815) (lf 95668115996815)) (node (lf 12684992677) (lf 6641602571436743295004) (lf 12684992677) (lf 12684992677)) (node (lf 9076798001593970114710) (lf 806222407751811080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034793) (lf 8191201123528620867598) (lf 8658034793) (lf 8658034793))) (node (node (lf 981871590655615122) (lf 864774701003046936) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466519) (lf 9297969747952281223198) (lf 1466519) (lf 1466519)) (node (lf 1144037465621479582) (lf 108863664209968) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 2105473) (lf 990879885126139936) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 1135012668878323776) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 9298239969427482083368) (lf 139101174472891) (lf 139101174472891)) (node (lf 57731273498665) (lf 6936714436824497684488) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473719) (lf 1062970465587003440) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7305658333200028598407) (lf 1135014318951071772) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503532199) (lf 8265006119719660945432) (lf 15503532199) (lf 15503532199)) (node (lf 1035937878814244998) (lf 1035953272043389028) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17248952557) (lf 9445579719443640451084) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161207443) (lf 117661167542358) (lf 14161207443) (lf 14161207443)) (node (lf 1433767) (lf 900825489059872796) (lf 1433767) (lf 1433767)) (node (lf 14832853147) (lf 1153057303420731400) (lf 14832853147) (lf 14832853147)) (node (lf 17114816731) (lf 7305631313796454940698) (lf 17114816731) (lf 17114816731))) (node (node (lf 4093911069) (lf 1080949682140479516) (lf 4093911069) (lf 4093911069)) (node (lf 3825541145) (lf 9298194927933650157598) (lf 3825541145) (lf 3825541145)) (node (lf 17248821471) (lf 1112516666074136668) (lf 17248821471) (lf 17248821471)) (node (lf 70926889394241) (lf 8707854082677108604960) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88521357631633) (lf 1080987065535823968) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100905906333) (lf 8265105209906579554348) (lf 139100905906333) (lf 139100905906333)) (node (lf 136904835915977) (lf 9445579717244617195528) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408231) (lf 8560289152679581302844) (lf 3408231) (lf 3408231)))) (node (node (node (lf 110512261177481) (lf 1035935127954047016) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919941079177) (lf 8855446045267516456984) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989263) (lf 1080987070099226720) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 5903651735997144842254) (lf 2056403) (lf 2056403))) (node (node (lf 10671546515) (lf 1035945575126450262) (lf 10671546515) (lf 10671546515)) (node (lf 288257317273960488) (lf 1135023664799907868) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 123709890977949) (lf 1112511163147206668) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224768221) (lf 1153006175592513562) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 103914654638221) (lf 109962438246440) (lf 103914654638221) (lf 103914654638221)) (node (lf 11585104750433446281242) (lf 8412553059507934543912) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1876069) (lf 9445363544462503018504) (lf 1876069) (lf 1876069)) (node (lf 141304224751809) (lf 8117414159328276348964) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 123705863905425) (lf 7084252369413516525592) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341855) (lf 954868686198931508) (lf 8523341855) (lf 8523341855)) (node (lf 9150666052579047833768) (lf 6051171644292049518604) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3416479) (lf 9445795936206219739228) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 125357412974692) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 9150341748868272947224) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268288176160) (lf 1144024269400817728) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 138554573168812) (lf 720652909414711308) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 94567664820356) (lf 878304193998700596) (lf 94567664820356) (lf 94567664820356)) (node (lf 12483674274) (lf 9150296715071022415900) (lf 12483674274) (lf 12483674274)) (node (lf 134155184283858) (lf 9150666049822886068324) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547861) (lf 8117306060842591354894) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 1117024662070427760) (lf 32437673631771) (lf 32437673631771)) (node (lf 1098979476296319140) (lf 8264898036627138740254) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 4649011904371877330974) (lf 1112492472791433248) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 9445872510601273245884) (lf 9445777885523826507802) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 122606352326811) (lf 1135006071808557108) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311925) (lf 1135023665605214248) (lf 68723839311925) (lf 68723839311925)) (node (lf 13208400238713586335782) (lf 8707556831907562078216) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3408169) (lf 990895278289027120) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4764852231) (lf 1116999920173121560) (lf 4764852231) (lf 4764852231)) (node (lf 6641602578041397330052) (lf 8264952076524132401176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 125358554284132) (lf 1728707) (lf 1728707)) (node (lf 1657395039200706664) (lf 846753699786522636) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956877) (lf 1144021520219095098) (lf 9731956877) (lf 9731956877)) (node (lf 15906349229) (lf 8855211860285916020764) (lf 15906349229) (lf 15906349229)) (node (lf 8120967193) (lf 806234502379896840) (lf 8120967193) (lf 8120967193)) (node (lf 141303956185273) (lf 8191345238716696985614) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1286173) (lf 1008889889079164952) (lf 1286173) (lf 1286173)) (node (lf 1368215) (lf 9371810767442782191646) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 129754385449008) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 1153009474127396896) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 35736342749209) (lf 136352864796792) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399599773) (lf 8412526040109193527340) (lf 103916399599773) (lf 103916399599773)) (node (lf 66528037642341) (lf 8707601867903835865096) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440955) (lf 1153043558988234800) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2684428294) (lf 109964250300446) (lf 2684428294) (lf 2684428294)) (node (lf 15503581351) (lf 1026930676404617240) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 1080990367828803686) (lf 128106595147913) (lf 128106595147913)) (node (lf 1007715) (lf 8707754992490189996044) (lf 1007715) (lf 1007715))) (node (node (lf 1879244818) (lf 131954818703472) (lf 1879244818) (lf 1879244818)) (node (lf 11745419407) (lf 8855301932278463594524) (lf 11745419407) (lf 11745419407)) (node (lf 14698569883) (lf 1112467182681440268) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 9445453626350655242266) (lf 2072701) (lf 2072701))) (node (node (lf 51131384602653) (lf 864777999537930270) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622761) (lf 9297933724652820332584) (lf 12416622761) (lf 12416622761)) (node (lf 15101304993) (lf 1153057309863182440) (lf 15101304993) (lf 15101304993)) (node (lf 70926084087873) (lf 9445732852826087604256) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 106113677910169) (lf 1080989264559079524) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298010295745849426076) (lf 8264979110216524578862) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 132506789388489) (lf 8191345235418162102280) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457393) (lf 9445777904215524180028) (lf 3457393) (lf 3457393)))) (node (node (node (lf 7379454313395251101828) (lf 1144021519011135528) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 8486529178191163850776) (lf 128105521160357) (lf 128105521160357)) (node (lf 16175079569) (lf 1135032464651026532) (lf 16175079569) (lf 16175079569)) (node (lf 1728691) (lf 7305604285601620901902) (lf 1728691) (lf 1728691))) (node (node (lf 14429642887) (lf 1144031966183538774) (lf 14429642887) (lf 14429642887)) (node (lf 434227) (lf 9150593952646429409308) (lf 434227) (lf 434227)) (node (lf 139103322218709) (lf 1153019920293822476) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105067049149) (lf 8560136011600552755226) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 846764701413228684) (lf 1080956279210246184) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138001394393243) (lf 900825489865179176) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315693605) (lf 639585917098639368) (lf 7315693605) (lf 7315693605)) (node (lf 141303956250817) (lf 9445579732637779984420) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 8264866511433774596240) (lf 9297861658262689251352) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17114341567) (lf 9150620987438333214772) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930661) (lf 8117206980551277395980) (lf 68727060930661) (lf 68727060930661)) (node (lf 3383707) (lf 9445795942803289505896) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597587) (lf 138551552508028) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 8264916047727113371672) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744829) (lf 9298167925027583557696) (lf 141300197744829) (lf 141300197744829)) (node (lf 17114734767) (lf 8191075021639542636556) (lf 17114734767) (lf 17114734767))) (node (node (lf 351297264616030214) (lf 1008913530995081268) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 59926672416805) (lf 7084306414808068325404) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 9372063014101892137072) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 846754799298150414) (lf 1040503) (lf 1040503))) (node (node (lf 3320675158540593283082) (lf 1144050657881211000) (lf 3320675158540593283082) (lf 3320675158540593283082)) (node (lf 93696104730989123072213014) (lf 9150341752166807830558) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123710025162911) (lf 98417296932900) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634616894) (lf 7305649331493499338784) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218076303) (lf 1026922979286351930) (lf 122606218076303) (lf 122606218076303)) (node (lf 33538661785629) (lf 9150593959243499175976) (lf 33538661785629) (lf 33538661785629)) (node (lf 15638257831) (lf 6936696422425988169736) (lf 15638257831) (lf 15638257831)) (node (lf 3440943) (lf 1153024867290284080) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10134560903) (lf 109964250284060) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113556504708) (lf 7896044216647034552344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56080328089606) (lf 1008923977697722454) (lf 56080328089606) (lf 56080328089606)) (node (lf 16175177961) (lf 1044912086343614476) (lf 16175177961) (lf 16175177961))) (node (node (lf 88520417976457) (lf 1008913531800387648) (lf 88520417976457) (lf 88520417976457)) (node (lf 130303739076749) (lf 6862999529118679597084) (lf 130303739076749) (lf 130303739076749)) (node (lf 8053850136) (lf 846775145363636232) (lf 8053850136) (lf 8053850136)) (node (lf 1121531563521933496) (lf 8560289127390813863950) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129505521691) (lf 1134990678645768216) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 1117002669354844190) (lf 1515577) (lf 1515577)) (node (lf 70925010329633) (lf 1062952878165819452) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023743073) (lf 8707709967489032486944) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 53330676293661) (lf 123159530569824) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557138589) (lf 8412580083304722071596) (lf 106115557138589) (lf 106115557138589)) (node (lf 540493534982881380) (lf 990866690986606600) (lf 540493534982881380) (lf 540493534982881380)) (node (lf 3408193) (lf 8117459208518689669180) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92919001325703) (lf 1144021518340046878) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786647049) (lf 963886878691082264) (lf 26940786647049) (lf 26940786647049)) (node (lf 876623) (lf 1135039060915486832) (lf 876623) (lf 876623)) (node (lf 2056437) (lf 8707854071681992327180) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 117661972848726) (lf 1237015) (lf 1237015)) (node (lf 62125695688749) (lf 116561655595036) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725987057693) (lf 1112477078286237708) (lf 68725987057693) (lf 68725987057693)) (node (lf 68726792364093) (lf 8560027925209495666714) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569869) (lf 1026907586123563038) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526425) (lf 954862088323760168) (lf 12953526425) (lf 12953526425)) (node (lf 1859683) (lf 6051162634893771505672) (lf 1859683) (lf 1859683)) (node (lf 141304359002305) (lf 846766893926055972) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 123708011454623) (lf 1144046256412147824) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592303) (lf 8486511175887282241582) (lf 4362592303) (lf 4362592303)) (node (lf 128108474212521) (lf 8560289124092278980616) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375481) (lf 9445732873716808532038) (lf 3375481) (lf 3375481)))) (node (node (node (lf 106507) (lf 109964250415148) (lf 106507) (lf 106507)) (node (lf 1044936279962468516) (lf 9150666008041444212760) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16107962512) (lf 9150593984532266614870) (lf 16107962512) (lf 16107962512)) (node (lf 8121131109) (lf 8707556835206096961550) (lf 8121131109) (lf 8121131109))) (node (node (lf 270361) (lf 1117015865977405536) (lf 270361) (lf 270361)) (node (lf 1532083) (lf 8855464061865049227292) (lf 1532083) (lf 1532083)) (node (lf 1135030266232520916) (lf 1112477078420455438) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224653533) (lf 8191246166121964421146) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282651873420) (lf 864785696119324716) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738222026805) (lf 9371810772940340330536) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307497681061) (lf 8190993954647226564616) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482770506747171569856) (lf 9445624768634053771300) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8265006124671490523280) (lf 900806797093486616) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12819226783) (lf 1026937275756085306) (lf 12819226783) (lf 12819226783)) (node (lf 558507933760831588) (lf 9445372553860781031436) (lf 558507933760831588) (lf 558507933760831588)) (lf 107212853870620))))) (node (node (node (node (node (lf 286727) (lf 107214464483380) (lf 286727) (lf 286727)) (node (lf 15235063971) (lf 9297870665461944008728) (lf 15235063971) (lf 15235063971)) (node (lf 35738221944865) (lf 9150620990736868098106) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104396091621) (lf 7305604284502109274124) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2952896522) (lf 1135014320024813612) (lf 2952896522) (lf 2952896522)) (node (lf 11745468579) (lf 9372080980121890029592) (lf 11745468579) (lf 11745468579)) (node (lf 14295916691) (lf 9298240000213807661152) (lf 14295916691) (lf 14295916691)) (node (lf 16980582645) (lf 7305631307199385174030) (lf 16980582645) (lf 16980582645))) (node (node (lf 828750302635278472) (lf 1117018065000661092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93091568025198314593337380) (lf 9150666010240467468316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1826911) (lf 1112477079225761818) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 8560280126788628873242) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52229017165839) (lf 1116987275252531244) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504349) (lf 1117002670025932840) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099008067021611234) (lf 6051225685288554807304) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3383707) (lf 8560289139485441769508) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074117765) (lf 109964250251288) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063557) (lf 6862972505321892069400) (lf 99517145063557) (lf 99517145063557)) (node (lf 869299194305118368) (lf 9298239982621621616704) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 17047617710) (lf 6936714439023520940044) (lf 17047617710) (lf 17047617710))) (node (node (lf 96217938927759) (lf 1135014320561684532) (lf 96217938927759) (lf 96217938927759)) (node (lf 59927477723173) (lf 8855193845887406506012) (lf 59927477723173) (lf 59927477723173)) (node (lf 1108007568553951382) (lf 630578722608611336) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023655) (lf 1152999578522746894) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 774702708455473176) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023609) (lf 8264952079822667284510) (lf 2023609) (lf 2023609)) (node (lf 140202699579551) (lf 1153019921904435236) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114816703) (lf 9445471644047699640352) (lf 17114816703) (lf 17114816703))) (node (node (lf 8191210140627843104910) (lf 1008911879311720512) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187765) (lf 8855473075661373751336) (lf 106115557187765) (lf 106115557187765)) (node (lf 1908841) (lf 8707583853505326350344) (lf 1908841) (lf 1908841)) (node (lf 3522869) (lf 1153030364848504880) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355835527) (lf 1035935127148740636) (lf 13355835527) (lf 13355835527)) (node (lf 6912598055) (lf 9297996766251510611992) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 1117015866312949856) (lf 127008023044231) (lf 127008023044231)) (node (lf 2105585) (lf 8191201122429109239820) (lf 2105585) (lf 2105585))) (node (node (lf 1204243) (lf 1135014321366990912) (lf 1204243) (lf 1204243)) (node (lf 11142112670088899641358) (lf 9297969746852769595420) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14967087323) (lf 1112516660436992008) (lf 14967087323) (lf 14967087323)) (node (lf 17114833147) (lf 6051252716781923729434) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129237069837) (lf 109961632940060) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543145) (lf 8855446048566051340318) (lf 4362543145) (lf 4362543145)) (node (lf 15101321437) (lf 1153057307581481030) (lf 15101321437) (lf 15101321437)) (node (lf 70926889590849) (lf 9445624766435030515744) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 432380750814494744) (lf 139652204986494) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 103915996946589) (lf 1008922876307046444) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108608659657) (lf 8191201120230085984264) (lf 128108608659657) (lf 128108608659657)) (node (lf 3391845) (lf 8560280145480326545468) (lf 3391845) (lf 3391845)))) (node (node (node (lf 110511187370117) (lf 116561320149032) (lf 110511187370117) (lf 110511187370117)) (node (lf 89464347826477860678582308) (lf 1135023664531472408) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1786050) (lf 1008923978503028822) (lf 1786050) (lf 1786050)) (node (lf 2023635) (lf 8707908114877520871436) (lf 2023635) (lf 2023635))) (node (node (lf 10671562903) (lf 138552693776508) (lf 10671562903) (lf 10671562903)) (node (lf 62125695672361) (lf 1144024266984898588) (lf 62125695672361) (lf 62125695672361)) (node (lf 68176164134940) (lf 999876089398845452) (lf 68176164134940) (lf 68176164134940)) (node (lf 114852565098911132447113276) (lf 999883785980215322) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914386186381) (lf 783718703803252776) (lf 103914386186381) (lf 103914386186381)) (node (lf 1531963) (lf 9297969753449839362088) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 8190984947447971807240) (lf 15369789603) (lf 15369789603)) (node (lf 141304358772929) (lf 1062939679261065252) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 123705863938193) (lf 6198808653873847435288) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523341883) (lf 900822192135553076) (lf 8523341883) (lf 8523341883)) (node (lf 9150666052579048063176) (lf 9445795890026731372552) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3539321) (lf 9445732885811436437596) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 14228676752) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 8264898033328603856920) (lf 29140078370853) (lf 29140078370853)) (node (lf 96716463925156082222497824) (lf 1080973874617516096) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 138554573168868) (lf 8707556834106585333772) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 95118293082253) (lf 1008913530592428078) (lf 95118293082253) (lf 95118293082253)) (node (lf 11678351522) (lf 954849992890368028) (lf 11678351522) (lf 11678351522)) (node (lf 8043744303020015894674) (lf 9372081019704308629600) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 9445453619753585475598) (lf 16980549861) (lf 16980549861))) (node (node (lf 828750302635278472) (lf 1117019164512288870) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846777897163571364) (lf 9372080982320913285148) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825364418591) (lf 87964353167392) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345000124) (lf 8707863086577828479002) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550798358) (lf 1080959577745129518) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860061) (lf 1026937274548125736) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008066820260004) (lf 8117261021547782684680) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490079) (lf 9445777891021384646692) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 1026927927625547800) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 9371729699350954491928) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119008) (lf 9372081002112122585152) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129722695729) (lf 8560027917512914272268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 95668115988614) (lf 116561320296506) (lf 95668115988614) (lf 95668115988614)) (node (lf 11611185293) (lf 6862963500321660567580) (lf 11611185293) (lf 11611185293)) (node (lf 8120967255) (lf 639585921863368712) (lf 8120967255) (lf 8120967255)) (node (lf 113643749955258445950943288) (lf 8707709957593427836942) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 981886983952629915) (lf 109961364504600) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564839) (lf 7084387480700872769566) (lf 1564839) (lf 1564839)) (node (lf 1144037465621446814) (lf 135804450734128) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023841401) (lf 999887084515098656) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 18144022470681) (lf 1144019868133081152) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399665325) (lf 9298275998224501112872) (lf 103916399665325) (lf 103916399665325)) (node (lf 66528037642343) (lf 8117306057544056471560) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506487) (lf 1153042459476590640) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 1144021518205829148) (lf 1122313) (lf 1122313)) (node (lf 11745419427) (lf 116561655562264) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575395639430) (lf 1080989268317175908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17248952553) (lf 8117459182130410602508) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161240211) (lf 123158725681248) (lf 14161240211) (lf 14161240211)) (node (lf 12819226767) (lf 954868684588318748) (lf 12819226767) (lf 12819226767)) (node (lf 14967070931) (lf 639588116323221516) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 8117288053041151606810) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241394717) (lf 1116978479159509020) (lf 6241394717) (lf 6241394717)) (node (lf 8120639529) (lf 9150666011339979096094) (lf 8120639529) (lf 8120639529)) (node (lf 15101321377) (lf 1153057309192093790) (lf 15101321377) (lf 15101321377)) (node (lf 70926621089889) (lf 9445723845626832846880) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 106113677910173) (lf 1117015862554853472) (lf 106113677910173) (lf 106113677910173)) (node (lf 7084401006900703232156) (lf 9371909854331165917228) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136904835915945) (lf 8117459179931387346952) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457383) (lf 8707863105269526151228) (lf 3457383) (lf 3457383)))) (node (node (node (lf 110512261243017) (lf 1080971124227833896) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 9150593950447406153752) (lf 128104447402149) (lf 128104447402149)) (node (lf 16175079625) (lf 1117015867118256224) (lf 16175079625) (lf 16175079625)) (node (lf 2056371) (lf 6051225688587089690638) (lf 2056371) (lf 2056371))) (node (node (lf 14429642899) (lf 1080981571400237142) (lf 14429642899) (lf 14429642899)) (node (lf 504430099387744296) (lf 9298122869240100470812) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 139103053766869) (lf 1044933529236733964) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224768189) (lf 7305757414586021543962) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121506840682637) (lf 116559508013096) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819341499) (lf 8486340035802906968104) (lf 12819341499) (lf 12819341499)) (node (lf 7315726437) (lf 5682236760618164142088) (lf 7315726437) (lf 7315726437)) (node (lf 141304224686305) (lf 8191201135623248773156) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 123708011454617) (lf 954848893110288408) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 1144024268595511348) (lf 12953575611) (lf 12953575611)) (node (lf 9150666052578913616040) (lf 639588116121894924) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3441021) (lf 8707908159957497610334) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335431) (lf 126456924602470) (lf 1335431) (lf 1335431)) (node (lf 450384154677518370) (lf 9297915701458217795608) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 96718788228421268019740704) (lf 1008922877649223744) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 138554371768492) (lf 6936696424625011425292) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 94568470151309) (lf 878307492533633076) (lf 94568470151309) (lf 94568470151309)) (node (lf 1417261) (lf 9297870667660967264284) (lf 1417261) (lf 1417261)) (node (lf 16376307922) (lf 9372081021903331885156) (lf 16376307922) (lf 16376307922)) (node (lf 16443547829) (lf 8191093037137563779086) (lf 16443547829) (lf 16443547829))) (node (node (lf 3320549056651515281418) (lf 1135039060579942512) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 1098981675319574692) (lf 8412471989217083588638) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123710025195735) (lf 1044933530578911264) (lf 123710025195735) (lf 123710025195735)) (node (lf 2089087) (lf 9445795899922336022554) (lf 2089087) (lf 2089087))) (node (node (lf 88521357582479) (lf 864793392700719162) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221912093) (lf 8265105207707556298792) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257891) (lf 9445426594857286320136) (lf 15638257891) (lf 15638257891)) (node (lf 3457321) (lf 999902477677985840) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764917767) (lf 1135014318682636312) (lf 4764917767) (lf 4764917767)) (node (lf 8412526040113757855906) (lf 8412526029114077249560) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1859779) (lf 131955624050800) (lf 1859779) (lf 1859779)) (node (lf 13577380161132188991536) (lf 891789696731316236) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 88520417992841) (lf 109964250579008) (lf 88520417992841) (lf 88520417992841)) (node (lf 15906218125) (lf 9297933718055750565916) (lf 15906218125) (lf 15906218125)) (node (lf 8053850198) (lf 74770213634056) (lf 8053850198) (lf 8053850198)) (node (lf 1153058410315284712) (lf 8560280120191559106574) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214830107) (lf 1026904287588679704) (lf 2214830107) (lf 2214830107)) (node (lf 2023591) (lf 116561655611422) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 999902483382517820) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023808625) (lf 8117414157129253093408) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 53328528793625) (lf 138551888052348) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021037) (lf 8855247897879028072492) (lf 139100906021037) (lf 139100906021037)) (node (lf 62129454227497) (lf 9445471630853560107016) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506491) (lf 1062977062656868400) (lf 3506491) (lf 3506491)))) (node (node (node (lf 21991843241990) (lf 1008913529518686238) (lf 21991843241990) (lf 21991843241990)) (node (lf 8486285992611741450374) (lf 1080973871933161496) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012041) (lf 1117019164847833190) (lf 15638012041) (lf 15638012041)) (node (lf 811059) (lf 9445624755439914237964) (lf 811059) (lf 811059))) (node (node (lf 3489857554) (lf 136352865214584) (lf 3489857554) (lf 3489857554)) (node (lf 12819226767) (lf 9150449837458353291292) (lf 12819226767) (lf 12819226767)) (node (lf 16846119067) (lf 806229005090111500) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 738675004505620506) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 4093878285) (lf 116558836924446) (lf 4093878285) (lf 4093878285)) (node (lf 12416622745) (lf 6641611585233067819048) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474209) (lf 5239505895649074839560) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002361) (lf 8707908125872637149216) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 123705863954585) (lf 1117018061578109028) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808193998979228) (lf 9150422825756193669166) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 132506789388457) (lf 8560280116893024223240) (lf 132506789388457) (lf 132506789388457)) (node (lf 3482023) (lf 9445795918614033694780) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7379454317793297612932) (lf 878300894926897196) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 8855464059666025971736) (lf 128104447385737) (lf 128104447385737)) (node (lf 16107962568) (lf 1117024663211278448) (lf 16107962568) (lf 16107962568)) (node (lf 9224480056518695862450) (lf 8117261024846317568014) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7895918115861830975622) (lf 1026943873429831776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 483379) (lf 9298167905236374257692) (lf 483379) (lf 483379)) (node (lf 123709890928797) (lf 1153057303689166860) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719085) (lf 8707709964190497603610) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990879889489084556) (lf 1116985076229275688) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16845856923) (lf 8265006128515753967656) (lf 16845856923) (lf 16845856923)) (node (lf 107598678076773038304280612) (lf 6936615357632695353352) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141303956119745) (lf 8117459195324550135844) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8265006124671624773784) (lf 6198817661073102192664) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12819325103) (lf 1008916280176803898) (lf 12819325103) (lf 12819325103)) (node (lf 62129722662957) (lf 8190993956846249820172) (lf 62129722662957) (lf 62129722662957)) (lf 3473791)))) (node (node (node (node (lf 1597603) (lf 139651064135806) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 8412490000317058220056) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744801) (lf 9371954901322555981888) (lf 141300197744801) (lf 141300197744801)) (node (lf 17114652847) (lf 8560009903114404757516) (lf 17114652847) (lf 17114652847))) (node (node (lf 351306060709052422) (lf 1026927929504596020) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 33538393350157) (lf 954855490448588828) (lf 33538393350157) (lf 33538393350157)) (node (lf 6376054855) (lf 9372081028500401651824) (lf 6376054855) (lf 6376054855)) (node (lf 974951) (lf 990869989521489934) (lf 974951) (lf 974951))) (node (node (lf 102815008792731) (lf 1144052856904466556) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 7895981169550786134046) (lf 1515699) (lf 1515699)) (node (lf 140202833862815) (lf 846775147242684452) (lf 140202833862815) (lf 140202833862815)) (node (lf 17249067259) (lf 8117306070738196004896) (lf 17249067259) (lf 17249067259))) (node (node (lf 122606218043535) (lf 1116994971833925690) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810925) (lf 8486529186987256873000) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608413863) (lf 7305631303900850290696) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375413) (lf 990900775847247920) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208302727) (lf 116561320050716) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113757855876) (lf 8264979098121896673304) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 459414446226857990) (lf 1080981571735781462) (lf 459414446226857990) (lf 459414446226857990)) (node (lf 17248952557) (lf 1062926485121531916) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940489) (lf 1026927930309902400) (lf 9731940489) (lf 9731940489)) (node (lf 130304812884109) (lf 7084360458003596869660) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794139) (lf 1112497968739041288) (lf 1794139) (lf 1794139)) (node (lf 1153058410315186360) (lf 8707863079980758712334) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1946378253) (lf 1143997877900525592) (lf 1946378253) (lf 1946378253)) (node (lf 4362543157) (lf 1144024267119116318) (lf 4362543157) (lf 4362543157)) (node (lf 8657838173) (lf 1112518862949941308) (lf 8657838173) (lf 8657838173)) (node (lf 70927023743041) (lf 9445579730438756728864) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 53330676293657) (lf 125358553825380) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472885) (lf 8855301941074556616748) (lf 139101174472885) (lf 139101174472885)) (node (lf 504460889471877160) (lf 999873890375565320) (lf 504460889471877160) (lf 504460889471877160)) (node (lf 3440961) (lf 8191246184813662093372) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187370119) (lf 878296496611885096) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128485) (lf 1008922874964869144) (lf 57727649128485) (lf 57727649128485)) (node (lf 647179) (lf 1144046260170244208) (lf 647179) (lf 647179)) (node (lf 2007267) (lf 9445723834631716569100) (lf 2007267) (lf 2007267))) (node (node (lf 2080579607) (lf 123159530987616) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622121) (lf 963880281889751068) (lf 35737416622121) (lf 35737416622121)) (node (lf 68176164135002) (lf 806234502648332300) (lf 68176164135002) (lf 68176164135002)) (node (lf 114852675792889672658419804) (lf 8707601877799440515098) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280076) (lf 1080950781652107294) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16711688377) (lf 8412526037910170271784) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 630578717843881992) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969585) (lf 891802890870849572) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 88521223381137) (lf 1135043455203901560) (lf 88521223381137) (lf 88521223381137)) (node (lf 4362592287) (lf 9150593962542034059310) (lf 4362592287) (lf 4362592287)) (node (lf 136905372803273) (lf 8707863076682223829000) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408249) (lf 8707908146763358076998) (lf 3408249) (lf 3408249)))) (node (node (node (lf 122891) (lf 116561320181804) (lf 122891) (lf 122891)) (node (lf 1044928033423917192) (lf 9298239960631389061144) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131956429357200) (lf 9150666042126304673878) (lf 131956429357200) (lf 131956429357200)) (node (lf 8121131061) (lf 9445426598155821203470) (lf 8121131061) (lf 8121131061))) (node (node (lf 204809) (lf 1135030264486920288) (lf 204809) (lf 204809)) (node (lf 1466531) (lf 9150611967044938924060) (lf 1466531) (lf 1466531)) (node (lf 1008927827197329564) (lf 990890333842407438) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224653501) (lf 8560181047596826542106) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282853224588) (lf 109962706681900) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738222026797) (lf 116561655693352) (lf 35738222026797) (lf 35738222026797)) (node (lf 134706081112293) (lf 8559928836122088685576) (lf 134706081112293) (lf 134706081112293)) (node (lf 9482770506746634698944) (lf 8191345250811324891172) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1335331) (lf 8264852997332330070040) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 1117009268303659066) (lf 17114325167) (lf 17114325167)) (node (lf 504463088763568172) (lf 5903651734897633214476) (lf 504463088763568172) (lf 504463088763568172)) (lf 107212988088350))))) (node (node (node (node (node (lf 286739) (lf 107214867136570) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 6641584554839210524696) (lf 1368227) (lf 1368227)) (node (lf 70922862567473) (lf 116561655889984) (lf 70922862567473) (lf 70922862567473)) (node (lf 132507057823917) (lf 8117261023746805940236) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 24191134965770) (lf 1144021519279570988) (lf 24191134965770) (lf 24191134965770)) (node (lf 12550791341) (lf 6641539521041959993372) (lf 12550791341) (lf 12550791341)) (node (lf 14698602707) (lf 9372026976508780085344) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 8117288046444081840142) (lf 16712114405) (lf 16712114405))) (node (node (lf 87971199107208) (lf 1135032463510175844) (lf 87971199107208) (lf 87971199107208)) (node (lf 103916265447589) (lf 9298239962830412316700) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 98416625844250) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104127525053) (lf 8707854079378573721626) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 34636696870927) (lf 1135001673762045996) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860085) (lf 1144024267790204968) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003074085041039229092) (lf 693629112627183624) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490077) (lf 8707863092075386617892) (lf 3490077) (lf 3490077)))) (node (node (node (lf 90169349832837) (lf 116561320017944) (lf 90169349832837) (lf 90169349832837)) (node (lf 125906229469349) (lf 8264925054926368129048) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 9372026958916594040896) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17047535790) (lf 7305649320498383061004) (lf 17047535790) (lf 17047535790))) (node (node (lf 86871083442310) (lf 1144021519816441908) (lf 86871083442310) (lf 86871083442310)) (node (lf 59926403915789) (lf 9150341751067296202780) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108003719927611542) (lf 1112466082901360648) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023639) (lf 7305757407988951777294) (lf 2023639) (lf 2023639))) (node (node (lf 120409073868947) (lf 783709907710230552) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564851) (lf 8412526032412612132894) (lf 1564851) (lf 1564851)) (node (lf 1144037465621479638) (lf 1153057305299779620) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114587327) (lf 846764694902800416) (lf 17114587327) (lf 17114587327))) (node (node (lf 8191210140627843072142) (lf 1080969473349779520) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187757) (lf 9150620980841263448104) (lf 106115557187757) (lf 106115557187757)) (node (lf 62129454243941) (lf 9445453616455050592264) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359031) (lf 999920069864292400) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 1080971123422527516) (lf 13355901063) (lf 13355901063)) (node (lf 11342766243) (lf 900825488791437336) (lf 11342766243) (lf 11342766243)) (node (lf 1035945575462789314) (lf 1135030264822464608) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 141303419347177) (lf 8560136003903971360780) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 221203) (lf 1144021520621748288) (lf 221203) (lf 221203)) (node (lf 1360121175547961382) (lf 7084387479601361141788) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14832853203) (lf 1062947927477813256) (lf 14832853203) (lf 14832853203)) (node (lf 16980599003) (lf 720660605996105754) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569883) (lf 116558702706716) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543129) (lf 8855464062964560855070) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490653) (lf 999920075568562268) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889525345) (lf 8191345248612301635616) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 432380750814478360) (lf 1008923973939626070) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 139100905971885) (lf 1080980470345105452) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608659625) (lf 8560136001704948105224) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457381) (lf 8707854098070271393852) (lf 3457381) (lf 3457381)))) (node (node (node (lf 92919001391241) (lf 1008913530189774888) (lf 92919001391241) (lf 92919001391241)) (node (lf 89464347826474012186542088) (lf 8412679151501408124952) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6375989319) (lf 1026938377012543574) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 9445777877827245113356) (lf 2023603) (lf 2023603))) (node (node (lf 10268893319) (lf 1008923977362178134) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446957) (lf 1008922875233304604) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709890978005) (lf 999897532962947084) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792886373586534460) (lf 1044919782925008922) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230797) (lf 810740301567524904) (lf 121506572230797) (lf 121506572230797)) (node (lf 11585104751533025091634) (lf 954865386858692648) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15504007331) (lf 8559919828922833928200) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751857) (lf 1153011673150652452) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 123708011454621) (lf 6641530511643681980440) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228243487) (lf 8264979113515059462196) (lf 4228243487) (lf 4228243487)) (node (lf 9150666052579048063144) (lf 5682236762817187397644) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375485) (lf 8707908158857985982556) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 117660831580246) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 8412471985918548705304) (lf 55528357437477) (lf 55528357437477)) (node (lf 96718788228421268288241712) (lf 1117002671636545600) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135039063399366828) (lf 9445426597056309575692) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 774704907479523460) (lf 1116999921649516590) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12483674284) (lf 8264852999531353325596) (lf 12483674284) (lf 12483674284)) (node (lf 134155184283858) (lf 8855473108646722584676) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549845) (lf 738668407435853838) (lf 16980549845) (lf 16980549845))) (node (node (lf 101165808427144) (lf 1135033563021803622) (lf 101165808427144) (lf 101165808427144)) (node (lf 9002857885867424759972) (lf 7084306415907579953182) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 4649011904371877396558) (lf 98417028497440) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 9445872513899808129212) (lf 9445732849527552720922) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88521357615255) (lf 864790094165835828) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977645) (lf 1080980470076669992) (lf 35738221977645) (lf 35738221977645)) (node (lf 1099008067021611172) (lf 8191047997842755108872) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3457315) (lf 9445795905419894161444) (lf 3457315) (lf 3457315)))) (node (node (node (lf 2617319431) (lf 1035935126880305176) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 6862999526919656341528) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620096901280) (lf 117661972889686) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 70926084186161) (lf 8707601870102859120652) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 79724190736521) (lf 1008913531397734458) (lf 79724190736521) (lf 79724190736521)) (node (lf 15906218149) (lf 7084324429206577840156) (lf 15906218149) (lf 15906218149)) (node (lf 6510272537) (lf 806232303356608520) (lf 6510272537) (lf 6510272537)) (node (lf 141303956283625) (lf 9445579720543152078862) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 981886983818403986) (lf 116558434271256) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564823) (lf 8265006123018195828766) (lf 1564823) (lf 1564823)) (node (lf 1843297) (lf 122057803939888) (lf 1843297) (lf 1843297)) (node (lf 70927023841393) (lf 1044923081459892256) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 35736342749213) (lf 14228717712) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665309) (lf 6862999537914772619308) (lf 103916399665309) (lf 103916399665309)) (node (lf 62129454243881) (lf 8191093033839028895752) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522871) (lf 1044957166320730160) (lf 3522871) (lf 3522871)))) (node (node (node (lf 21991843241990) (lf 878294296917508126) (lf 21991843241990) (lf 21991843241990)) (node (lf 15503515811) (lf 963880281621315608) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 1117018065336205412) (lf 15638012103) (lf 15638012103)) (node (lf 1007733) (lf 8191246158425383026700) (lf 1007733) (lf 1007733))) (node (node (lf 945853788618670227) (lf 125357748936804) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564847) (lf 7896071240443822080028) (lf 1564847) (lf 1564847)) (node (lf 16846151899) (lf 806222408020246540) (lf 16846151899) (lf 16846151899)) (node (lf 16846119099) (lf 8560009910810986151962) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537319477261) (lf 1134992877669023772) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639513) (lf 7084324435803647606824) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490593) (lf 1062977067421630568) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926621089857) (lf 8560289137286418513952) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 123705863954589) (lf 1135030261064368224) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697948) (lf 9371954890327439704108) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108608430249) (lf 8707754990291166740488) (lf 128108608430249) (lf 128108608430249)) (node (lf 3539303) (lf 9445732868219250393148) (lf 3539303) (lf 3539303)))) (node (node (node (lf 6198790635083801870468) (lf 1116999921246863400) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 9298167903037351002136) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101141137) (lf 1135030265627770976) (lf 15101141137) (lf 15101141137)) (node (lf 1859795) (lf 693632411162066958) (lf 1859795) (lf 1859795))) (node (node (lf 10671546503) (lf 1117010368419266646) (lf 10671546503) (lf 10671546503)) (node (lf 504438345926295596) (lf 8486511165991677591580) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 121510733455517) (lf 1112516660705427468) (lf 121510733455517) (lf 121510733455517)) (node (lf 139105067180253) (lf 8117414153830718210074) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121508719763613) (lf 1026913083681701928) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685107355) (lf 8855274917277769089064) (lf 12685107355) (lf 12685107355)) (node (lf 59930430971941) (lf 5903597689503081414664) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224686273) (lf 8560136017098110894116) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 123708011454609) (lf 8264843990133075312664) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575599) (lf 1117009267901005876) (lf 12953575599) (lf 12953575599)) (node (lf 1941613) (lf 6936615359831718608908) (lf 1941613) (lf 1941613)) (node (lf 3539325) (lf 9445777922907221852254) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597575) (lf 131954482741360) (lf 1597575) (lf 1597575)) (node (lf 450388552992489509) (lf 9371702677753190219800) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 96718788228420168508112928) (lf 8855446067257749012544) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 17114734823) (lf 7305631306099873546252) (lf 17114734823) (lf 17114734823))) (node (node (lf 94568470126724) (lf 109964250480692) (lf 94568470126724) (lf 94568470126724)) (node (lf 33538393350181) (lf 6420223628153316507676) (lf 33538393350181) (lf 33538393350181)) (node (lf 134155184283858) (lf 9150666050922397696102) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443416757) (lf 8560027918612425900046) (lf 16443416757) (lf 16443416757))) (node (node (lf 3320675158540660465674) (lf 1144046259834699888) (lf 3320675158540660465674) (lf 3320675158540660465674)) (node (lf 516153) (lf 8486258965512056012830) (lf 516153) (lf 516153)) (node (lf 140202833862875) (lf 1153019921635999776) (lf 140202833862875) (lf 140202833862875)) (node (lf 14093889002893577470046) (lf 738678303040503840) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 105014166282383) (lf 116560715972666) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311917) (lf 8412724196293774934056) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608643271) (lf 6051252706886319079432) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522857) (lf 1044938474622779440) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4765048839) (lf 878300893853155356) (lf 4765048839) (lf 4765048839)) (node (lf 8412490009117514285188) (lf 8486313005409049673752) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56080865017927) (lf 136353670561912) (lf 56080865017927) (lf 56080865017927)) (node (lf 1657395039200673840) (lf 990868890009862156) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 9731956873) (lf 116561320345664) (lf 9731956873) (lf 9731956873)) (node (lf 103915460010125) (lf 7084333436405832597532) (lf 103915460010125) (lf 103915460010125)) (node (lf 6443155480) (lf 98415417884680) (lf 6443155480) (lf 6443155480)) (node (lf 9445854497302812360888) (lf 8707854072781503954958) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143888236557) (lf 1080947483117223960) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023575) (lf 1026930676807270430) (lf 2023575) (lf 2023575)) (node (lf 8657838175) (lf 1112511166368432188) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808609) (lf 8191201133424225517600) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 53330676293663) (lf 139651399680126) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 9297969755648862617644) (lf 139100906021021) (lf 139100906021021)) (node (lf 66527500738601) (lf 846751500763267080) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522875) (lf 1153049056546455600) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2684551177) (lf 1080971123556745246) (lf 2684551177) (lf 2684551177)) (node (lf 1384489) (lf 1117002668952191000) (lf 1384489) (lf 1384489)) (node (lf 127556839325832) (lf 1144040762612105318) (lf 127556839325832) (lf 127556839325832)) (node (lf 111830139851395718072385586) (lf 8191345237617185357836) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3489890322) (lf 138551888470140) (lf 3489890322) (lf 3489890322)) (node (lf 26941189365801) (lf 9298023790048298139676) (lf 26941189365801) (lf 26941189365801)) (node (lf 9224371956933029675162) (lf 1112473779751305228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492541) (lf 8117306067439661121562) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6241361933) (lf 963857191340261406) (lf 6241361933) (lf 6241361933)) (node (lf 16711622837) (lf 6862999535715749363752) (lf 16711622837) (lf 16711622837)) (node (lf 17248821409) (lf 5682227753418909384712) (lf 17248821409) (lf 17248821409)) (node (lf 141304359002353) (lf 9445777888822361391136) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 106113677910161) (lf 1117024658647875696) (lf 106113677910161) (lf 106113677910161)) (node (lf 1564735) (lf 116561655742510) (lf 1564735) (lf 1564735)) (node (lf 136904835899593) (lf 8707854069482969071624) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539313) (lf 8560280150977884684358) (lf 3539313) (lf 3539313)))) (node (node (node (lf 7379454317793767399558) (lf 878304193461829676) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160329) (lf 9150620972045170425880) (lf 128105521160329) (lf 128105521160329)) (node (lf 15034024080) (lf 1135043459767304312) (lf 15034024080) (lf 15034024080)) (node (lf 2007157) (lf 8191048001141289992206) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 1035951072684589152) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 9371954881531346681884) (lf 417827) (lf 417827)) (node (lf 139103322218653) (lf 806229005224329230) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304224719069) (lf 9445579727140221845530) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990895282853224602) (lf 1134999474738790440) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9224227824150620029082) (lf 8412580081105698816040) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132963) (lf 7305550239107557474312) (lf 130307766132963) (lf 130307766132963)) (node (lf 9482770506747171700960) (lf 8560181053094384680996) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8265006124671624773776) (lf 6641539518842936737816) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325087) (lf 1117002671233892410) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930605) (lf 8559928838321111941132) (lf 68727060930605) (lf 68727060930605)) (lf 3539327)))) (node (node (node (node (lf 873787397950718084) (lf 878287699444989976) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 8855211858086892765208) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728441) (lf 8855464081656258527296) (lf 141300197728441) (lf 141300197728441)) (node (lf 17047617766) (lf 8707583855704349605900) (lf 17047617766) (lf 17047617766))) (node (node (lf 351306061715726346) (lf 1035935128759353396) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 59927477755949) (lf 8264898035527627112476) (lf 59927477755949) (lf 59927477755949)) (node (lf 5839052823) (lf 9372081032898448162936) (lf 5839052823) (lf 5839052823)) (node (lf 974935) (lf 999877188910448654) (lf 974935) (lf 974935))) (node (node (lf 120407194837147) (lf 702645114417414168) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 8264916051025648255006) (lf 1564857) (lf 1564857)) (node (lf 140202699612375) (lf 1044933530847346724) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249067231) (lf 8191093047033168429088) (lf 17249067231) (lf 17249067231))) (node (node (lf 7010483411371519295630) (lf 1135009370343440442) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570810909) (lf 8855464068462118993960) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504007367) (lf 8117288043145546956808) (lf 15504007367) (lf 15504007367)) (node (lf 3391797) (lf 999907975236206640) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 963877533110681628) (lf 13355786375) (lf 13355786375)) (node (lf 3154452519) (lf 8412553050711841521688) (lf 3154452519) (lf 3154452519)) (node (lf 127008023060679) (lf 1117010368754810966) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974509) (lf 1152998479011119116) (lf 1974509) (lf 1974509))) (node (node (lf 10805715085) (lf 1035935129564659776) (lf 10805715085) (lf 10805715085)) (node (lf 1062952877763625100) (lf 7896017197248293535772) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376104027) (lf 990890333439754248) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 9445732842930482954254) (lf 8523849851) (lf 8523849851))) (node (node (lf 4093878299) (lf 756690508969213980) (lf 4093878299) (lf 4093878299)) (node (lf 3825639465) (lf 1026937273877037086) (lf 3825639465) (lf 3825639465)) (node (lf 6510321697) (lf 1153024867290284083) (lf 6510321697) (lf 6510321697)) (node (lf 70927023611969) (lf 8117459193125526880288) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 288248520107065368) (lf 131955623592048) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 106115557073053) (lf 9298023798844391161900) (lf 106115557073053) (lf 106115557073053)) (node (lf 540493534982864936) (lf 1062924286098276360) (lf 540493534982864936) (lf 540493534982864936)) (node (lf 3522881) (lf 8707755018878469062716) (lf 3522881) (lf 3522881)))) (node (node (node (lf 84122371432581) (lf 878300894658461736) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 1026937273474383896) (lf 57727112224777) (lf 57727112224777)) (node (lf 876635) (lf 1135043458961997944) (lf 876635) (lf 876635)) (node (lf 2007251) (lf 8560289126291302236172) (lf 2007251) (lf 2007251))) (node (node (lf 2080563207) (lf 125358554243172) (lf 2080563207) (lf 2080563207)) (node (lf 62125695688745) (lf 1008916278163537948) (lf 62125695688745) (lf 62125695688745)) (node (lf 52782799994908) (lf 98415686320140) (lf 52782799994908) (lf 52782799994908)) (node (lf 114852675792889672658419772) (lf 846761396367917082) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88521223397517) (lf 1116979578671136798) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 8486313014205142695976) (lf 12416524441) (lf 12416524441)) (node (lf 7181492323) (lf 6936606350433440595976) (lf 7181492323) (lf 7181492323)) (node (lf 141304358969569) (lf 990882084149395492) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 106113677893785) (lf 1144050654458658936) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523358271) (lf 8486529190285791756334) (lf 8523358271) (lf 8523358271)) (node (lf 136905372803241) (lf 9445732839631948070920) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424633) (lf 9445795924111591833670) (lf 3424633) (lf 3424633)))) (node (node (node (lf 221195) (lf 1008913530458210348) (lf 221195) (lf 221195)) (node (lf 8560118005452542083208) (lf 9372026936926361485336) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 49483795292178) (lf 8855464099248444571744) (lf 49483795292178) (lf 49483795292178)) (node (lf 8389566565) (lf 6051252710184853962766) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214797321) (lf 1144037463741677664) (lf 2214797321) (lf 2214797321)) (node (lf 1466515) (lf 8855473069064303984668) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520860) (lf 1112510063769780238) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224522429) (lf 8707755000186771390490) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1302559) (lf 116559776448556) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 1026930677478359080) (lf 35738222026781) (lf 35738222026781)) (node (lf 130307766132901) (lf 8707502788712033533960) (lf 130307766132901) (lf 130307766132901)) (node (lf 9482770504547611443392) (lf 8560280132286187012132) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 10699552943005363372067) (lf 8412426949922274918424) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17114325151) (lf 8412724206189379584058) (lf 17114325151) (lf 17114325151)) (node (lf 558507933760831532) (lf 6051225687487578062860) (lf 558507933760831532) (lf 558507933760831532)) (lf 107213659177000))))))
set_option maxRecDepth 524288 in
private def p31460 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x468e17d9008a343131427e519f8256467600980a6a3371b2c3945199863e042a8cbc2cd06714656353804109510dde17d83f706ed464e2398c24a31f463c0a7813902a6381a8c8c2d10159463e8c7815b028e37f28c7ce1902863b328c6c6db1355462e2a590c2a31319a42d18626a30f43fc0535185853a02128c1c2fb06ed4606168828c894f1a9c253517f8dae1b6c7a6517d855a45ee1018290a2f307dc0f9835b084d45de2408674a2eb098c8115173802604c28a2c2d122891e363e1878c959f12c45675171853e02128b7c53f09bd45b6205916ba2d611cc23689a0a2d7269c2378c0ca2d303fc02b5167865e10928b2c02b22c703fc028516181fa457e1318056a27300ac89c515d81f6034a8adc64308e945668a98674a2af03f402b5155840608e28a9c43508c9454601c80b7014d453e104801ea29b193423a514b807202bc054514985a2189285ec4c52179429e35390a6a28f0b443135145852600540565143a1ba0ce43598780a283064c879513f899e1192637c53d18dd44f629e84dca277154c23b513984c6014a89bc365052144d6268812ca267082414946f98a9e1be2898c323064a129a897c427225b0fb41678292a257008c081827100f10a0e3228282a21700948855129886a19d2893c021017a0242892c4c508c9448e156906aa243080c119511f82be024288ec35b0849446e29984e0a233155c86151178542021288ac40305dd441e05c8199220d444e00a8292a2230ab482b510f804a43f610190fca21b152c23d50ab807202dc054445d826a117422c90aaa2170ab404b50e78526439c1475109a06a0a4a883c2d10155441605890f12207002c0535101815a43fe00b8464a1fb0ab411950fb898a14aa87cc2d120d543de347870aa1eb00e405780a6816b00e405a80a6a1e7134409550f1816243be0b68090a1db1a9c3518526a1d7080c00f50e986de04b2873c203057d439610182928df31c7c29546ed8dda1be433a50e386e21b42870ca590966318286fc2ab040608da86ec41d08460ce286dc2ff05fa007a86cc7810c361dea86bc2d1015143560c8812aa1a71c7c29350d180f6052404150cf80e601c41af8108a19b06540cb8338a19709047fb50c986be04323d3c0ed09490fe635183f90f4d1ca63518728a18f1afc34d872f0e31431617c83550621430e322847aa183384c0a28f2aa17f0c8c18f81a8a17b152427f504f8d42413a35ec6a106ba177435e50938d421af23f8d0930fe140863509020a1770fcc3b1842ca1730544771436985ea044c1b450b785ea0da285ac323063e067a859c7f30fe142c62618189022942be197842ca15b078c21550ab818e0452854c70709fd413e2f1904ea14f120425347bf8f7e1f043f747a18fc21e823d8c7f30f6142962e490a38496168a850c5770ce9427e35085d90d6d1e2e17a83e302261a641a780dd0f1542761f8842ca13719ac386509987fa188a842c68d2109425e1ac905387e6109a80bc2650636405c3c8478b831a0c6c829878a8f4b056470347838f061e9284ac2f9077a0d443488310a1271fcc3ed47958faa1e52848c6090e1d423e3de87df8fc21f7a846cf631ede0a74716508b8d1a1c3218ac2f90629422676f813d1c65421e17c835106214216302870a834b1e7c3ee41a183420cbc0d25083828237f2840c6690e1141fe348870ca0fb1e0c3df507b87e610b23e6c7d50f9941e6350868720ea0c8435b50778d421a2c1ab86b6a0eb158c2d1479f8fd61e7a3d3c6cd0e511e163c287a706351f263f987c88fa71f543e950738d2a0c4a838c2fb0d461b3433a430f85f20c3a189c2f906250f861f0906f8d820d9e17a8366a0db1f243f98790a0d7080c146506786be419a834c0e30215419e074810aa0cb120424a4713899604aa186c2f906191c3e389865b0e1d412635380e9090212922c7c6a10d0e411a2c4c4150636405c3dc442f8d424122087c5890cba163a083c10f0646041a215c42f063e10aa643cc1d190e1d3c645506386be0434199827ea0c3308c64c87331935417e3498584a0bb0d7c140505b8ada16f282cc2bb20af0094049505586ba1af2829c7e10f51112e218844aa0a31a84827c3610d7912663538465090e147c36584a5065e1ca2248c4910cbe1262826c65b0cd6123a141c71f0c4909f613e83210505411e1b086ba94c7411c531504b86c61af2824c3630d752e265c88b8b095a2e22823ca5d208b12b452d50438a9a14b2820c6870d6940fe078852507fe12943358728a07b0a64042503b8c5a15b42fe503986a210a281bc25f00a540d600e8464a0670ad43085031899a19d2817c63f0c2140b615a8612a05713442324247848e09ea814c64308f1021603d8084a04f1924308502584b6408e0188052a0431a1435c501f801e0ad4049409d80fa027280ec25d203715c410a501986b610b280bc7f30f4d405600e80150b32112a809c0330139404613a8072a01f18fc23c500d82020ce2805c6a504960ce2804c3f90d9a0dda803c35f01d2129c085803f00da112a802c35b03be0422801c3dd036e1052800c35b03d2043264bd001192e16d45d350018b4e16ac5d44a5f896612b452f4fff8b4e15742ba4c67867a0bcc109838f0609297e52f8c671ffb03a42524ffb808e11327fcc33d06f6103a7fbc55d0b253fd619e83471471) (ReplayFast.packedGroup 6 0xe1c27152f18db6138a977c4c124114bb615a8290a513119c24e9288a5d7064405352e98322454280bc02b2312026c029805107ce037416b9016a5cf006414852e5827a3b6a971c03108714b860a28082a5bf09042d58266a5bb08cc11b85d120ed4b6e2f19046a5b309242ec827a849b007c86d824d06714b5e3638464a5ab074405281a6a4df0b540cb80aa88a7114c93752d382da13f2968c55308f54b3e1f69182a59b011405452cb8d7e1c62964c6910d92460c18f83f5239e0c3a963c73307be1042962c3dd08214b0e1e490c4a58304741bb4c4b98962e145c085a916fd312e96085b70b62312a960cc550b56313a95fc6c50e514af63248474a23712fc88d52bb8f2a1e8a3c9c2650f2615d295cc4cb09f94ade37d87808f271eac3c952b58d5a423c20752b3828a130426f52b1827a020a957c439095e034a956c199014d4aae07e80d2a55313440d3529b8d2a4a6a953c25b254b08540028052a5471b248c1419d833a029a950c01505194a7e001804e92db09f44b6529d806611a404d529b845a0c3a94cc49b08914a5e2189252a52b0ad4146529386861ab2948c0c722b94a3e07c928d81a6000c028527f818e49fa87ac19b21e94a2e2408492a4e300ac9384511893a14428d9c0f1095109be13791b2a513130c0c18510a32f054404142c98592465a943c53520194a1626284faa507087400f5281863e068a93fc18324fb130c08a527b8082010c19c506da0da1f5293cc4c10302045293bc015047149d62188464a4e7012419c527188d6061404d526f807e1fca936c03308d2060404d526b8a661372934c02101760242933c2bb004a025a932c2b5012d498e15a8094a4c3031c09e80d2a4bf08242b4523f8d1648fa92ec68b0621496e2358189013d02d60cc80b4a4b300e486b5257898647a292ac55509fd494e2658464a4a3184c23286d3097a138a927c69506294936063813d00fd492e104858aa4930064062823306020352923c43b058216443115245806201e2921c2d10525490626a8375025d48fe1ab86b8a47b006411b523b805601e291cc357062148de26484cb230548d614a8084a46746d4232523189a619d2917c2d1239d48b63e587ab0ae948ae30692298e021bbc913d1b5234e19d28f4c13d23d148961578610a4471bec3065221890e147c252521f826601ea0e5c0a9039602b2850c57d214148763aa870ca4371f343d45219814e010419c52178902129290ac1330105403625f84de8207040c80651f1897e47c2909c53d0d5631b2908c6c922f5483e1fa9182a41b00fc03851d78c82475a905c4312249482606381410229481e3678376a40b0ce4901c0eb01de007a900c53109b947fe3498496a3fb1b543178602a3f71a4c2c651f98b32111a8fbc25b23eb00ac07e804ea3e71a4c2c351f18a62137a8f7c03f003d17fe36a862f0bfd47b612d8052a3d700ac0c4809aa3d3031c08a51e782ae020a8eac20523a947962c8843aa3c71edc3fb51e18b3e15a237cc4d10df1477e2b18586a3bb1c7c3be443d8b2210f28edc15700f547662608119818e04628ebc71f0c3d47562bc85950ad1474e2cc8622a3a300ac028518980560272865c04521ad431e24d8438a1631efc3705045808a02b2803c0331ff3127421c4ff78006026a3f9c59908951fae01984388fd3011405347e1807e10c487546638cc646223ecc481200d1e2e0d6878a80ff01fc85847d58d3a432a3e3c69709291f0e25990448f831a747fb45938d3a164a356c6990d591c6e34d871a8e2f1a6c38b47198d361c621b5c2f506d5046e03f811a823301fc08c411780fe045a08ac07f0229027e03e809e860b0bcc18240a180fa028204dc07d0135021e1ec8ff880f701ec04347b78f821eda3cbc7c10f2d1e3e3f0878e8f0f1f0c3c341ff8faa07fa3e2c7d50f8d1eb63f587e88f571fac3e247998fe61e623c4c7f30f11195e3ec865686371eb418d47a98f560c6a3c7c7a9063507fe3c781fea02711a403e90128d7b1dcc35e43e987d2431a851c6a52145429635290a48f4f12243d3509f86c2427a83cc5c320f141d63529074a12f1d8c84b503f8d4640fa825c6a1209541063509040a0ab1a8482a50478d42411a226c4310899111e21884469ff710c47fd4ff586923fd2246c43309191aee35086ba8d6f1a8435b46b58d421ad2067c2ff019d1ae635086b886230be418845a38d4a168a633c68318cd112621884488ad310d42b44ffd8d4e3ff2251c6a7094512ae35384aa894b1a9c25244a98d4e12a28e7c2af20d5163e2ec858ea39b1aac2df51b5899246d2875c02321d515962b2801ea02f08fc80b51cb854e02128e4c6c90521471e03e80510136471607b817f03e500ee01d91c4810701ec04151bf817646fa8e2c03d0671470e07b81f2a02f014c028834b202d470626285490a5141b68368264a37f05b48dec021012146ee0b1871280f303f4028407780ee002c03c51b98aa211ea8dbc6db09c108f61398338846b08f4007823485a7010c16980a88e231a3438851b5898e19d28acd1a722b140268049148a36709dc19c51b18606035a3d7c31b0f821eba5dfcab503c62efa8d7c4711169467e268819b233d46b68d68e151c0604ec72151ada35a04dc0a88eeea35b3cd40a28ec8a357088c13e51a988161b544d551a7886611928d2c03122c5)) (q (ReplayFast.packedGroup 6 0xa441479343001e0bf4101820704120b041678a2304f606a43208337061a46d437b86af0c2643640eb8221128224940688978844308841238bab083b0aa41538f5a848f091c7cc82a31ec9091e14e82991ee1088699b8bab1c9203be14b8e2e81d7287426284cb049a42fc07580ef15661bdc5b78503083a2d8434b8689079e43643c090e705261904885824681df1314265824d143a03ac85f800f04422ad414981a905960cac19b827b04f249a403081fb08420afc37d8b610aee2dbc8da40eba17e118c90383f7074e0a2415581a903f60ccc07780eb04f2018400f4a1d849a132c2628463143e28745d683f70512480c0d44bad943a287c1268ab30dee2eb42814ab3899613142318ab303520cdc07780eb22660a1400f4bad849a287c50e84ed083a1a24372441d8996131423181d70842107404881a9066e03bc075801f04060a1415f913316de2d8250eca1f049a132c2628a23240e0a4414782fd04120b3c0d48337236a1bdc2818689143a4362511c4cb098a118c21086ff07aa0f4428182f90d2e0fdc0d4833701de03ac8a791b4943f1314265824d217e003c55a81a9143e0a4490384210dfe0f542818697062608c45d64a1f943e093426284cb001e2ad40d490bf1446108437f8503175b0cdc19593150c8a1e04344932924be46d25b6ce2d0ae63992511cbad143e2db412684c50996003c55a81a901e20cdc19592070c8a0a4c911861d057e3fec92f8023236a1bdc28186890bce115c5274a1f849a1314265800f156a06a419b832b217e08bc5b791b50ac6287c32085770c460a1c51182bf175b022c88c4a2388421bfc18983ce943f131412684cb001e2ad40d4833706562dbc8da856301e2288c14a8a1f175a188c160932d056a4cfa5d6c22f0c7a043a5b7c6f70d26140a5b6c24d098a132c0078ab5035203c419b832b143e1914312861f05822db427686f7236a165414a8b6f011602147054b6f83f61dac5314b6d8c3e131426590bf0a061ddc344932523692ad61fd83f70525293e5278ab514a212b452b4ab5896212bc6224a4f9876293c2598c3e943f1314265824d08c6169450f85030df61bfc37b9207156606a4195833701de03ac8da91330412007c148932d24be187430c85a5217e1aec50e877e95670cc498e4a1f943e4ce2558c03308d20282511c59f1ff5287e276824d0d121b9450ec1d722311b963228780849b1914126436b81a227f2175ca93151e12cc4f1424d98d2140c99d869316c21a240fa84cb0992108496781f30eee093430e80bf21cd09360f980bf0c460b04634850326761a4c5b086970d1219640fa84cb09921084967841d0846100c262824d04060a4414a86e506d60bac04282ef0c5a382a175c29505d50dae37281f50996132421092cf08461074634933b0cb2140c34986890d2e2d84126820305220a5431182c108060dac175c5e704ae0baa1b5c6e503ea132c2648421259e108c20e8c692676196428186930d121a5c5b0824d0c460b2c16081f3098a13645b79315143a0a041b582631bba37246bf93271b252876011806b22a91b960fa84cb099210849678423083a31a499d86590a061a4c344869716c209341018291052a188c16084c52669093631182cb058207d426584c9259e131c26284d9057e0a4400a824d0946112c22882bf04f2113c50e8a1f14462dbc372836a94472eac5598ab10be62ad250fd331010638ec2b68afb16da2a8250ec2bf143e28741b586e51dd204f471e46e584c609746d9436b8dca0daa50eca1d14462eae150829b053e3892511d089055204fc7004a1f857e2dbc50e908d05360a947cb4a1d943a03445d98bb70be62ed250eca23143e17cc50e4b6fa63e3c425b0c63d0c192c6633e9292953f1f7c3e849e5953e12cc4f24aff8b622bfa1b5cbab16322a945b08b6f0d821a041c6811306d52db62dc85af162f2c045f98a7781a229da372cb6d162e1b9455185ad154d1b960899349175a2d8c3608681071a0dae372836b26971ec43f353498b5a2e64508c4b314212c5e58d85ad162d2db65b885ad16d931562dc85af18a94cde70093371bd94cfe042933f20263942705ce0b1bee496c72f53478d4a1a8c30f5345806600ac6dc5343812e4d060078290a67f02146fb533d808e112a99dcc690a064ce62638494a66b4ccc99a8085266f496c71c5335810a3802999c0851bd94cc67748fb124b63a8a997c4630656012c86d51b1827e46c2996c22f021d4cae3b087730c3d4ca62e586baa64f062409f9322a64b165435d5323952a2a1c1c38a88a63f3fb492d8ec0a2670a4c89982fd236931a60fa84ed0dee1dac3ad876f0c3e4c7c531ca630f86319663484af18d91f0e3e184b118c94c862e29074849b118c00c8015001e03d41264c4f8b2a46d25bfcb7f189e31342db8c58989f16d42dc8c4e96ff2e0c5c285b316fd4c7e35284c7098a129419591b50b3e128a98ec32707f644cc8da531b8992132c1689319240e439c149800f21e14c660fa92cf22894c5e0609118a62b191423a531382ae3dfa988c19b22a14c3e0bf8528a61b055c716530ba3ce3dfa984c6db09c94c1e0a684dea60b43447165303829a4a1a980c03f08914bfe260813b22dd4bf6716808505423d8a97dc03308754be60598090a5ef049414952f5801a0242979c4d1032614a206bd1d901ae) (ReplayFast.packedGroup 6 0x1a2c86253578e1e26d29aac45126a700fc225535185160064097534f81ee14bc0fc534d8042024a9a4c16723794cfe0c081c2831f03240c7812aa6770d4c186533782d6023a99ac2ab20d54cc602287f2a65b0ae486c532b8b0615ec33a532785ea0f8c3d7532586aa042a98fc3c10e1d4c762349132a637113c23a851923f14c663248478a5730abc8bd5293a3361192939c57f0576409a923c033248e0272907c2bd012946de260813b022946660a98535097e46da8c1c02122ab0ac4049514f829e01ea899c0330fd6026c24d930ea1d700ac81b50d984060dbc14850cf806210ea864c54508ed42fe09d845922dd4236240908981e21292834c0bf222140ee22880bd08ed4026038844901d2433a7fdc15109c13dc607f8a4c9c4b03342464e0b8a96192c23a4dff8a5e1372673c1990fd11c5e35f871698d3011c9394c5582ce4ae25f5c06721912f8e0cd8130978f1aac61b4bbf9e7643447244bbd80d2041a5dcc4c50a4d00be0178784976b455415f4a49959a29240688bea93cf03e418189e6976704dc0414bb1808a11225d7c0e9094d2e16197831f02191eae3d587dc9703002c93b4b65a4ee01ba5b0c0fb125d2d6e23487ea96a304fc5b24aaf82aa020a556c49d185d2aae0b68094943f13cc34787088dcb1b9474b856d1d311b962b885731d811a660b880968737112c25343898d320d3c06e878e851312945314255872a0e6c1c48be2840f081c1178aab06f62aba117c20706fe0e145d8422198aa2e142d68b80840f2ab45d783911771072e1818d1a8203091c71e40eb8396040437b828901d619048ea8bbe81d70a2410181010dfe1bdc12a86fb0396088407584c709961314231864522324c5c9a380b903d246d43bf91a3040e0a44160861d052a497c1179335178e033c00f8029010a2ed47248bb3027e38321ead1a30c490a2608086fb04aa1bdc37f84c909960afc14482090c8a4d1a144cbbd051909568df81010dfe03ac26484cb04aa460c197919884ab0404278910b0df608840758b5b26850406075822116a213bc080910b09961324372894104aa287c9a182b516b509562108c6882031b945a881cb044203ac5b084210f021dec86c863d0c821a8c390861719ce04048da820924be0a34155810e820313bc26384cb08c61a5c1ea82ab051237fc08081030076033c12a8063003d37fe0138bc70215339e27783cf0d2e081a5b0c0eb0442132c2648a1f16c207a488c46e5844203ac1ad86e498d30ac41ea4c099816303c2568c0896a3140c0b68b50978f118c073c0e701c6007a5dfd34723692ef616782bf23060a425ddd20f05212d465a8822101d613242658503143e077c5b0c78121b218f487341cb8cc20bec10382d105fa0a443388329044203ac0e5824d0c824c5488c9317089e07a49978781045e1bec2c64a1d82aa01ea0e5c66105f60bf4148831d06560be417f80eb0d62042c26381cb237e287415f4b5b8c8a44640f480bf0f021bfc15f4b59863a0cac08542cb85960b3c19c4b5182de1bfc2814ab384ba2e7a126c585055e162a110c221098e093450ec16f0dfe1254281424d844203ac1b186bb0d42082426484cb08c609340b691bf021641a4195832f01ca039c8da9183003e16549a1932b011607da126c3630d761a8412685d7262909361888209049a46d417f82fb06560a4408581cb057e1ac637d8b60849b165492f422181d61bdc344850303ba44620e5cc6900b62872075c4c909961314075813309de05bc278816d039609343229119262e078c3c0877d0d5e1ac4345868723462d8487382c105960a041108b5b052a2d440428ab296a32d640428e0b0c5a15b4638422196b2088415f8bb317762f1c1748b510be62d4a5ddcbbf177617cc5de4cd5854201ea634c46321d52ede7008b65818e01fa5adc20320d608ec11a82cb00460a025acc083266d287e8d192cf0ef525e631e8612849b132c26480eb02de05b40e584ef049a081c5db8209143e0a44157897896af0c0c12e821692f313c45b084ef02de05b44bc82c102664c5488c931703c643642eb827d0106132c26293371c162d5c5ac8b5b09961314715925b1bfd2d6e12e830316b52d6626584c51c8a496c7014b579bde37ac181825d16b22d941c08b56987715dc8da4bb78d4e1a845314a1f81d605bc278824d040e0b0423184cb099205b40e58133098e13141048291052a0afc50f822f262a446498b81e321b2175c99a86bb0646033c00f802917662ed60428e0b0c5a021481d845b05da02741318d549767020c5594bad805600cc6b04ab39bf2398492d8e0c944703b400f4a1f849a081c075816d02de0824148829509e2132c26481cb143e497c30e86190efa078c88c4a1f858205b409984cb098a46d403d8cd519ce496c667420985fa08248da4a1d8406008c11c4979a10e0c441ab90d8840f081c899424d89961324075816f09e2468c8c192cf0efa1dec18f86410d75072e16881cb00160054022803900860a3414982fb2346460c8048627063e18f43209075057e168c14082390cba0c42075c4c9099603ac1688207049a4c6c98c86fb16c2481c5b79132849b03ac21080b903f508962cf844c840f1a94351862681d7132c262824d217e28740758207240e108437f83d51446140c11289418d2e0c4a103c0eb143a1314265824d217e))) (q (q (ReplayFast.packedGroup 6 0x507e138826b067150760028ff8a837039419c5419855643e22dec25d0b79505e16a9044a82b1c7c8a4519d833646740985413898204ec26f41c3881614ec0e1423d84da08f2a08c14b038d4d0e158836f02ca4d0a3f0c7a70fc1503e1f88424a81b00e40228456a81704f40a481571d994a0e1189282a47b003491e419d80820672a04c4c1028a13828b9c19b22e602b2a03c6a50d4e0114226540582ae055479a540382ae3d22a00c2ff05f604ba9ffcf1d028a3b129fec1630322467438953fb84062eea9f7c693092948c626a9230a7d70a749f3c15b00f54f3635584baa78f004400e8232a433196c334858aa19b433490c53c18d4e03c419c53af8dfa4afa9d1c2912572492a997c68d0b154ca622a9318a56b03940845279827649e23dfc2e9256909563a287be845f095411747d98d4e1f620d2c3430349440e05c9102a5f719fc9e352d98e824f02803c469200d1076150841c8f8703dc3e1455586524cba075c55501d54b561b092d885ef0fec96a41ff85ee07fa3cdc2af0f35392e1598e4aa5cf169c9e6511f8162447a964c3df275d4b0e23492faa5230f949d150d9855643628c1c0bd230548463449328a4130ec496446f983261be28ecc14123b11f562d587d4a10f0eec843494186aa25028abc6912585452e07490a68f4f1a9c3d3509f8d0e427a84cc63b0c25405e18882349fab113c98c4fd388a211e27e7c7070c293cf60608f3c9f9309d403b4fc186de3e6e97381289ee7426430f4f3d88a244ea77bc03100a13abe0c984d102c204aa725c36d051d372e15e809283f3062c79e81f927dd34fe05b92588fd7151423d418b83f2392c0c58dcb01821fac757803922a24ab4974817f1f9e495c77b47eb8316372c06087eb08a244ec7e481f923ce392a3f5cf9b1f8207e4725903d1ee607e401984692026026c3f59007058205fc24d8fcf239e1534294904327ce439a3cdc02304ea080c2bf8236858f0d8c35c41f98316372c89381330f363bdc948818b1b961e6c77b80c7224e04cc9ed8d3f00423cf41638fc90922130497780d309be05fc07b84b30a5e07e482a89c09a7f062c05e8dca8f3734fc0b38fc9202e3f540af8f3d02661e6c757818b1b964d349ed82951fa640247e084690a7e03ec2b692fb0976137c2d6845f0bf9402605e8021007e114480450178316372c6a0c2b5269934fe0c591271b951e6e0c5914b1b95062e0c58e4b0f363cf405f8d3f0aa6124403c80fd125e00ac0f081d522063aba69fc18b1c961e6c79e80bf08ee48ec7578079005200c495680a71f823f3c0bf8191089e3bdc7e984c324123f248ab82c704be4faa0c5c79b1e7a34fc2a9854d1f923f3c04181451dee062c75780b903221fa40538fc100523fe269fd21127f63abc9fe8d3f1a8211d47cd93ff1fa647dc2278fc108d2405c04253ffa4224fec89c8eaea7fb18fc90853fb8f363cf49fcc0b927ef18fc23d52118f363cf48f38fc90aa6020c8f38fc91faa472c7b98133027a3bdc26584fd09fe1a3c042870b052a48429fac4e908c94fce25f84e08f371e6c9f7d0d11c9544a621991288f374fbc07c81ab009a041c3cd892ea7df4fbc77b93f1826a4a429f7c49125f2459475752f982ce132c97c93ed802211929f5c0251ee549fe09a927ea51b03e40a6928c858f3cf4878816d058e3aba9f4c6890d694f9e26891a2a7cb12fc2338460a19f164486753e380623fe29f0c0fd2519481e05f8aaa8f371e6c05f8f3c8f3745940598eae824b049490342c79e7a48ec9348dca831711ac015809d0136062c1f38d3f1a82014c028834b047e1e3c3cd91e71c9608fc16091231ee6096c16353df88d6026a9eec48109452eee5dd828ca7b702f49ecc45520514eee1f286c306ce478c38c41a5a776069458c5103a2064daa7fcc4671ff14f5e2ab80bf08f54f560748108a7a73b240c48f36a7a31b0437053cf8cfe1b042f986dea35b04f40a08e5aa31f463c8d650c58d2e43129e6c2450f814f2e33d85b727930d3435653c7873a084c18253c58f6241ba95ac3450b7219f43a792b4a7871a2496d53c18cf216e435653bf847e09923dfc3490cf20e0436084110f7e1b7a9dec5df20a14eee33e8304a7731a4418753b78ed60d7481053b58d5639929d9c6850d694ec636090b6a75f1ccc38dc6bf0e354eb68268a1ea75742cc38c533f82764cfa9d4c5cb0c3d4e9e3d687dca74b0ff495f53a38d861c6a9d0c3530d2a089c189539f889e1fca9cec68b06ae1aea9cdc3570d160c3a923c469248d421e34b9086a7331bf430953978aa613f29cac7070c2542a60b790a8a72710c42198baea723204400f538f8eaa40829c6c35d0ec2414a9c5c14900f54d3605e934ca713150c40853878d1210ba9c2c49113754e0e4d99381a096414403b537f849609ea9bed04f209601ba9bdc3bf0855144625f8510a2970b448a5430780460c1c1388232a66f008405d9336a6f305c49b25377852a43e29bac7050ce943a6265816921d14dce05c913a85930ce4164836d051500be12d829905e100b6016802e84e70c1c1398232a6e302e423b51eb88d647aa9b7c0bf26db0ac404a5365804a4d929b5c0bf01214da60599110a6cf009415b8092a6cb0adc04b536386be09e29b0c33304f14d7e2a6847683330664882535d86aa0c320e0c0fb03814d6e2e9810ea6b3) (ReplayFast.packedGroup 6 0x3ddc2338f85033a4c1485f81bf134249646d849a18c8a3e3479085411f161b5426c8f63081618a402691171c5a4c3423680ff1342294498fc35b02154c364d289cf08564c7c1e18094a60b3ddc23391071f0942fe7bb84671f0a42fc79080b921eb153423d50bf9eee4c347bf93051c5a02cc23c845708ce3e1487a90bf1db54c16982930d88ce3e140df8f8b0fd602cc97e41bfa61a3c840df8f7708ce546c7c28e2d29aa02dc8d28db0a9ab18fc3f59304837f4c3479081bf1f0a49d493f8edb09964c0c7bf5305a32e3dfa0dfd30d1e424c14022930d037e3c82a1ac51f28694c3605c951d1eee011467387e92a2249d431f9119233611ec7c681cf03b65354968930d1efd54762338f850a9a4fda986d30d016253f476d81471edd06fe0df80b329523b6aa8dc4671f0a06fc31f80b31db611e498884d12981498e3f786dea41f1514262915909fd06fe9079263037e05c47bf84c122dd06fe059920f1ede0ad4049934d001636c4053817f01f206fc2028f62a4c702cc931520f826604e409b8f6f1c5a02cc907456782ca4d92127c24f0ace168aa8cc5b9163150963a29424aa2f06cc9624ac78ba24102117c4710c25081e103822f158e2aec1be8abc958f0e3c1c18ac6aa2b5454a8b8c190e7a322aa8bc73b0ea630aaa8ac74f0e9a1cd460e4e039c8605047015513a00e3932a52c3330642042a8ddc163291613f4347929d02fe52948dd551181520fec0535403aa22500c70e5511829a052472c5277804649dc03a550f8d860d9aa86c51708c9542e37d8978a8cb1504a3240ed891203b406753df80564f7aa84c6890d7125964b9896905c22592a83c04508950226194831d29fe02242bf828081130bf417c90590576499c044823aaa0b53b491a8cdeaa071c1ca30550184be097465b54ff85fa0be401282bb046553f60b5920e8f9b0c143ea87cd0f45018e0428cf080b7018c02d801ea9f70bec17c94ef157953e614a94eca9ef0acca7654f5880a2022954c0ff1245292e2028878932b0bec8be41b582ca4aa20d6c995036a06b45684995949606c44f5498f85f60be44c78995070e26aaa79c2fb05fa490a88fc2c1223d4bb617e82fb25d9518e17d82ff28c547be01091eea5530c9c19582fb05fe04a49549400a9e30b0414951ef85fa0bfc21891eea33b13448ce54ef95ae0e1c56354ed85fa0bec14854eb822205d2a74c29500f5539e15e8096a4f3031c93c54e5810a337aa71c08d02f948ce2be92328613054c98442358612160411a4c3b8afa30eaa20c35528815386268819b0a51537e15191daa9bb21d41088880a9b703a425454d9874e04ba997c4350c264cbc30854d78ae2085aa5ec13d1ddd52d60a894b4a2b31bbc3809158a137197c84d5375890e1292629c0e503452e0e37f946a8de71bcc9ba414fa97a3a1c0a78ea88443088462c8c530b622e0aa6ac94b12861cf44a854d382aa04f46c454d18d26123c337858aa99f417c3378494a99b4aa409754cb8db231ba9e6c53d279946de355854309753fde0c08ff7236d4d3e97780c728a205fc9a780d2a99300fc2288448819b033409754a5819a12529a8c0fd149943a626590e9294a0dbc9a854c7a3ce375aa62cfe1200e3f5aa61d1c91775530693a8456a8ff1514a3f54bf8d0a1c32a5ec15102b63a0aa5dc6d9223552e66218749181552de1b786130e064e8a8d0c545234152d609b8f06a96711a42358fbca9633d2c0a28ed08ccb199424754af87e618921fbc3f7034d0d8e1b192b4a95b1a9435085eaa9570be417e8232a953066c05354a7a1a23c82a52c17f0582027aa51c45708f1528624e8f52a93f113c23c545d85f25172a4ec13d1d89526e39681a4a93304f473554978ae615b47c654958b3247e499e861f1ee612943358728a92711ac23054918b3e497aa47c5190c3d523600a800f00e133161d88290998733146618338a917154c27f54898dae180aa43c1551f89521617c82fb0799520e36a853d2903055c272547f898a4c72a3ec54d08f951ee22f84dca8f315cc301547783f64edc2815475887e298aa39c19302c20dbc89a54718aae11f2a37c5512629070e09b81830385487e90f84fea8db19348dc4a5194aa24b42398a50a8d7132c0b484fea02300e405b9010a29b15448a652858a8a4a12924c00d249151a68e58da8a8cf468c8a253f38a6a4fca8b9c4d122e5090e25f92f083ff090c0ff54658816071a57dc5b715f5518e26581308fe31fc438c546182de140a7bcd03d1ef13c4609e8f10a8bf0b44950545d86a20ce288fc2fb05fa0a4a808c023202102c6058911ea8b713040a392f0a8b303f40a080d2a8af14cca285455818e04fc08a54538c3618742f340b1801602c497554518982050426f544f8d4e1a8c296544d853e1b6c301544b852a2eeaa24d1a321cd511e15591a2a88b127446d54438d2a0c42a20d0c506221a44281543f849209eaa1ec3ef084d50462029410a54f15cc14d92a6a82303eca08543b8052435a867d0cf0c3d50e624d942ea86f053427254358c3a1132916c55d245a164aa19c6a30d4a451aa18c539093a50be07d84b6a85b01b453448ed82fe4bba418c831122612c4476542b87e20efc21254298cde1612a13c5730ada3c82a12c3930349508e17c82fd04710c3610f8353078a0c32a10c2f905fa198433885850471)) (q (ReplayFast.packedGroup 6 0x45ec7228f95254e44447b647f39de23f0c395896b1a6a3f3438786d50fe534d68bd8e45056a25b60278fcb22f639147ca8ef11f864d3482b80951b8a09f47b6857104b625bc94692191e6e057c85f496b809e3f2c7ca863122f639147788fc312da1b547e690591eda097469a934d04fa25cc236896a9a6b3bc47e1896d0daa3f348bd82b51c8925b60278fcb1f2a18c4395917b1c8a3bc469b90591eda097469a86ab12da18244eb905112e525b69a6849112d934de3958ef10e1e34d6395804f1f961aac4e193e913b9013e321804e8fe714f44e74235817a115423c404fa2f6391402793db1b89013e934804f1eda45ec7228d371a6a113c3f991f9008e16648ea927523a6187c7b9848705961b2c11e82ad046a19d27dec61f1ee6466a027c6431f2a013c814949f08aa3ef48128dc4809f45ec72280bd1b8a3e5412d80b31d5600ac05f8f3701fe013a98fc0bd26514c4e156934ca623155c98a530d881607e2985d31703f14c16337865d092547ae153807aa2f73bc48f38fc29de347ac79b93051b8a46fc722917b25623bc2982d1eb1e6e4c148bd8ef1017e4ac47225305a4aa3aac9828fcb22723e52982d1eb1e6e4bc632192d0a5cb0ad47e65269a48a3ef292ad0d705a2005400b846501560494149520f889e456a8f5d17b27e23bc28bdd17b1e6e47ac75592f9241d47ae8bd8f3723d637148e8920fa1a239128f5d2971f7a00cc8bd91631e6d474605e93488193011c064844901e21c4a8e3c447267a485a0f9c1f3263e07da8bdd17b1b8a46ec91d8eaaa37702e49fe517b9e7a4ba47de8eab0aa6132c8dd51158a36485a878c0c108aa43a6326947083171b5436d818aa10304cc8934f85855645ea7bfc2a9053a3ee27bbc0c1155d3dbe0ab84e09ec7445c7ce4f218542476a76dc3a9052130de248810f022a30ca617cc31185e12b461b4e978d1a42042c6441d801a004c0394247883a091a716c53d178936c614c82a11f01348633984a69a3f15248308c9d8a9232725b6cd1f20c215245b64d1f8e6a1cf43978c28993b1d2464f45498e9e1ce42a44b6d8e6a1cb461245498e8a32720fdc72d0e6e306a0e0c32b0ce612920a1c359287904565b6856d0ae238ba06ac539038101460288f210a9238b40a18f8526063dfc06a8edb02ce449c6d880f9022a474474b41158a924be471640d580a24fc479040518a9238b405f80d51eee045474b8d1f1efe43c48df816d1556154c968800b1b620a5431480a905823d8c018805101ee44540fd4d1f8a9238b40588edb02863e14177c53128a1045606a8f770066152471681431f0a04547bf819d1db63e3403c8db0833b062497741158a9238b406a8f77006602fc0ce91bf02da154c8e38db081ab43a42288db101aa48ec74b40d58a9238b405f92cd21d211446d891eb08f602c476d87e902fe4bbc7bf8aab1ec60a540b680c702863e1426182c1008a18a407e84311a42347c177811b022a0354201837f06ca119418081fb1ede131c1e78ffd044a1bca8f5c5491c5a14bc2a98f7f28a201e476d802b01623a5a874c5491c5a02fc89d8aaf892226ba2a4d30b0a923a5c0ce920f1b62050c7c291eb1db6529c0b18085155e0a548748f6ea41f529c79e8f770a923a5c0a190071f09152604185490106055c7bf80b927fa4b92899c6fb24a93e360af92688487056412141439ec63e347bf84c5241e38b40a1819d0166151474b920b22663dda7c6c143241e38b47c680bf1e413e369078e2d0286067405e80b31b623a5c015809d058203e40a6828328ca3e32907d20f2609490615e8698838f101407d81c6a41f483c7168143017a36c405f8f210166459474b520f810604cc9898d211a3e483a90ac039295147760b8936ca2a705ac9b6414382863d8a2a4c1491e4106fe0cd852a8287050c0df8e2d0a923dfc0ab8ff78922251a0dfc54902863dfc0df8f21033a0244934800b001e00446d892ad1d2e00ac04e82c120560a4c76d8f8b86ca47622a4c549099e13447fb8e2d037e3c840b58f6f097a04cc0a18f7f217e0ad49788f8aa17f024c0078bba9fef050c98545ff8a9e47722a4c1bf1e421194218801708c63ddc9568e970a9a4c720a1c1bf1e4213142329153002243bc7169215002243bc7168433003615242628d211a3e42f427e87fb0de61a3c7b791290286490476d41bf837e3dfc8c58f8d0a8a4e2489241bf837e3a5c8c585ff1db64c449468db08bff3e342a09450837f462c7c6840b0356465c2ff8e2d101206fc21545ff833a3fdc8158eda88bb0af422dc6fd12f106fe9a192ff1db5067622d819d1d2e11ac7c290bf230e3e340df8e2d08ba403c23b8f8b1ec6151415085ff1efd11767b1930d037e067474b846b1f0a42fc2348f77018600fc224845d1f1618fc23a933f8a2a49d222ec1bf08b94c360df8e2d033a3a5c2358f85217e153423a863f1ec64c1688b8f8a837f42fc0ce8e9708d63e140df8f2125fb02fc9af41bf833a3a5c85f8f6308d63e148c38f8d081606fc7bf854108d23ddc218902b267e3b6a8c3c54b262942fe0ce8e9708d23ddc228923b1b6106fe0ce8e9708d23ddc218846b224a3e120cec1bf1f164bf40ce80450166435a4d0c0b919cd06760df8f8b1ec60674059845da22e38b20cecf77260a3c842338f85033a3dfc262918702fe066c22e8eda833b) (q (ReplayFast.packedGroup 6 0x4d5e9fe8197284e013c93484770a9607e436a84d926ad509e28284d9035649a4a04c47708f219142ac53fda4d2403a9e9d303009d4c3e92a9269a61e49a405e8e32a71314f436a9408a2371b5488d530fa70a38cc934d269261d4e166db80bf01663c9c8b28e9a842b15c412f8214a4d349a471980bf017a3c9c9948db6a4d34e146db926901724c2a9c2c0b71d3649f69c2804f24fa401c7c85385898a51fc93a8f90a61f479c7c9409b80fa118404d84bd261d4e0e05c92d0a65343449948e32a6db4be48f24ef188d23bc2994d3f11dbe4be4985d23b1d3543fe05c90fea5d7154c9fb52e9a48a36da972cf73257d4b6615792b90406184430985830af6530c36491290cea4b4e2698464a55f473c0cb527da3ce3e4c79e9269a1a23c9a8eac45123a947969f88edea3ab013c7c8900723aa02dc74d51d5a3aa013a8f0c2ef1dbd47568038e9b28763fe2755c03308d23aaa8dec6b520821a1430640af804202bc04951b3843e1b8a8cac67b0b661ab28a8d1b30f4e128c2438130a22b127429b84b4a20b18fc23a508182824d3a832c7e9232a029a830d4a11e89406e3678bba9e7740447af8f3b1b5940468088fa904b63752808c25d04be36ea7e8c43108ad3f2e337866909ad3f1ea138fb31ea93f0e32d86690b193ee60728f0b8a3a068a647c5af17412e960c281811e152e765ce8c8f173e16a45d24c8f8b6e16c464746378c6e1ab25cec5b90b5a16cc5ce4fb7953e1ab27d9c56d0ae23c8a7d6d3d31d053e962e690a2888b1e9c00f844501e612a27bfc7d30fe93d9e10880509e670cb418f82789dd7189430f82530b453a9605c92ea9b832e146294c55821607d22fec53f14b903560c280d48177151423a400781763704003923b1d4910ee34790648333031c09f80d2800f02ec6e080fd08763ccc0038fad237602e477592611c7e06648828aab1f6605fc2619455222910ee0d58f7f000e3eb497c8fca8177001c7d6843b1f4a02ec7d984c50a8a17f405a91bf018244ec7528e3f08aa00cc2348fb718aa3f1c24d92f31dd611949fb813d018e10d47dc905f255e15b447a45fd800e3eb47998f7f23a23f2a21dc0071f5a3cf48048f7e817702ec0038fad1f4a119c24e900708723a94001915102fe49f477591d123763dfa05dc0071f5a04cc8938e3f1efe04f479e8eeb1f4a46ec7e14007800e40447d940079fa2001c83090810175001e8de8f33029a4d3480482951f4a475422a8fb722ba45bc07d853f000e000c22c845f097610ec2d885a90b5a406c2fe8f6705763ee28ead1bd224e4d349bd80bd1e66053426c8477092214bc07d93f1180e139406c8eeb072605940fc51bd9e664a346e040bb9fa202ec9af80b51d4a3f440108451177e3bac7d280c728a200cc23492aea22b0ac40fc50119fa240448f850619b823f449f0901182820564775934303f12ab62488aac9fa3479c71f4f7f9c7e43447994c5589fa13ec62a92d302c605bc71f81f9143a07e414a82a31efd315627e81331e6631540418e3e98ab31547e5d3f11dd53dfe7bf8f670dde4fea7e3c45116b63e927e1d0071d490b5616a80ac9f830c0ca6b4fbf81f203625e7c61b0a5918de54f8636979b1b0436f8bcba69642da373c5b704225092371c3532771193ea4b8ff28b131b8c32786e6882f1a741a282410b11104e10f939a862f105c18b8412964314cc79a4b1f83de109258ecb1d17962c7c2868bce963b2f3458e850716412f36284850b179915265b690610a92309a5d5c1971756091c7194f998166415a6e3cdc71edb096c79dc26300a1371e6e3825d1b553bd62b9805096db1c545b641fb8e7207ea756c3472a2d07360e6942a98cb0acc7e0425587b209523e1c7c318c9392605f90f4840b15ec1024dc987ca543a2b0c455202107fe2b081fe9b8b0d3496c42f781ca0bda69ec0f1222934eea5c8c46977f057c9b54197832e2efc69e8dc9017a46f409981971e7634ec7e3853f1f3203ec9818dc5009e152ca3281f89a7b34ec7e38197251a3cea69dc1971e7634f469d8dc89a7b02f49a48fc29a77065c79d8d3b1f963ab269dc19722ca3cea0cbc1971d5a34ec91d8dc89a77065c7568d3b08a23efc69e8fc728fe401c0274d3da61614f469e91e71c9134f67c68f6c9a7709bc7e880c11a76155c0fc86ab270534ee060847684df03049ec41979a7a34ec05c91e11dea37248a88455032e06549b8826f03aa01da77ad1d51f8e479472480b11dea48ce0639458a3cb479c7e351e1a3aa3f1c05c8f991fa247846e491e5009e339c8ba8fbea3cb3f1c8f08dc901724f8c7df87e902fe06449778ef4a3c34ba48a888ed1de9475605c93fd1dea47546e491bf22a202d4724817f24ae013a8eac0b9227647542278fbf27c6013c87fc4c521fe4ab28eac04d01722686968913b08ae50343f492cd134245ee0ca8fcd88621864232844d098e12927e5d2f91f874fc477a4f958e3a187a7b6d4511de93cde284804e9de300cc38f8eaba3ca187a722c2d324de43326e2c4d9270934de91a950a9a6b15dc9194205840a47823f9c56b2065013e7ca917b1c8a013c7e587f3016602f475591391b8925b615d861092d70a6c10a47f3a2f639144b692e5009e3f2c2b68f950c5a3bc47e1896d052a45ec722896b1b8a449c09987f30bfa14bc22f84de8fe71fcc86181f892d7) (ReplayFast.packedGroup 6 0x9ac08484190cca040a135c02304d501961aa8065021125160a6908280cb26c410c83bb077a07b44ce8064811f05047004065843226c44a28b4113320ee41dd83a500ca023c71b8f8519cd019610c89b100ca0ee44be408fa682023a4a2c35514be25124dad4b5296126c60f48f92928b49844a2499b854e476a4a2c219077225fc10c83bb077a26744a2495b99ce3d7a4a2c20100ca2d044cc821907760ef44d88945136a256c0e9899b0bf226f24cdcb41133205247a5495b87720eec1d2837912b617e47cd80811a15256e4ea899b12b61d0c33c86c106d24d2c5b34d0ba35a3c1a5c9c9571f4d0806345821906aa342c35c406580ca325c10c83b912fd0196992820124c22e4c64b8b41133208641dc83bb00da01940478fab1c6e0a9c86f8f5e9727325c10c83bb077a2672100c355021608647c9841903a607b46a68c9707720eec1d283bd00da01945c9923d040204a48bc865928b92e4e10c83b91f264cdc0f68c97168226641dd83bd1b612a765c98b8b09b62a726d8c97f133a339e6d88ce69a9b08641aa8d0b88420422673ce5b053638a2638c463003d2fee2f6900b0bc92d069308b4097973ccc2164b4184320eec1de8503128225261d28f8484d709ac1004659a89e1a8435389571a1635344a4865894bf07a408449c99aba38ec12f8e22933b27244a3499984320ef41dc861492c3050409e8e5c929325844cc811312921d0c4a74999933e1d0c4cc496192b21d0c4b04659929a2674089895e8433339c32c8a5f049208649ae4a5fa12a297a588c81710060b7c3ff4a5f86aa497452f436987c60da252fc3550cb20cb421281e9218a270c1aa8659065a10940ef81ed218a140c0f489bb21ba0d5432c832d084e1cac21281d319ce431426d8a5f16822ff41f18113071a1b0485b87b70fde0c4433b8b6694bf437426d83550cb20cb4213872b084a074c0f6833519ce431417c867916222f2c2db85b917f60e3403b825d04c63dac6e1803b00460c4432f869514be31c43b18f9097f743141aa944317f52f2e0f48bcaa55f142c1f5871a97971cac26d867927921f743d6899716cf0e349e84b1196222d9c1f18113071a1b045e593d0a1bb19641aa832d084a07a40ef90c5128d3d6e41d801e95472a8c7ad8afc9547437455085a9154543762d885b715f1172610f85c904f53dfe2f98f7f0c69405e033810c9c67175c9ce4267869a08fc13346599c66431432c842b03d2077c4a3428b8e861cc458542198432087c145465985f2196419890dd1f2538ce1aa90171c6549a60a58f469f2304cca20935d226a3e443d280970436007c231852a9c6704cc32c83f124d2339c7199299825249f600c82929c6704cca20935d22fa1e924e4ce331385271e1c691d492c73c143558f0892af271c4e489630a0e255a4e4c5090a16272232cc3550cb149a61aa83ef0cb31964a2e425187de0944a2e4f9186aa3e42930c355202d2c3639b8b0ca3cb2bcc57a872d15ed47863a18b06a3ab1d0c0fc501783da0422100c201046d196632c83109c071a2c80b939a8f4b1e9470181572979380e3d28e029c8f391c0ab8fc48dbb4e9c36e49c793a2271c2868958a38b1a843518776a2f715fc2f64affa2f62bfc55185ad15492bfe2dc8afea2f72a9c58285af160145e635183f328b9325639b874319293e5e793819e992f01a48004c8f8ad6325c6474f9386aa04223d2c155027e1e927c8c3110cbe033a7adcb010b562a9a793d4cd0251325e2db85b310d9323e43789130b6a24125cecb9d192e324c6478c909d37136c46e4e3389b626ea673c35507da339c2124db7893a203a673c1e903a60fb40f681df223245e25dfc43f094d2bae36d815915d52eae5d5829d05523ec25d5ce39053e39822f8c35f17d6019c9b044618daa51e203bcce71f262eac02784bf00ee36dc8f28f270a62137c09984dd177e3d6c9878e9b00fa11ac2308edf1c6602148c485f105824aba76fc02526d52efe03b8db71756013c6738f9327c63e4425f853109be04cc8f28f2702ae514407e8e331dbe12dc9b580b10936002c74d84490056113c5df8f969f9b3f349c14ce780ee36dc98591e51e4e2eac934938319ce431e02287e922f64b32673d1e51e4e4e0c2a9937100ee190c22b4c5fa18e4bca5d5c07717564ba47c84bbf84be01525d5d26923ca3c9c6738077261636da03bc07723ca3c9c5df8f3d1f2213142a68bab016a3a6c5ad849b25e6149c30d91a322112efe5df8e3300ee4794793854d016a3a6c9348f9318be3b7c979849b16b63e44228935e98bf0444260926123d205ec8e24bab80ee4794793926921e901de03b8e9b0072478203bd27d03f22eac02792690a6e475403b80f7200e3e4401f9299096d2eae8ea8bab04ea49f40fc8f9723ca3c9c93493fd032e44ec7c9870f0daa4e043558c5ea4fb47548f28f2724d21914a3851e1a4d2435a5d5cbbf1c6647548f28f2724d24ff45d591db22763e4a5dfd1e51e4e46fc7c98bbf1d3602d405891e1009d2efe8f28f2700422efc76f80c7237e3e4c893813324d24d3ca2881e72076034c7c884af16b547968f28e9b21a238cc9ab936d1f2547969ab8f93265236dc8f2927d1c6547969ab8f9324d24d248f25329a6ae4ca47c95357a4d24f4c8c59357284e14fc22a8f9703f21aac07d84baa84f4c3c74d91651b6d))))) (q (q (q (ReplayFast.packedGroup 6 0x137a057c0851bfa112c66380af1cd5331e22580851bfa331c6a08d82998f158476791391d8d112e0428dfd0ac23b3c763810f055a4d347cc8d83227239aa024c0490b42112a65dc63f0c4915866638cbb1d8a337c76585610c8639ac80982c10406439414694470c49337e2298cc7998e32ec7628cdf26d239aa66fcd83005601e46c14cc7998e3b4476391171bf9331e66f8cbb24e63b1265dccc71da218ec65d8ecb0862114c2278599293e4cc48fc90150c3e3dcc0618465007a1b2c22e82b5177532ee6638ed10c7632ec11a8cdf810a37f265dccbb1b0502be15a80ae99bb16648e34cc7810a37f466193db1b05330e9538ec6997700c48f68ec6996f039c0844cb3a3ce3b32625c4d917c7502c0414ba3a48e3b2a5cfc6f10ce92e4e03e9492927f24fc4a582e912852dde1f68771075610a25b5c3fd0d8a4afc892870c96bb1d5495f4b4183a64ad2511c349137306bc962499f86ba1ada4cec3f32335265e1fd9204932b0feca0d49938d020e4c182435786ae380a4c7c689058d0f261e4907e92ff0d7c2f8806717d6082c19981a50b4a0a024bbc1e529c525c620187791a3e07e24b3c68b247103ce0798a2292ab0eec9ac494d8f8a1e8a339c3b7254519c622f92008cdb114423a465989e6123a2d5c5ab030a060c67e946319ed16ae6808d470302518c68442ff85f60bfc2688be2817702eca8242fd817211e205dc0bb132a346a100c455018251f205dd5050176082c03186710cc20ca418e91ef25da163411a8d3104f60bf20e5cb6d1a3e30b205dc659039634c42d58d2b0402196465b80630cc20c74339832b08ea02ec2a6848f1a1e04347b845ab996e16ac9f18d2e8b5732dc01894ed052a16aa32cc1cb1a6232dca768295089e34ac0188ff91a5e16ae031808522c6337c7248d0e8397082c33886610b4a162c2b881ca85fb1aec2d18b9c83975404194820b063a09e4031832705f60be45b58b5d039634cca7b860d1a520dec1c28b771542109c3b8842503c64fda0e5c32904160c7413c950100c62e7c0e5862b05f62dac2d2866105fa0a4c9dd8ba30c3a16aa0e5c2f916ba082c0e545ab8d762e72242c0bf29f9018ea7c8062883b16ac7b342ed8172115423b4219894e14b2096c72d118d03b60b5936e80c7018c976894d00c6190c338866106520c7417e82fb01da10746a786451a660a0435b8263025a161c14986190cb211c4625412d85f2443a076c31d06522534321828100c618a43388661064e0bec17c86450d6e0bb40768473016602fc238842d025a265410c85871896185c2b68b7716ba2dac1bd8484825b0c74193842d0cc21adc19482810cda0bf419582fb05f20bfc0038d0f025a0094119808d056e3c9c9c2870b1a0e04e420494fa825b0c7419482810ce219842c38d1b189654042c8905a81db0c7419482810ce21984076812d26ce161c68d95010ade25ba096c0070cda1984193831d05f60be4213870b1a521b5c096898e81db0c7433086b706520a04336832705f225549b384270e1603b4131897512ce25a44bb83930e8a07e24aac6710cc208642c3856d12dd0bb60318645063a0ca44a68643050219c43308d3112aa0bb49b382190b0e01442b9896e85db19b433082ec92ab19143218d511a620c74194894d0502018c19380bf085a345420589950ce2198410c858700a215cc5bb42ed8e160bb2076ccc901da32ea4a6c0630c8619c4330831d129a18fc32280bd1a6634c435b8955000d253633886430652018c8f785a30cc218fc322934d017a161498982b1063a0ca413d86610d6e19b419384270e160bb432c825d12fe03b468e42ed863a0c9c2138d5101da34e2031d4e50c52190c31f806305da25c412b894d222e33b412e8cdc92ff354412e8d2492e30bf417d897092ab1aac2c2856d13a90bb6678911f207a348c4a6825705d92536011942080c7191431f86430c5253940318955129a328c664903d291232cc65d82ab29d925364a682fd05f6098c4b8d4f105d925562b6894da22e33b232cc97512e216a44b7448597422e5c5d187372775107631f8cc684333db41948327063a0cac661825d196508060e091f8825b264c1bd899e81db101c4c7406587ce03743c2403d8a3e466a01dd32524c2019410c83bb074a0ef41aa8f9303d2074c20c842120e64e84118803b01da017401e40ed8a061a5424a8433090a4a0a01dc49105f20d5410c83a507763e4c0e9841900ca41cc10e8231040249840f4842107724cdc07693a1077a196420e8007133a34b471b803b00e604b45738b410ba63ea4355894c825b04f47719135025a466c5c9465985f20d5410c83a507763e4c0e9841900ca41cc10e82310402498407693a1171103b635393930076007c3d3913501d910767c98219077207a44bf821900ca08049308f9303d210841aa9073043a08c49d0841903a60eec1d283bd133a00f44aa8946807b0be4039841d007a00ec09491790cb1255602e8955137e20344e089bb132e044c2e9801f095a258c4dc8489226a3ff24bfc2e512fd36c609e8ee49a9b10cc27f849696832d04584874716092d063a691e094bf1b4489449bd88aa043a4d8c3ef085926661f98728928b0fcc3b0842c8ccb502c4a28e07026a3862135c6cb206101960329324820738fc36a8e3c80cb08641dc806512821a5c5a0835505f2) (ReplayFast.packedGroup 6 0xd6c1ac806f1ade08de181825b042d053e1c58237029e39fc4a48e830d3210941a8830311392526740812d1d16053c73f82370716118c00d829b11020efc1d382b1108604bca4c8de8829f2524155814e9293004400e838b12921a64212494986a20d6411c4699871600748964237825a3a2c1c5801d002215cc73f8699046e08e41dc8351225a109234cc12d1d1615cc73f856d1a523a220a7c38b003a00444a4823a825b04b46f4843519f633e431f86990c22183491582951a0e053a34cc63f086a00742198cfb19f21a64309868d1a1d1a660968d4e829f053c03d4673a46a184a096c2b50022025c09686990ce504b61c58cfb19f204b450e842a825b34bc096438b88623a146a38e7f07163a0469c8de9056a4d348128d6e9b070af4696cd070c250e2e6fe8e8b1a5a351c73f838b086a3a0414d94791c0637a46c189031106163415886951d060e4c4504d839c0637a47458dfd1a8e39fc740829b28f21b4c3218645021e360c0964e039d16351c8e58e7e9bfb351c73f8e8b0c523a043168e89254e35bc11a829b010a37a26c1cd2d1a8e39fc67d8cf91b063a2c14d82b11101360e68382bd0c2934b66a38e7f0ae615c47458e890c92351c73f85731d1615ac1c58cfb19f218346838d2c9a8f351c1568d4fa46a37a26a3cd311bd234e67408d3384da0212698cd31269a35ba698c431248a3a12691c4311d0a10d42c2905f0d2a4f1c12b8d2300d62322339c6731d0d34be67d8cf9143a25e2696ca1d1d063a342038e809a57341c15c86149a5310c4742825704ea348e8118d6e9a3715cc45e84350b1a1a4c45b438b9d0222d41c584711011259e1568e7e87170e2c7458cfb19f22304317862d1d1a3a2422a8d6f12ce39fc68a88bd0be6231468d91290d1e22da68dc4330cb61bac24788b69a2b10d421985810b8a3e5433a49678ae6096c45e85db10c10e2e231801d002233ec67c896710f23a041368de9012e3454741838b052e287473f92d9052218148ac86c9079208ea68ac96710f23a041368de9002210cc67d8cf91a0e490430a91ff116d343e8e4867492cf3a044b38463086633ec67c9159116e3426347848e92cf0acc1c58de912ce40f473f4a1d8dd21bd489449679d062314096863d0c1a08b444a839f01050e2e096838b1cfe0ad47418879052e3a021c5c2bb12f104b67418e8d025a0a5468486d71d160ad450e8de8825b3a0c7468e81080e10ac68486d91d0e21e413683a1073a0e2c6f48839112a22a40b38967234604b44614d099d1a3a0c740842b080e2312339c1650ce602ba683c6f10e0644a2339c01d0ce5341631f86129a07056436d84e308be17ea680c4bf0daa49aa06bc0c70982035a678d2d721ed337e196831f0501331e30986d309c1330e91a93948a4314848444cb387e2069a634c23f05ba09925f1c63f23792e4e25f8b9297470a6c03b4b9fa986184a585c6c106d12b6614a826d1c3e2b640cb82971e462c2c82b80b3004a025c8918643059e45f45cf8f4324ea48dc0918176973f491c7454b0ba69a369482b80b31d1644e47aa4ad984da387c56c8f23052a2c2c7458b9f23ee36925cfc29504da4d3470f4b0ba68602bc0598093012a002c0b880a711da3d2a56cc26d1c3e0a5456c4af7a3b202ba56cd3791e96080c9a180af0ce73e2c148426d854209b414e8197053219cc791437186e23e12339d0d915b10dd6266846484db0a54a76826d053a19cc95c858315b243641ba8d13265644a49694ad9810604f4057467384da0a5414c829d010604cc78c867315b21a3434a83d306de527256cc08327460dbc9ff863f272919ce14a8649272a19ca4e6c6490afa2e7c3094997890e4caa2b0c46d08e22732136c56105320a5414e826d0ce7479c78e45798af22b5456c873715a115e62bc8b0b0e7e2bca2bcc7390ea22bda2b0c29505320a741368561265a2f8a188c691062115868f38f3484db53b430a8fcf0dde1c0478c8d132252080c92994c2815f32cc13680af052a4d32136cec7015e09b4762829b1da20a5c7648d8319863b3c14a8649272a184c76686d3204a3b2c2279275257a12f46ff426d99663b1c057829519863b3c3398ed1053e3b248858025040609cc2b08d051a06448c8be83f5075e08ec87e85d50af21604136823d225219d44cb80e701e63e6406580f51cd631a45d14673a572473c933857f07ea19cc30a4cb399863b3c05782951d8e37f414c82a1053a3b147688ec90afe3f3c6594cc3815e0a547638cc31b06337c76882a1198d337e66f8ec519e248bc7354cf1815e0a5466f8ec519e237f4763829d1d92080c6618d83060e4ae48e783f50582008c6828d0320263b2c21893552992094c079833899e302bc14a8cc3269a360a66fcec71986360c05782950532331e9a68dfc998745847634b4f809a03f40838495149915861b8917c815f02bc76885611cd62d3c6c180851bfa02cc8888cc31d892d3e2b08d3f1cd5158676385611d9e02bc768856d010a37f43168603169e02bc76880bd23063b2436b86db1da63b345a9c64523712d3e89c8d82889754440d140af8ac23b3c76380af055e0acc7628ec904ba3f02057d02f0ac23b3c76380851bfa112c6638e6b01664164762921904ba02bc13e82b5203e025485f885d052204cc0b8846507520edc76684bd169e25e45a98ed30e96)) (q (ReplayFast.packedGroup 6 0x147c2398a4e863711cc2948465086649d425342eb81ba0efc1d3876307e6075c216832305d63e5c659801b0a461192175c61b03ae0fcc3b1842d064609ac06e83c1077e0e9c17587290a461474292917308ca13fc18d883f103e12bc420431b81661992175c61b0d961c8c0d1927d025d09ae0f4901881bb1d8c06e90ad0856075c6a386cb01bf186c88440dd87e61d8c69c9097215a10ac0f481d71a8e07bc9c684030e52186c28291350c2e037452089f10ad6181c84290bd01be2c5c13582eb071a0e1c56142eb83f2065c36a87431dde2d0c0898aee84d72c0c5a58be1180229e206fc7cb16bd03761f987631a72425c856842b03d2075c6a3861b0e52109c19d81ef271a037c06e908508e22fdc5f2826b147a27a43c58a4484d712cc5fa40dd84d603745918a8901a227e206ec2410d3a0bac6018be914862f543ea82f301ba0c6a175c2eb17ce12cc51742eb84821a7417982eb01ba12cc5ff8bd30faa0c6e1f3921a85d7090434e8a3f144a20843ea83e708ca1f3c28f87af01c228ea135ca0916d212cc5b840df87e61d8c69c9097215a10ac0f481d71a8e186c30b87290a0a109c19d81ef271a1a8c031840305d60dac329860701be44a4232925f04d5037e3948d470c36182485e81ab05d644d414986070c12090430b8505003a119415a87a50a3e2a8c06f83670635194e3b190ad0856186c0eb8d470ca51e2e3a1839f03f10c6e18d8a348ca70a4c873800f26d50c6e1f182f50d3a037418d878d031a044c55f84af15810d9e1f182f50d3a1e2c06e87af06361e3c3e7878d0f66164c0c6865302260d9c1c38af5161212b4576478b87c60bd434e878b01c21ebc18d878f0f9e1e343d98593031a194c0898367070e27ca3c5ca670d26296a06fc2410d3a1f543e7932701ba037c0708a310faa1f3c3cb821100f24b7a1b5c2950f1627d44f28629070a0daa3c5ca99140e2d8c3c58b548f97271c3e549f5954e0344509478b848a1e2a4e3c385070e2aa48428aa08f970a54314836b85e201da175c2eb16362c4c25989f485d70bac3e5836b14060344549436b938e0dac54749f7a78a1e724e3c9c71522421454a932323a9271e1c281f90e8612cc4ff908514091f2e5948b25164e2a1c84289c716550bae3ea87cb0f3e0bac4fb8b2909662c92175c68304220c141c282ea93e3185c39491350a0a186c52089f1169228042598b4293e327c45cc8a11174d27c651b89f1192229cc5ef8c0115f127c64f88a77160127c62db8bd113e20e1408986431de52f465e884b315dd2f463c5823f09662f6a51bcbd117e62b0c51b8c01847e1e2a520ca41180a12cc6004d4787f2468c87984d10036119269cc3510772109a698c6a504a60ce2697d0b5281d34a630f82530c49348e12785a3086a007a68ac63b0c3d33ee0a480d4936715b477a4995a68e489a4b1c0b908f51e6e12489948c8f0acc30945618ada180a1b8c37126550bb66418c850e8a305a09ed1330c8e30ec91140b5827a055c1768ee302ae0bb409e8149015e15846c680b50aae15347818f771e1211542288963222a3be205ac0c10f36115422884911df226cc73a80b51a2a3c0a4d9cb5b200e404c88b89bb095a3c0c1608f0705062f8c4e0479b818211f4042829905423b5c783879b0c964e044b189b285db0bb409e856119f6445c6c34cfb829204f405780c127b2052409e80af026633ec26290bd23421a3c8d3849499f7052409e80af01823cf467d8d231a2a496473b4d23a4b239ca68acff90052030498b90d71cf2343c73e4cfb829204f40578f3d05da445c77090071b610bb60a4813d015e0bb467d8f3d1a2a3bfca3f90071e19345606092ea99f7052409e80af0aa6158409994d31b261c1ca459461098e18fc9f7860c85db15840a4813d015e33ec2a98d1527060bb43248d929a2b35b473d84550182192423e4cfb827a052405785610aa633ec79e8d9327f235b267dc13d029202bc2b085531a2a362c7398cfb1dfd34560a4813d015e154c2b08d151b2239e467d8f109a2b04f40a480af0ac2154c68a8d6d1cf603049fb4d15829204f4057856121fe322c6c98f0d262e3c54687c6ab222933ee05b93f6983b0acc9ca4561a476158460e8149027a02bc67d8e6f21fe4f8c6d84cfb9cde02e49c190ff218e3b82645c55327f1158603c8c1d029204f405781550266445c0188c8b0aa600a467d80b927064dc49568d0f1dda3bec77f8efd0e0e192c2818f0127d21aac29b85609a1f02e40538195255a3f340544cfb8062322c07e915f1cf1322e2a99117191639ec7398c8d8c92113c23a4c8b8aa64e0c9b88649089e3bfa60ec149027a02bc0ab80811dc6307488b8d0a983b3b8c60e923b1ce9307605c8c8b0c923f5460e4c8ba2c23c1260ed0f51df24f8c7814aeba7de18524b3cc8b191a1d1460e494986460c7c0d341cf863e0c8c0e7811d03451a6637e82b312f10e2e269932a825b3a040968d331bd104b609682b11a61053e76d8096825b3a0c0a7812d1d160e2c0088cfb19f23a04215829f129237a434c887b0126259c441862d1d1208d42ed8d151ade217412d8e7e92cf053c09685d31a464d6a4a4c12d22e23a2a34cc9671d023a0c0a7812d1d160e2c2318435003a082c2c686930d1a44b42128699011a14045758e868d33053c0968e8b053e15ac1c58011002e) (ReplayFast.packedGroup 6 0x1341af8b8705d216e40e440e795ca021c01f8c6118260d240738c5d0e9e067c61c811f04362fb458c80d10fca296483e81d513722cf210dc1ab0e9e0d2441083c7218a2e1c0fc8a5905d2153c18b87bd0fbe12c48ca8c4118a2485c191929a833f16cc0cf868d18a1047e6098c6118ba1d3c043803f069213cc347811f17da067c58c80d10fc61f9452c879520fa041c4dc804d167a4ad41af8b8705d207263df831904d1067e2d285b90b6616b45c38c5118ae088c30591de823f31746308821078e43145c38a590b7206e479c85ed045a182c7e1819e81cf00fc3b68609187213cc9d64087807e304c630808718c6047c57280e709e630e2073c08718c60dfc5fc828717b20e445f68821170e0b741ed86c906f20d2407381c9033e317462891950d3a1f8c0dc8795046229620e4c76d2121067e3058710823f31846098379007e021c631811d89ee04164bb89b681cf1cac3a7870f0c123172043c37906921d141cc839307022b945f68bf9010e296407387ed170d039e1bc80e718a21a54116831481cf0d249e587db0fca1e6483e80e706460c7c29283db05ba08fc20a81ab03662cf408e819f01320b12073d3cb0fca41f43f187950b6e0de41a4828717b20f6c16e8c69082a082c0d9830f167a196c960408785f223640f0835526ba4a6c3f6820b0456086c6288b8701ce4f2c2db81050fc601343ca92df04ce315c5ec83f51a6100fe6308c130692021c5f6803f0fc61e5408f835503922f0c10e8379253631441188c6307320e045728bf9061a4d745c3820b0b6e31a4292423186aa0de494d8c510692455c41093b915ca2e1c105837f0b6e1a0a10ec1c91786021c5f6811f043a0f1c8628c38843b07245e18c61010e2fb401f87dd0f5a304c624875118c61dec33c81f9075a0f145fc8ae509b64f420e4c11f18c2021c5f6803f0fca41f43ee87ad0fb61ec46098c490ea20d240e4821d18c61dec0fc823115ca0ebc5fc839587b241ba118c1bb09b60c5c2c482e30bf22e1c9d08c50843b07241aa82f922ae2b940dd89b908220c5c59e83db07b20b8c5ec8bf9170e26dc3cd83b103a2344a0e4c397072a318c8ab8ae4831b0f6c1ec8652823f4384624403f98921f546098c490ea230e434b88d906aa25048628379023e2e1c9e589c718a22f0c10e823105c6039c256803f196e31040e881dd090241240c690bd0925047e25686cb1881021e61c8c611892304c3a88087095a31042598a5913ca047c0e48b870d97419c1ebc067136d07266308b190b4a19f4180834906d654642d88c5118ba315c34985630c322f6433d87bd0f420c14105858a823f31846098c49096629643a88087095a31040748b1913ca19f41a481c90f3e1e0c3dd87ef023e06ac0dd853f15ca26dc3c78beb18c61dec5c393d103f20b8c5fc83b3178507262d288d9060a082c12e8b8706be4dfc3ec411f982612cc52c89e50ea20d249628411167a0f6c1ec8bd917f226dc0e886e706be2e1c14382e31785021e6308c13189212cc52c89e50cfa1d441a487dd0fca1e7c83e8305010e2b940dd89b908222cf41ed83d917b22fe44db80e503a22fac5c3820d0d95021e3f2907d18c212cc52c89e50ea20d2408f867b20060c5c207808717b22cf40d583d717f203944f4411f98c20d244f287e520fa12cc52c875111b207240d581b7136e2cf44bf80e5170e0b745ec83fb014a067c08f846483934b142088b3d07ae0f6c1ec81c901ca2f645fc89e9823a067c05289b693cb0e441c98ae518c61e3e61c84ad09f21a3c3c749c7a796267661c8c51045a250201fc4ad02163104039803f22951e5e61c869709ea1e5a02dc35f01ce016c085483f9a7a3102410c3c723651fb610f933a8fab12cc52c47cd88560d743b9842518ba0fbc16f8bd88f97077c88e47a386b2109212ac38107b217bc15e8255179a06aca75479789621e3e249848118811e3620f872b06f21dd43b9876b1892317463186810f2e2f0c2fb878f0f1a2f6457283a917f21b0436f87ed0f424bec1828c510416083496a8b868f2f1a041bc83bf074e2b945fc84db16ce1f9c3d88b0b01a22cf45a08a588f1f1a041bc85f70f1a2b941d48bf907c21b043db92628f1b1a0426d85890fda1e8497d830518a208342c78b868dcf12cc2568a5927aa310233dc3db081d0dae5f6821118c216dc33d834d0f1a1b9c1b5478d98c22fb410885b70cf60d341bc836b860a06943d1874f0f2a31741b58c6918ae18645ec46e78dce318c10885b7069a0e441bd838f15ca2fe45e1828717b231a43cb87e527961cac3a8874f1892317427b90908f172b940f189b68f130d441dc84248d970a1c5e1469d8692105484791948d0731a4329cbf90a4b0a1c5ec441781ca074480b418d8d1e2b94201852f03562cf40fa83dd0a4a310428480e1095a31844c7842f0e560c5c3de87b90f421e240c6811317f20ed41d88bc317da0bcc6338c510b1e170c5c3841718ad14963479049090243ec24943e785ae4efa1b5c34504221a0c3e64367898a13fa06ec3f30ec6037403a899d0a3e07bc13584710c864154527431b8a6602d470742eb816a381a0aec0b502b9037e93d80ac81bb03741d380de80eb037415883f30ec610b41ac82eb04d611c418d899d0c3611948808017002201d4061431b87e61d8c13582eb085a0c8c1ae84710636))) (q (q (ReplayFast.packedGroup 6 0x1c3499584d3045202d418386d309ba0c3a114c68d060e004496b870d0c16181423284bd0a5e020c663830e844306fc0118011001615fc23282bf089a115a0dfc60504520c641aa860b06fe1da411094ed04a504160df814b02090dfe18c82290afe182c30294ed04a646f4110425384a6473a17bcd2920ea187a129c57f04a60bdc83a431986aa0094008857f0da60dfc1c2839519da33bc18c43958a5e52021c2c37f06aa0c1c01180110afe1a346ea83750a9a2d3a1bfc355060e008c012857f0da60dfc1c28d491fc20bdc9f18fd6870b14bc8f38e591cbe12fc26e437f9baa479c6b342f78c0a4d1c17b92750d8e4caa1b5c76b133d0d5630284748697004418cc46525ae13349954317899e4caa183c3070d4a00442bd860b0d1a1194a7691b4860f0c1c302861e862b07e414e8006860f182ca7686c50d4600442bf860b0d1a18149958375060e0fe49d1430f804600942bf8e5d1ac6396471b82c78c620b1a183c6a30dfa4b62182c68d27450c0619685a31ee50bde0058449090e49d2163c60504c608a4305939509222e3a162cd4923ce33b215fc6a70d8e265a13fc4350ac909a6167829304cf0a341b682be84cb0d1485880e684ab1b1434287550e15023e05a808f1c6d094605289490a0a1c5a118c343232908ae1ac90ba843b07a488e421b880618a417489648393080c1558306837f501408281591c31067e50c84b3179106360a68e36827b1a4ca67411f91221d144474105820a05240a68e42820b501470a40e989a206fa071c483091d021e1f883ef015500ee1ae803b010e1ae2032c681041a0c1495d83e68077038c3b5877318c63174074803b178617dc3098196807704145f6803b0ee6038c0748c5d0ed6318c395806506ba06342128b87065a0fbc1f68bf9023e09ec2e68620823f1a041058223060a31443c187ef279d041607180e900ca4e6c08f8bc3043e041208fc0e927361dcc0718c5d0ed6318c03282950bee065c3078227020b06345c3403b81d21dcc62e876b01c600ec52c834106962fb45c3939b044e087c628860f178617d40cb40e98eea31243b98c5d0ed6318c39580e3007629641ae86a1083603a45f683bb07720e945728bc317f2136c2fb85890fce1ec458583e1167a2f6417c84af1872310424080f11a6209441cd40e9807629641a0878c81c70de4032835d276e318c61c842507da2fe40718387210e2fb2071cbf915ca0e341c28c63212a2fb2032c78b0076296403280d117d901961ae80870d721dd4624877318ba1aec2d28421276e318c01d8a590d424e6c4db81d7167a019403b80e317860b942fb8b87032e163c30740e385f2136c0998295045a31442f98197027a499c0428e4280cb082c1c683a117f22f0c116821f18a22e1c2f9867f06960a1c5ec823f05be09943c987910ca21954032403b820a021c08f8c49033e2fb44aa8ae50076039459e81b101d23104284852d01c64edc63184db18723d1c86289410e264de405a8e1a833f041c0cf83d7170d067e1ae8c3902120cbc4c7833f0f1a44720c6c7cd00ed047e3ba82c6823b0c144a68ffe820b07a44db40e78e920ba420740878d1230e201fc03f01ce021c63183cb0239021e082811f17da039c043803f18c2304c369819f17f20ecc0c68970833f1d1458c87db0f620e52082cc61023e2fb40738087007e041460983cb18c60ecc5fc83d913ee0ecc5fc83cb18c6072460987450d820f642d2867d06920c14105825518724c148f9819f18a10416073803f020a072627a8c38833f41bc3d987b70f421fbc182856f0dbd047e01f811f031b11cc4db411f81ce0f14043803f18c2304c4b891570f2e2962073c087007e3184609834915ca039c63186790e8a047c5f6818d18ba25c41d68bf907b2067c35687db0fba1f943d887ad20fa4ec45b3813b0821067e2d285b90b6616b45c38c5118ae0d4c113937e831b1d1433c8ae50692063435681c914b212c461c8c410d2e34f42408b3d14461ee43d88b0b17f20eb40fc819f0646485c2a3848e833f067c94d8c5083930d544ce819fa79616a45c38c57049617220c6c74515ca0d243f2907d13722cf40c68a5903aa03947c9418d8e8a0d243f2907d03720634208411f98c2304c0738c630e8a19e45728087007e0d2446c8301023e31740cf94250d5a082c3ed87e30fca03443e4879520fa296461c89b9167a086c0ea8b87020e4ad41b5804d18a2181c0e485c118ae090413482dd136e2f6417b80a5205642d20e4c6930b0e156c2b18c570482164a0cfcc61007e021c57280e718c6047c62e8c130e8a19e41a481c9167a0874628819f0f3e1eec115821b170d08ae1a485b118ae18645ec82dd0cf5067e182820b033d08761808c61182600fc1b58b87043a2964258883f187108761af8417136d086e0688a5903aa0d7c95a41c98b4a318401f808715ca039c631811f18ba0c0460987450cf20d2451187bd0f420c1410580d114b2067c628836b0b522e1c62b835f26fd067e2d28607021d047e60987450cf20d2408f8b3d07ba288c3df87bd170e1e843ef8305232a2c6410580d118a216942d68a5918ae0d7c365824b0ac6168c980827e823f30e43a283491a7a310408f8dc5232a2c645c38c510b4a16b4258822318ae296412585630b4607549809062823f0d243f1879501a229640ea8107256a) (ReplayFast.packedGroup 6 0x21ba0cec19d045e07e40388163000e10ac91a823704a735ac018807102c6458c710423780e2058c7108405101208dc237806908aa22ec4118e67096618b44618be31cd108de03881631c42101445a419d800e07e40388163085648d40ce8e20845f07e414a807102c610c472a914f1e89067620283b1235e20220a7d1a51ad501c60b18011029e01c40ce842b057a539c1e18d04844f0044049937b012101c60a782b5029e01c40088093044e49041178007086608dc99786110c261a3424b887d05ce0b8c46985db10d908de238864910f609f41718862845f089c0a78071011218fc9a38d82844f004404980070166053c0388163086207e42028f451a32345c6d3812d044e08bc16c9012845f21ec23892d8844f07e40b18f25052e096c181887b10ba21d4371822e833b053c219819d03f2089c32483ad046e0bec1298879204e184c364800721420a5c6934253856a053a11bc14f11520ad40a782270c9223041d6819d03f221e4309837b0dc60ebc0034227833a07e40a78011116a094c0498879046e11c445480070c222304997837b05ca089c4304253829e01c415d800704fa21847b6830d1bc508de17d8071116a053c0088433012621e411784710d92001c30888c1265e4cac1728325066a0a04430419d829e00446e582bd29ce06741db822f116906760a782bd04a5053e0b18071029e0adc0038237033a0f740fc829f055a21e21eec16300e2053c15b819d26f20e0a15bc463003a00442159365056e0eec1d483c3278e08ec1ac842d06620c9c1f98cdf0da21604894414f82c6007400883dd08560ac40a743e186b22f2a1eec071046e06740b184311a363c947bd91a51b6908de11b8f8f00e23794003825b06f908de0388de508623f7c0b1819d000e08dc2158809116a02cc2388ec311820df416f901286fb10c48118fde846f058c15b8f9907b9067611b807106fa07e415b856726f23e640ce83e11b2a376493c8d8087c34a348b28eb8833b058c23184311e8a02bc7a6812d033a51447a9852f26390df6003840502c610c47a28071248a369a11bc07102c6001c1be81f9080a08dc14f8f5886fb001c038816300220ac404980b306fa0f767ac8de522ca3b0a1bec07102c60044218837d1b4e3744158934301263654059926d1b010df6953837c846f001c2028f591b4e3c942b9823686fb01c42188f7b248a36d2186c26304ba36d2038c37d269a449c05e8163000e4deca7a934d00e20aec98f912702c6001c05e84351e4a3d5c181830d0b161a544024071a69a0ab40384383892222da038d12702c64d349bd8007070601c40878f570c9e101445e4071a24e4d34003816326f60f741818379017a004400b8455046a01c4039935d0baa225444e84050ae63d621eed12702c64d349bd8007017a53d4792438382c61694087830d1e4a3e3c20289b311790c3612e857107060c3443443d7920621a42dc890487070c0c2b8889c86fb460c0fc437b86f621e41c1889486f70df41bd8874878b004404983bf01210ec60b181f90856101446043af85ca21821d6c57f12d90e6e404881b072620121cac0b501050e2e81e8f7a86ab0dc46954307a22e3f7a0b1c3070862058c464845706aa0074008837f209e48fc2eb85dd10ca226411c88df08f6238410880bf000e38c4172808486ab0d540b1846f11910d560b1880c86971274465846f101d035e09f80d682c710cc1c5835509220d2c099816302de125432d801d289601ea1c5c011017e43bc248435586960c1c6b581330922058c70780c725550c1e1aa8553092210cc21883550a9a128c183801107164dac72a94451cc50e2e219843106aa153425180c10022005c0f088db00e201bc413904f0962238a1aac355018211dc22a838506ff23741bf88e2870b004400b937c86ff10cc21884b3095a209c5d788da86ab1244060847708aa11ec18391bf06aa4fa431f8e67086a10cc2188e6920be15b447a8905096612b44168baf11d10d567338cf500c6118c21a84fb22b239a42b688df0d1a1612183c30701820c6e248880c860f0c1c099816f062a01ea187c463243d0c1e183834b06350c1e183830f03f2006c05a8eaf069610cc21884a302ae3f94a228fd88697118c2198491092a1a3ca45431b88c64e5a187c155060f03043fd42c7907222a41c688c4858b0c8c85742bfa9de0dec1c98ac884a70074148422982c208a2126c0c11fa508a60c88c648443192c11041bf8af6160c2bf824d0c2500360df86050c1653b400686fd001649d415f8228837f15fc0df802308ad08a622686a525b108862ab8962801b0c1c012857f0da608840068ced1cb233bc73383190696397a006c221060e0094006857f04a60b1404181332806055c6a580b5045204ac0c9817f03223f849ef8eb484a708841838023002215fc30586051baa055c92842218022181430594ed08ca088404180b5268e08a2110c221060e0094008860b29da094c1a58465289e338c268817f25de335a129c68d060e4fb4363870d061e0044305860524a2094c01180250da6056418c8d65009e0b1c71c4319897e49aa129c307004a1b4c1298cf319ea39741a58e63097e138c26e896102b20c6c86c81f884a70c1c012808312c205540fc91e721b20baa114c6c707150886346860b060e53b411086a50a5e004423292d7097a)) (q (ReplayFast.packedGroup 6 0x1a7439788c1033b11b445a40db80e2100c06d87150e661a740ce846d11ad036e038840301b60b6406d80710902100c236816281b7036c03882db060e19ec46b85d701c10b6e06d8071120e0b6c33d891511ae038482785a50b9621c491f890f068a0ba412088a5042241b21b8c4330b910b6e06d82db0bba235a16dc0db123a185c487907711ae413c4528907003a00444388239083908fe2ee93e881b701c41b880db0a12186c33d40db86e2036c11f82db070a11b41edc61b11b10e16038874911c10dc606d823f06e20b6c46480e108da172c311437180e21d2c284867b277a0f6c1c288f5060f0c1c1b843db80e219ec2ee88cc870b15ac433801d002241dc30b82391136107447b42db88661a2416d85d5091d0dc684f85d106e10c1e303864e85b710cc27a8608847f01c43a2840302c61204239881883ab0ffc0ea8fb881c33f44237838481b7036c91f80710e8a0384471811f88661a5c24b40e18266118c219865881b70e6409980710e8a100c2318435086610c436384ff0a0219f40b184931146161c179833d01a2106c8a588ef092a1a7c349861b120a047c1ed823f060e42941af82db048a036c3c287af0f3a1f3c1f385710f81036e06d80e10212075442c423f87b61a7c19e82f3042208fc16e83e70f3a1e7c3c287bb01b60384206885903560ffc78546c780e21d2c3a4849111c2237423688c88d4b226406888268d3b142446388c50e6222ea341c621118e1cec460467d88c610cc2e485008cf719ec48a875311f919ee3a4874b11f1161e231801b025e161c095449389261d1439c891c8cb31f1c28041eb83d6202232ac6a30d8a018c89446538d1e1946219848e8c9f10d434385d10b09188631087530e7a23fa1a5c01d00220d2c11d414f8c9e053c47c464f8ea61d444894621922e1cfc47c4411886610c4208460f8d2a1632304c689091d181621a86870b19175603884630866212c28087451092172634484948b83244c48b872d122916c639b89128b5f118c3448d4c8907007424143bd877a40e22c9c3ef295d163e2f98880841f00441074589909621243a188408b0f14741fc4581920617e448a43d7991e0f5a185c435003a00440878585061608ca2b2c071003a0a3414889b10c360eac1ae85468ab7007415982908a8f151c2ad88ff0e5a23f22adc7370e8624722a3c91912361cc447d4525874a0a42107c09703c6024a106d4dd041a083c44e45098a12247439f88fc8a131d2c39988fe8903120448c875111f913de1e38cc4899f1a3c32c449392361ccc48c448387560f0414844818e8a1d2c47d441b90661d144114417803a44ba208c51909450c3e48685b3120108be117830f1225103e35186c522510f9e19e899287bb16c446a438b8c360a321bec8d511ae1cb446c411f823e2222183c30710e10dc621a801d00224b741aac6870b150d2e84f8232861f16c443642db85b6243a183c8610e8a21ba16dc90d0e8a22fa16cc8b511aa1d1446b416382c6245448987451181094e12988fb11fa1d0447c425384a624543a6891884a71d1c3a18912833b067439e87491239067648b87331229058e0b188c50e82230a0b1c74f0e9224620a7c74f11f504b640c8741103501c60a78307025a058c16d80710c92094c0038071033a18442bf8613207a02146928d271a0e0c52038c07105b2053c7348cf519e6067421984310c7e40bc17b8613265e1b1499542d9825a053c183800705b20c3c31f91751bc90c3e0b1812d060e3d5c8d28de285b3053c0ce8163061e3d5c6a88d531fe634b416c430f825a001c183819d061e184c0429175062a332c6648d06861f04b4003814f1bca098c1be42db9bca46947ac425380e20c1c0968252829f0c1c096807102c60b6c0a78e20860f01c42188e55061e0c1c003430f886201c472a81631e8a35146a1819d0866001c16c903d1a0e3dec1b88614825b01c4218812d1caa001c1c58163086204b47a280711caa0b646a28d4308660c3c1aa8fde861f10c409680711caa0b6e88b800685b30c54003819d02c60b6c0fc412d85b204b216dc42b14950b66003819d02c60c3c405880108da205c17382db05ca202440182d90ffd0c3e0ce816308de11cc43d88d305ce0b6c17288b51116218c16cc359136104b616c819d02c60d2c09683dd07ce21fa096c16306960b64218830f016e04b4a3f906116b50c3e0b1847b08ee11547ab830f07cf09b4003430f8c52058c68b8d1908c60c3c36991590ac23d621eec16306960b640ce801d002210cc7a685311ea60f7423b84551eae0e141bf848f0d2e1a3c349861504763d647928fb3054e22021eec463016e4c7409643b191aa0ebe25688ca875b209425988d48697434416c430d886610c440c84b3095a1fe45d7880e85b301c416c8071069637ec18690071cc61514038834b1bf6401c731846326390d2e05b8071086610c490a8e63094636da186c07102c6388472e853f00e2067400e801108660d2c003848f0d2e1a3c3498615047639a47188573053622020ced23500e2067472e81631c4214fc186834b91ba2324237880c861b067424842b7908220ec23787fa833b01c491a819d056e05a416cce0f02c64fc471042b780e248d40ce8435086633d467986f308c613fc2188545094610c40388e550a8a0d2c7314237a1421832117c5ad0b5e) (q (ReplayFast.packedGroup 6 0xce4187827112250ce619c8341902617cc40b4339886210cc2518fdd1b6e3fb2138c30f121616a4481423b84e20dac23c806d08aa0fb4218843308f6206c01d854b09460d2c12483892372155c00e80170036444419c823b0ef21a8c1fe834105220bec366941f01ea4b0408287fa868300ec12483390416118c00d8287043e088c1a0817d025d0db648588c11226240c1d088a0861f0c3c2d385ad12090d061ee918f02f2207c4228837108e210c15f8849069e0db211dc20b003a00441b4939d208e08ec33b810502fa0a1c40f8845106e211c42182bf06820db62f9811c867310c421984a3003a004415583390ef20da49ce823a86733e141b682fb21b20aac00b801b0d460ce487c81a101e90fb61b5847b103600ec1a5824908f20e243b2861e871310d421883ec870b0e141f286c30fe22c621a5c36b069618921b4c5d906d10d2e40d803b06961d943b083888697206c1b588090832200c40b82e100761cac21a8431103219e41a486230496168c2d285c70d5a2a7c1a5441980ea188a1f6c5cf0b450dae40d803b06d611b42a8849111910e2e191833305010dae01d847706d60fb41c580f087db0e0c9e183d3904e236c25788dc87070e0c1e988e7096623ba1c1c82b106612b441440f188c610cc21884a3094e03c4295436b88ee0e0c1b543e3886610c407884aa87bb1a0433c88a287b7013422b43d3896212bc47d43a18b5250921c5c75d07130074008801700360c321c1c5e110150c36186939086fb241c45e8905284a22721bac0db0e56206c40a8819102620244008679069217e42ae86ad0f5615d206dc0db0076231216cc03b05b224721b5c06d1fa10da621a82530d0e088c309858486ab0d54442858f11050d562c085f70bea241a1a6c55708f50d2e2d2881700761cac40985f30c690cfe2f98812860f16e433c834d00761cac31b42f5886a19dc33f86790b1a2412163c34507b20e04073426b8b4a00ec39585c3119e3dfc38c4253886a0d52096c12d045e16e448542458a5e1a0a120c43306e908ae0bf85aa83a7100c0e9419d8e7a0672113c731255d084e342836a841f121c290403b8da600ea106c2b3296d074e5b68d1e833b18a464e415d8c864c6a089c29716ad01d621a84311f49019640d803b80ea01c401d806504a605740898565085501d60ae8071007601942a382530226118c00d937b00ea10ac2c484ff044e0e9c070c12f0cc90196032846d01c20194038874108de205a096c4350862169411785a31219038601d891300e20194237812c80cb00ec46a807100ca1d04469406580760574089807100ca08ac1be40658076057408980e110c6185c46a88d1069a0f7440580dd217610ac30d887b06a20de44458065112d038601d837d00e100ee0ae811305b20d7401d80e108da42ec46c40e182ba0d7408980e10b2610a2070c03b02ba0d7408982d906f20674070904f0b96175c91f86b90cee25140e941df841a21a442f821310b9074e48b88731222242445385f3067e084408e419d85b223640ae835d022625120b1c33f00c900ee0ae835d2a1201c40e9815d02260b640b186bd0075058e1ae90ba82bb036c0b1815d02c6036c0ef88950d02067446088b501c2413c2eb85a50b96218445e88bf042209042f9922c83d70624057416381b601c44618743117606740b141df81b6103445b415d917601c43a388c1116e08fc45a411382ba036c0898371116d0576089815d03ce0dc40f6923f0d4a20f20aec11305b2118c219843102ba0cbc19383f307e20fb420d841911fe22cc42d852b0d1612ac45388f3070e3cda0aec11306ba109c0ae81df02260e9c16c801d05261af41ed41df8226083c183861505b2118c00e829103be0ea41c5834b09fe213447f8887114e242426d821312b50576089835d084e118c00e81eb05220ea427f801d0a4a184c107807105b20574089801b07a60d2c1fc86050b5e3abc46e87471106211c4818e9b0bf2342a0f5c11306ba109c1df85af00e2074e46e874711c1057648b874711fd044e03881d30e860b6406d8245118e22ec08983f90a3222e425881eb1045044e03881d30e86036c12288bb02260764404411381b6091403881d30e8622ec0d5811303ca2022089c01b08c604c406d885111521b0441c82c706d2044c3da878702ba13641c1424580e2074c3a182d908c6007400880170036120409984930a8e094c9c883f301ba075c135887f10aa04ac41583a1083a22bc17a83e316161ecc1c486170c3623dc122888c892701c43a1848102661d04231801b03b607bc0f6812b102e1ff440e87f909261074403449380e21d0440b82f50d820e341f183690f660e2430b861b102a091440144818902079c0f787fa890300740088017003621040f19390883b0e2c8d141df87da0d4420e41d385b2036c00e88c312360fcc0e983511a72149421341d381b6230c451848103a620cc068884903c620620e9c07104a623ec06d88c305b2246c1f984630022006c1ad81e903a6077c21388590256212427f809109b60e2c458811305d50e2e00e83a7071512060f78818883b0e94213441b88c60cc41f68a5e881b10cc3e342d985b201c438a83850b82151c236837c87cf07bc21643858e6a1cbc48c42d980e20b641b888e50e5e238216cc2d905b71af41b888c885b31c5406d8071118a) (ReplayFast.packedGroup 6 0x236435f83df0d5e099444b82e906f20e5c9cd887b045a09ac2f4426580761cac21986810726099426c848f119109460e688d5034e234c032801d0ed201c418388d90e7a22d40f7835d13622ddc14941cd90c6069c4698065003a004435485b9039a17b4467825111ae0c34038874f0e6a22d446c81ef07e60ef444b82391ecd0c363ac82f484a3233c0d388d30b7200ec3a08dc50be61f8c3e982f50eca22d41748634839b218c0d388d304a20c340e688b50fa21dc43ef8dc511ad09460d388d300ca01c401d874f0e6a235c45a88d90d1a07bc1f9840f063a10b20e6c1a711a6218c2dc806508c610cc00d84310e560c3445a81ef0ee21d9446b88d91b8a1f6c85983e911160fbc2a584a311960c3c43d831110a6029412881a1163e0734a6c431187d6143438d430f8bee0b9431c430d90c6069c18688d7023b0474464430d88061aa4469843508661b4c6e287790fca41f416388ab20e21a4c46441a788e6019640681a700c90c1e3428211881e01ce18e938e80df0be4348867480cb01bc404831b00ca01cc27c880c80e70c6c03284630ff613f4347821100e21bfc3758307100a0e44039806308f50c2e1c78876860f019418d86eb0dee1bfc21a843305f219d41928310848f1b14342921c848b03c432983d284774eac3dc414f829e22ec461874d1181084610888108463091431088ba845f0a7c56c421f8d1e1a141bf421180de202403287530e7e205c32a881c80e7007400d8011002e4e440328463086a10cc2078675103a43b4039804e83db1e9441e406f83da0194406868f0022007400b801b0ca213cc9c8806f04220c7c20b406f803a006c008801700de0192108c1ed00ca20343478071084e0c741ae840f10321cdc40e41ed890601920eac1d50e761cd447d41d58b6223e20e7c685081d069e032811d8866133a077c76f08550396347840e81231cd43a688fe80e70244187406f8ee21dac1864065823a004400b80e500de01cc03280ef0bba4e1c40640ef903203bc08e80e5003a006c0088017272201bc9c984ad101d03be08e8011002e0394039846d00c90396032881b007619347e8880a8123141428383e3101d019604880e500ca17bc077833a825b23942f988e081df08b40e74065812203bc03280db08f6152c2188433094604b434a86970c1a3e8ca228fb0825b019406d84332372123c40640e580ca036c8dc847b0a960d3423c821f01de024417c811d08c610d400884330126184c07287790d1638cc33a835706aa1b441b9812c81cb019406d847b01de04743af80e4825b3cc471e8fb11f5626d49434065812204b41dc8613074a006c23183bb025e0f140778065103608c43fd8f311c7a04dc774406588420192096c09106a204b41a6905305b104b604883510b261092077c11d0ffe206c048811d04760d4440b8b1105ca20041dc929b0c1a0d041438197100e0e343fd90871019024608e87ff01de2064096881b100a02442d2803b102e0b944008b1104760a1c4038385103a1d9423d413183da4062096c0ef023a03963ff881b102e0c1c40c409181de047404883d7003a004411c821100a1024640d803b023a024411d843108f61d9417b409181de0474008833906160a540728091010a38ec40b8819023a16e43ff40e5823a0ce418580bb01de10d42188133077e036c10f87790f0203946c1824703c253a47098e3b045e168c390833305a61c7c0d38ded1c72061442788570b722162072c0ef0672047418583bf01b61e043bc83b302660a5423180170036043c9b3824703c20754098851d01ca0ffc0d380a905a61874096807b1c75075607780db048e1e043bc801703aa029c38f807b1c722edc6f6430b8c260c2a19cc077048e0ce440d8805073e1fea117c22f10d6242c2dc890c867301dc1cd85930f95091e08e8011002e01bc7e88478825b04b4117886a81df047407782470d0e004400b807300de175c217424781de11e42eb8fd081df03bc08e801d002208e4306821106763d92108c11d042103be08e801d002208e4306824706f208ec1ae938d05b21dd40778bb50122073419c82118ffe201410888128673183419c833b8682206a19cc4630a56005c00e801100363e1c40e9391061f142c3fe40ef823a007400882390c1a024c1aa80ee848f206c23d86a1023a10d4219803b0ebe1dd411d80bb00ee091c33a86af05eb004400b801b086234a4691861e848f118c871423b8ffe205c17488088463205c2fb8800839f10d430741018a3a073a077c801032e091c0778100843f1a843518778823b206c01d836b08f6155c11d810706d6205c1b5881b0696092423c838907da10c411d84570b4a176c2f182f5061e082c1ba821f06fa19fc01d872b023a22fc46188951ffe1eac118411d8cfe3fd419c890d11460e4c08e43398cfe00ec39586ad284a1f8c44f87c51ffd0c3e1058355043e0db42f9837c85eb0dac40b836b08f210c411d84570bc620641a58249047609e419d881b06d611e401d843108ae178c2ed860d05ea169439586ad0fc61f4c19f863284e34c0c6ee423b886210cc1b5847b103600ec2a584a30696092423c83890e561154036823b04f60cec1b0835307ba09c44de85ef106220641878fb70c650c3e2d688eb096220ba138c34b04920dac23c8455047609ec1b0838908f6206c01d854b0c1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19201dc03b01ca174c00b40e58076094403a409191c20ba445b407580de006c06d80650122005a01dc06f0036036c032803b04a6005c03a809188de1e0203ac03b021e01bc00d864b01b500ee00b806f0036036c032846f08e21e0434381bf060d006e032807300de047400d8463007613fc248403b80de006c08086930c1a047403a8091007603943bb83f3003a047c03281e31db60194218821d00e2429c1c1411f80ca078c00883bf011a1e8c5da4101803603c6219849481cb0dc400d4091803601bc048891906ba0b6c00b950924221d8430f409180de047447e8433086203944788baf0121039608e806f095a23f2048c4b3106901d6231908709fe047a00dc06f00360fcc03a80910eca04c4208803b11e22464258883481230dfc03ac01b00de1d8401d88e480370194072801b002d01c61919166803701bc23184fb003601c407883d280e32ef4032401b85b20194231801b017e10840f181d7025607b2037c06500de005c23781cf00ca01bc00b846f08e210cc218807100ea103c19584a7012211545ac8382812310cc218832b094e0194231810080e301c4032806f002e11bc231875b01e20244080d4c100d20e0a048c06f002e1154048806508de01c43ad80f10706325c5c2810122390246032806f002e11bc038875b01e207a41c1407180ca01bc00b846f08e2118c219843100e2053c04886c513320734207832b01ce129c0eb8528839b01bc00b806508de073a037d3b70d0a0844032806f00e711c400b406f80de01c403280e5046101be03786850d4210d421987690ece1bb423a831d27521aea037c23b0ed21d9c039825500de1a1423a8245275210ba037c68500e608ec3b4876708ea0c1c13586a100221bac116806f063a1aec2f19423039a07540ef821f1a390736342823b0ed2118c21981cc84a3175c00b423b80e609540388265023b0394032407380ca01cc072c46f002d01ce08e86c501ca01cc11640e5847601c408e86a300ca118c21a801b002e11c40a783f304a203949148d07085602fc0f181d7025623843d282b70e9a2122128c2fb063a156c213423b8df604743aa865306fd047618586e90dea0474116831d0d760c2c08e864b275211d208ec30b0c9611d437e811d0df60194231843300ea0bd422a80f10ca6149c11d8a1d066e4004144423b8ca6019412880bf03c608ec0f642f58616192c17a430b80ca01c4185801708e20242185c07104cb005c032847104c90c1e21a85d70b0909ae17d86c9045909969db823084a30c74212423b80ca118c00d9401025e04ac36481d700ea08b635086852251089e1e0842a843f0dec454830b112507560328011079602345da41cf8d1e0dfa0e6c49509f9069e0b294e6823b0cc41938a1c820310d4219832b066e1bb2073c31d064e10b2048c1d51236024448b4075829e1dfc038406f886a10cc037406380ce4d8a00bc017119a01d407381cd043e22d403188d90e7e0f7c0d3807106f21d9c46b811d072e0e4c3fb887b112e41f4209810110c60d1420a406380c6073a0e6c0e700c601d400b81cd044e073e3ae81cf01b5089e00b821f1199073645a88cd11b2073410fc8d5075a233421888c922960eba0e6c73f00e21d9c46b81a706f20e5c1c9838110f6225c455841310c60b74143888a834f1cfc038876711ae04743fb907d1192069c96381ab036e06f442983631049069e1a2834710c620942ef9386823b4b2411385050a0e214c1f188ca820306f49ac882480eb005c03a810108ea018c10f840e820301d400b88cd11b2039c3b780710e6e4edc46a40e7802e11d203ac07511ae00ec073843308621c7c251407591ae00ec0738761002e01d2073c01701e2235c01d80750ee611d203ac3b11199005e0d380e700ea235408080170686225c20688c8802f235446988d90e6a01c411d8065003a004400b801b023a22d40f7877106b2235c33c86bf0d5a1f6c3ee87b121661eb41f4888b07de10941bc86e10dbe17dc43d83a7077e22ac7ad83e5028242da08ec8d511a6236439a8071080604743bc4101834e234c073807511aa08ec00e8011002e006c0e6872b0eb21d9446b88b50cf20d2435687db0fca1ec483e8251045a0c8c18f835306be225c41283931d5a03444298f5b0a3a04040d188ab02221b041ec90b684a3019400e8011002e006c0f281d91eb6214c1cc89b8847710d421885a50b5a428c468422d80ea23540d388d301ce07343b288b506921d6446b86790e56232411d85a50d5a1f8c3e98251119e17cc116425180ea23540d388d301ce07343ac88d70cf21d9445a83490e56169435687dd0f5a1f6c3d8852f086a10cc349907111561b041c093d107b2514485b423b91ae19e446984350862428c46885ad0d5a1f6c3f187c90f8a08ec467869320be162c1118612847710c421a90a311a217cc9738fff1116082ca1f422d91a616942f2861d11160b8431a41cd80ca01c43a788b503de0d6483d407580ea23643af803b060e235a03ac0e706c201d446b8769204101d60d380e700ea234c46886d300761cbc1b48775119e22d42f985a707be4b2c3fa87d30c65039e0d381cd11aa094446b803b0ebe0bd40e688d504a2235c01d8775116a1d7c46c83df0d7e218c0d388d3068a1cac116823b01cd08b60d388d310c6094446b81cd11aa00ec3ba88b50ebe) (ReplayFast.packedGroup 6 0x12e1958329009609122d5c2d123a516a635985ea891318b42b6944c87e71e041f98776825f121c244812e8b4f26cc4b745898c5a1622096c29f0259163e6be856f1ae1163612e856f12d50e267b683888b1315bc55945878a7203ec4994585850e188a0cfc19f1789129ea8a84a70b0a1d4439f8c9a8b0b129ca8a8c270e6e308a16ed4a520b903360b080cc851b303462c873918b9086e4b282dd04360a3216ec9a705ba26322c1c4c9098e4cac3064581855e184a2bacc0d0e96316a2b2c63b0a9315fc9124343855e0d0a1a2c22d068901be040806e873b0bec2a440f5808e03d219fd4fd067d0df62bf837c823b1a9c08e4163873a058a077c3c101dd15762bb89cc8ab747148a1428d85be262a0d4c28d0351153e32e86690e1910d621a8e40891b31c424645498d9e122c33a452986fe03c417b41bf8c7a1ac437d81be8a1314a428487490e9e2772284c9a90e8226aa18bc4cd062d12863a3850887db12841f68b050ea22b4a1f6c75307d912865798af10e9e2b42175c96105d6479c7074205840a0b6207ac4a101e9151e21381f0872f0e5c2a3874f0e7a277a2a3c9d70e72276a294c9d913ae1d144d341cb839607e2293c39b09f1149607283759c8e0dd40ac8e588a4327ac5678ad48a131d343a98c2887f70feca0b438187022b4c55282dd15710e061c082e105be2a6a1c0ca9705d22ada176c2ed070232243a78c1a87031d243a3874118310afe15f8abb158a0e0455e450187fe03c2145d1e505162c3458441fb92ce07ec6448733183113e67d491db1c750e5e4d389a90e6a26b2072c39701ca16e42da89d489eb308c2d48c2088333ea420c8e3a87f70ffc1fd862489e708ec84544db8e3e153c3bf44cf95c22b2c3a78ae2895f1a3c94544a7aa2a321c6418739182d0e6e1cd84a70b722bea253cb050b6a2bf20e5c15502b239720cecb6d039615240ce8741185512660418e5c892f1b4c09984e2892715c4232448f8e0619d2241c6d309b9120631d85991f79119614b92a488c70ffc95f444b8896029a222cd331e5d10d68f38fba8867021472641a78042069a218c6310b7d10be25f853102ae137a214c25d239910760c491e881d703ac039441b8d0e1aea20cd2e11dcd0a8e1518e91053a3a3a20bc2a31ebe0a747b542a385460a6403b44158a6640321c4c3891acd104e90c837f0e520bda208c25d052e3f02163c60d0da60b1a207c48709ad102620482d12292435c8d19112867f0ad419f815f012910360ac94ba8113009482c94ff011201641224409a1ae0acca2f43ed8e9a2b521f4c2bd27290d1e15a9265001e0d1a0f5c18503d50f9603984c90d6218f42bd858313290f8e810831f257d03ce07984a887bb172c53143d9801e4992182c3b706090f5e2058541182d0efe90c83be87a7122c00f43c58946121c03943bf9f96135c32f858a87130e2412e8d5a877b01a453143bb8d8a1d6438643b181f60534a3243af8d560eb6641846f18b10e969818e608743371c03b41cd816607321cdcaa5154216cc553439792e625bc2d98974819f122c06743938e3e152c295438f80e6080c0ea43899eda27221c2c31d06520a04a554383a7c638e21bfc32d20ea3dca1bec2b9204d0aa615482a100ed0dee86c80b486eb055ca434373853a453a1b8d0d9032d0db6101801e86d718f430f436989364bca1b1c48709450d7e15987a486af3dcc078861e85ab0ffc16a4355a8ce45221a9c2111c710d361bc840508562dca1a5c1df1bb90d1e9ca8b9e868b0754039434384062e7a1a0c0c723610cfe15a901f173d0cee0af9140867312f4039431b8db607e2188c36f23390c3e2658072861b0c0c06c41b78c764d1c0db430b85b6001c2048076860f4d0c116804e85b308e416c42f59ada4d0c6ba42f19fc608b478342db880a4c3216cd347206201ca163c15327e5016e0a9813b1b110046008805a856f0044678429180224fd2146c011240503ce00880f284d700445b54265802232da12ac0110889094e008950c84a3004469a42458022436a11dc01125ad08e6008913e84630044928422d802240aa10fc0110931007e008801e843b34cc6cc4211802244920f6c6411de1077e0c4929c83ab406c148412d8ade097409641cf856249520e6c2d1203e4a520dbc0110c7644940988d350b2a183491192e51a2906ce1f9875b257d06be8f38f2a835b38640a7cd331e5504c60088d35245504b6301821707260bc208fc1ad036e06cc0d789ee823b1a4c8bb41018e561562078c011252503964e985b713ad036e3228c7e8123055c6b34075a00e3e9a039c01108c901be0378137217101be86080ae80cb02d403d403b8a46466a00ecf6d1f5e098c12f8f6080370a34835924a802f0a945d14011823a0044039806f0036036c0328431002e1e0403585e308ad0046048806f0036036c008801d0d5e01cc01d80f101ca10cc03a88b7086a1df483885a50e56238431c87d720fa239416388ac8123006c03a8073012203c6037801b0022036c00e86af0866125443240e580de006c06d801d0ebe004403993a9002d00ee03a803b01c901d6008806f0036036c00e86af01e100ee0378073025900760398074802300ec039801d002210cc03a939d04721724039806508c6005ca6080bd018200ec037860d01ca3f1c868811481cb00ec46f407380e6)) (q (ReplayFast.packedGroup 6 0x11c42378a5d0a72150c29f80c9089e45946e98dd91de23732064ca5d0a7e14e453082f10c5a45946ea409b81364fc4033810701f6459418780c90a8a51fc9078d8a819302646c781a1030a0324490846f13f5026e9f8806701360c3c91d8d9281374fc4033810701f6005c8b2830f1b2218b48db809b1b2a04f43228a60813715b43168a5314ea11c449a40678136019c00b8491224e04cc06a934d01f602f449780d923164dec4d1918305b5036605e91272306013c202869f1345026e0338211224e4d348e8813302e2035402780d501f64fc406c8303055a3b62033c12b0922026407d80670186041c4974067802e04ac04d80fb09221154321805f935e293461a805f00ce2df416f82e505d22f5c5e08c0706b60a14132409ba1a2005c095816701f612449f883a51cb2500c732853f286e137c8ae84b70daa116422f80030936399c2a5809a874b03ec1d28e5b1c1a14fc1d884d1096e39a424d8786874b03ec31691b7074a19148c58677230d0e961168e0e82cf0fdc0b383a51cb50fde72c93031cbd059e07d84910c5a46dc0a88645137e19dc61a41518cfa398a097c5450f0504ae10880990256030c083812f02a203ec4979165200e03540a487671ac104be07d892f027a24d40978151a1a248ec6b2412fa2ca03540a48d690ada1dd2095c017061e04bc06a812b029204d424d849d29923812097d3f11c12445c786412b8a7250ba00bc151002d032629c818513f9005e3c686c70f1a1dbc00b809902ce1954345844f0c7a47e4064812f07ee04aa345d34500f21a2a32ac65500ee052c06a928f1b7919563bd876f002e4de408786548ef745946df4655a6f2041c07d89b314a61e44237865514d21bfc3bd4791820e03ec49a478d802e084400b876f201247449f88ee5200e3b823b7c01721a21dbc6ae927106a51dbe00b8211002e434471e80991c72061418781a1200e38d4228845328de38ec003856d0ede1aac59b8ac716751dd68b28d668edf1aac2b6862b169a41045a34767889e33720a8c211002f43440a88017247636ec3ba93db1f52402407d8f9d200e3e9c8db878c802f005c29f90d102a24bfc3b38ee9224e02f4981943702ca3ec48c585d88ecf14fc893813326121d9a00bd0d102a245940a684911b7e14fc97f930309be1dbc22f801682a338dc07d81510a7e4c0ca1b84b709be38e4081849b097a1e1a3c7ce4f1a02395232cc6591b291e368c580068f1712445b047878a96434a3c2c6430fd51e0e22a915a8ef7150c003415189b205440c64775817a36ea3b8c77108de11cc61a477198d611c4618476f8a7e36f46c381070ace03ec03b8a5d0db6152c3878a64802f12446c381071b5203ec2b989ed02ca005a3b6c45525791dae0a680d48ecf460c03b4765a3ce3572300c2ad0eb9005e03b80170db618023b0c46f14991d7626984d5265618423adc491125d1d6624893508e9b1d2452a8a6b08de24da3a4c62914a211b423889328e8b030487884550c9215fc13a912b22f640843064739a3e2035c78641f39fda40dc7c341938aa611d20c7c54d017e064c268815f031e07ca390c239045a10222fac649055e53b496c82410ab9176e14d85da854b0a942fa45c980461722288c4670a211c6e31f82d888130abc9fd40f58c7e1022065c0cb01e9033626980cc8e33134c712455d8aba409a1a6c1ab0699181629e86048e2f08ec38447139e5a401c79447118de63cc237bc2412141120e22a92bd0a5e192466c8cdb0472090403990a1097a120c30646f384da476a376c99b1f611b463688f5e8dd72e5c373d4d117151b8e85090268dbf014489c8d5a8db351cc6c346d19f5243ac6dd46cf853647f2366c53d000d1b2e8758d648d8f4fc491d8d86861b03ec0a5830c8d8703ec52946c1aa26395a325c64b23711ace0798a628d5f15445c146a9830a1aa2356cc6d027a3202354c1811c111a9e6b090071ac91a962a283668d3f01c4802469d9eea401c7be46979ba6401c6e642b78a8a468415b83668d2b3ca40ef8f2c8d2736748038da087070e0c6ae468b9b72401c6de4383870638d2344c44f2275066607e81988c2b0c0c30a4683a4763662340c25d0ae216fa2dec5710b7919fe8df90ef004a36ca33ed3031cb919eea038ce08cef01a4530466986823c1a2ecc0770bb2001a32ac4cb0ca9196636a94368cab059c27f4653a3c64a421a2c203055a0d12328c16b26c917de2fb8d648c9f50d40394641a6f201cc10182ad252e075231ec59923f24cf425245f7a4b6355a1fad2b9239e01cc1fa923682730ca46d08d8f030235ea02dc05b1b86367c09c8d8c80b717dc02d8d9a8c771b5c31cc2a528f118de9f88d868c6b01cc26384950cba1a4c915463388560c2c49546219366180a30ac0fd01b1183e2488c328c134bfc7064607a3ba4952302c6ab17b917e60f593de811f136404745f782a6051c057412b8f4e1294269812a865307ac194431b8daa0c6a2fac6db0bc315cc271845f0c01176e2b786028bb31b5c36c8faa8bab0a7415081968ba72dbc99c45d186ca3e122e4d04b247e41448208b648b8315bc8fe45b78daa1b5c75445b585964cd2173c2e7182907de0b081f6828b051427143d587aa439a1e8c3cf07a20ae418945b189fe27bc2d7c6ff029601da2d6c2d128924522194cd6f030635b2096c62d0259) (ReplayFast.packedGroup 6 0x387c70e856d00e6084426381a11c3606040f58451166a4fbc59b41a7802e1c4a0c0c0171c2e047e8038e1a811b187c21f8bb880d318fc323405f80b205e202dc2b3205d016631f902f0796183200bc01700b201cc31f934700be016c2628241092201a40bb82bd08ba4d34083808d25da1572046c63f0c264d348178073268e2f8c04f861f01aa00941c2831680d3005c02c807300b61314248805f013201a408f808d048208e403984c50c7e069c819408d811a047e31f845d1c16152c38f91d70a56172c3bf4069a24e041c9338073098a124431f806917c6023404f861f2066035634685630b15027e28b809e811b449c93381070c7e184c30682bd249e14ac1858a4880d3449c31f845d1c16152c38f852b08ae187c1c6877f0b3e1bd435d831d0e35016e00b805900e618fc02f806900b6022c0bb82bd08ba40bc2ac8fbd0b8a4412045c0730c7e023202dc059002e01a498f810700e618fc04c808b0922016c2ac8fbd02e644142e5836314c5016e04c801700b201a498f81070116117406a8059002e01a498f805f00b5035604c801700b201a498f8107011601cc25e8180811701cc31f84c701aa3ef40b984a301160a4427683dd2209022e98f863f0c2618342e281bd0116403a034c01700b201cc31f805f023e12440348177057a1174817934d0c2615645f18fbd05f2041c0e04069823e124404c805f0342005c02c80730c7e499c89383bf020e09f4817860d057a08ec26b909b00d2016e8b2805a80d3081c3b493b700d1047e00b805900e618fc08f808d89d613c49fb808d0c25047e00b80590c7e017c1a340f780e6449c05e84eb27ed027e28f8a6280d3047c4f180f71515016604c8017013e017c0ba866506fe0864034805905ed042615f81f880b318fc22a8059021218348108685063a09dc2f4859505b1042631f85770afa1ae4030c31d05b101669ec84550f0618fc9a380730472090412985150c3e165408481a7205e17b4113806100b209d42f88521048a123c18541a78c7e4d1c84594f7214104269ec87830c7e4d1c30690a106560c7419381a70212109c185852080d301a404c805f013e19940ba82f680d30ef400b809900be0dfc10c8be3013e19940ba863f00d240bc20d93f7220a089c03583ed07363c4c93c8fe88837005c04f805f06fe026410c8be300d240bc1de863f00e6094c28a8d290c3e53242d183cf8566153a1dec0170132017c1bf821917c6027c33281750c7e183403482f781863fda034c4910c7e0ef49fb91050cda01a417b8a630a3e01ca1dec07304a61454a6482f68433152c8c582190eda030a10cce0b0a961c7c1c686fd0dea18fc8c580c30e3e152c3368eeb0a5619bc3bf86bb064642d410c438d8c7e187c306877d0eee17141ae841a840f2a341cd8ba4830b15fc305924f040d060604c805f034212445468181030a45bc781437f813e124404c805f034219940ba8a8d0302061435491971e050c36a64825526a90be617b837f257d012e380934700e6012c6278fbc84a318340dec63f268e01cc0258c3a82e7113ca4a409f802e017c0de809f02e6035404c80c308560c2c9fb807309ce268a115c63f00e60a447de84ed038351d488241bd8422136400b863f268e017c04c81a1037a05cc0e080d508560c2c03984c91f7a0be43c1829109ce183412885c305f60c9c1158729165a2a345998b31033a0e349dd42f9898e128c264863f17c6032430684e909da4fdc1de91048193032417b40d58d621bec2a880d4838305cc31f9347299211449aa866d038251bc2cf842b061601cc14886352456131c2c1924f1ffa29220dec09f002d069e17c82fb063a0c9c1f383ce81ab13fc2e9850281931ca47de832d20e9027e31f8c1c80bf017c0648073099612f41168153002e035404f8dd324d24a3a04fc539030a027a06ac017224e4d3409982bb01aa0c347be405f80e612f4064805f02a7054c8b7405f845a01cc265805e813f11ac31f809f0a260b0438a862480bf017c0d3923b1ba5069e9388cfb1ac5017e31e805f0379032621d852d034e041c03984cb045a124407d814d0ed60322296c43b060e10ec0d3801700e6132c26984d50c7e4d1c11680990a7219dc15e81b50ace117481786e304fa3cec2ac86e6887701cc0d380990186041c265878a834f14b400b8073099612f411686552012069c027876b0875195632a814d22dd195602f863da1a2395a02fc491002e18fc07d80d502921b04228805e8a5b005c31e852d0caa14fc03b810700e6132c269822d0c7e0af422e861301f615646848a5c8cab01cc26591651b7514b632a822d0a5919de9388dc28cab01cc265822d037918f600b8073099608b431e81a700ed18f60de852d8ed6479c71c41bd9f4e33ec71b412b88a2483207bc0f7037a04aa0e3c1530a7e071a295c42b00e234bc322871f0a96461c296852b090e2efc30f45e18c5a18c46f245dba0764cfca64445f8db6054c2f0443ba00e3eea1fbcf7d207a395a14fc2a9053e357a1d8c7e129910e9612e8b1485e3190c227859923f2523c23e42db8f0a115c8644265841e01ca0dcc26503722562132c46f08e22d120dcc46d12b9059e31685da825727f459781b9151d03662a1874c819327b40b2804e8137468421d86a480cf460c0bb4017802e019c083809b092203ec49793f1149a))) (q (q (ReplayFast.packedGroup 6 0x35742b6862d1a06357c86c8f851f16355a03fc30f00e608446ab84bd1aca031c0c4807f023604fc1b28f851abd01f63d2838080130044060800908aa4bc455740098022080c011811f01820024248807d014215348c585c9028a01b6234803300bb008c101843909364bcc53187c3185e01b402e801f018a492406982ab0f4905167288e4d24263952050c1231cae397c2b6862d1a06013c86c8f851f16382203ed0071c9a14c412194511c82436470240098022080c011811f0182082c03e855325a20c3c88c82110c52172409181451c9e397c7048e6319ca33a423480330ada031c35580090b7e16ec21c826104b207fc24f87a90586061c0504145a00e394472a856d0d5614dc35641239c6a401c71c411f818211449af830c8197394c01984690022030473280971cb6401c730854d23162ac421c8e690b9205fc24d90f5179e181204bce53200e0844730406f84060aac13985b4802f190c2cc844f088e187c99e92208023005c08f863f268e01cc25e8011056a4bb4819934d0c261b4c346806f012e09dc0658577246203de057814109c5032e00b8da31e5e47dc0284097856a4d3407b80171b3e3cac7a4927323ee3c72037c11f0c7e004481982b50c261a34369934d00e612f407b80170b4a006c0e4812309c60354099861f012e002c26e852f0a62441422b864f04ea3682008c01701320044061806f03da0bdc06581a71b3101be08f801101ee005c2d281ad028a01bc89c81811ab10516039863f268e005c15782030b0253b43ae8b9f0da602bc34c81448023047c31f801705ee0044065845303821bcc00b8e17200e120c70d41c1802e491c79440cb802e0d1c797401185ee047c31f80f7002e02642d2801100de032c0c092471c2d060600b86f2819701cc25e863f299219b429785150ab21a6408284de80df18fc7098f1729be01dc159902f046208340374011855e53b4039863f268e0abc101858100464b6495c902f0eba13dc11d868d0d3207042bd831726560684890839d05f20044065411f823e060410c824502460aec03980f7002e0bc401591ed00a247d43218257248e0a9478d42f1802e368c6d28d970c8615cc14d91fd1b4e491c6ce8599089e4cf422391d726e90aee07b80171b323cbc015864300a6491c12b8f29054b1664227920f0c3e17ac129875f0ab1069e3218017293e11ec79481a704a611a4867412380e6005c091424581ee005c91d8d9e84330604039811f01ee005c2d281c9024609f40878fc7043244e46d28d97053616248fe86451b4d08666cc90eb1e2d048e8be910b06ca048c57b41c99e5644e46cf4181823e07240c081ed85ee02640618017068e005c3798643002e491c70b8599089e0bc499e8447242e26ba0e4c11f002e072489c8180839309146ac4181802e1a0a08fc0f7002e047c9ed9127017a08648c180730266444425e81811e923d5479c82a500a1060607b80170302138c26f852f0a7a430c7ac917f03f1060607b80171e563d2c79f8f351e3a18b480386391e8e462c8bf411f802e047c17b81c903020aec22983190de6005c7088e170ae60a6c8038e1b03da47f47104319802e0c6470942bb9c3a445c79741c9802e1c4470f41c1839216d20c0c11f002e0aec17b834708aa114c379864301ee005c70b81c103010d1e3798e1c8577008c10182f7002e384c797845305763ca40f680070a7a1b549c484e5015e056c86c807685ef03dc00b81ac823f03dc00b85a5035a0bdc1a3856d0c5a51346998e1506c63844087829b203a16f48fe81fd0b2238842b493550c8a3bac70b871f023d0d8e86c8f851f1602ba1a3c0171c3e2b648ed42f7802e03dc0d68e131e620afc17b831993363c5a17bd0d918950afe15493e700ed0aee18681a684ef18fc15d9267092e184a10cc0bd0bb61144a0441c183da388429e86d50c5e316c62193ad186905162608017028a07020f5c75d00e50706710853d0632137470d84c1037b08b4057412d8daa18ac2fd40f7842248ec09681bd002e070431f80f7195e32c46d1807318761ac491585951f790706096801703d6368c6d2869303823664321920f0ece4534a4f852f1b4e18bc3b841eb837a005c8e893db201202bc7a781df1e81070600b8da3089e1a4a096d23b037a005c0e08693037a449c0b8809923a2068400b80bd01ee07042d281a700e64444277810f1f8e2cfc0f58fad1e3e04b47a841c1838218fc94b820781160d1a0e0d0091b3236842d280991b4a15b41878641034207ac087827d074a365a0dec2110382005c0de830f040d06f60de8643043106f600b81c1088a02640de81c1002e0c3c0d082770c7e030c8dc8be3057e0bdc7968f530d5618c44eb42f783d647d44ae85b912bd0afe04c81a11b4236646d381eb0c62257213bc017048a17e413ad1391e5909166d291171b310866907855102e5070600b830f037a356410880170bf2386a0dec017061e02bc10c81bd061e07041088017040e005c228946f17c634cc04c81a1002e3cbc796800703d61aac59d41c1802e38741088017037a18fc18780af0132068470d81eb1c26091422881c0848b51bc59c86311c4106f61878017015e06f410cc12f08a6070400b8207815e34cc34a41c1802e386c0ef8e16837b0c3c0de8211002e02bc0e08f2d03d6495a0e0c0171a6506f618780170132) (ReplayFast.packedGroup 6 0x2431f80a1061e0d0a062c63f268e48a45ac822a80ff154ca45860d00fe140a050c5532a061c1c0b7948b0c1a01fe26393ee801f03ac00840098012004405f9119014201fc0078e490a9a190c06284d90922032c0cb870f01b6532c7c784111fe5032e008816b224e063c91d8de51b2614f4a2840c581420024008800f1c92190c314807f017e44641088feb1f023eac08f8fe6801f002400880bf22320284007811b032e0314065411b8236003c004801102d6449c05f9119014248ec6f28d9328ae377208dc0090022003c0508f8d01da065c0048011017e446405080cba47637942068ddc818b449c09980111f1a1ce2007c07f00120044050811b01da065c00786691f01003e0508011001203b40cb8073023601fc05f911902da46fc2a990ef25e244ec96880c50196002c00784570c52113409186190c2e00ac0f98293024a255a091d1bf0cfe379408f8de0823701fc0048011017e02847c680ed061e065c2488f811bae0c0c07e892f26ba264206dc70f0bb231bc00340cb9b7e066477440a18012004405f91190142136424880cb0e1e00440c589c2818b083c24384a51ffa0c8c1978546814301fc0048011017e446405080cb01b6031432193db2052113c724869723ee1a72062c70f002202fc08780c5002204ac00889b30236048c0a28e490c5218ec2088fe88257008489380bf0256078481d414588225312091c1f91f8a18bc08fc6ab0d01046e2488f831ed61b5c63940db8196028403f8009002202fc88c816d237e154c15b92f125a22aac187810f0c520a544d9860301b6046c36b811f1eda47d208fc4111bc5046e13e81f9009e0e84081c537172d036e02891391b0a36bc5a88daa819700240768010818b3cec13e85a6814301fc0048011017e446400380ed00ee1b5c05084910e1e3d7c181857317e2493c63940a1802202fc88c80070dae4bc49688aab0c520a542b0863900a101fe0049069002101b6260814709c5019614d85c080bb3dcc2ad4033a3ae172c26d4009a4760174004803300da01946d9406d80120174019911728d1019681e8dbe80bb002401980111ad201746b08bad0d4e11a42a692c30872164424d92f31aae08446b180650982475c0968d6a80bb00240198d691ab615cc651801100ba358c0328643089e4e7c2cc8d5d00924054023829b23fa35ac134855723ae156c6b286d30ce22e4a032c009006635a46ad85731ace043c6ae827d053647f42c486451ad501766b48d5b0ae6154c6ae920f1ace043c13e825d0b122e5c90586451aca14dc6b5403380ba00cc032806d00fe40f48f38f8080ff0044065854d0302061a036c06d1ef251fc81e8f87061e077c76e406d9f46084406240658022030479e8451155d00ce02e807f006609bc0084033821e036c008911700da15340c08007014211a4019843909364bcc08182a700c9040e7af93891da9028688b8f5d1f423d8c15386d5014101b688b806d200e3e9c3768f6080db445c03640db8022030498b8211222e036c7d090071f5d036e008913b222e4b442a980db200e0c3c7b082a71b6201ea06dc9b3000e1aac7ae8f9f054e14dc03d8c81026608fc825947680ff004479e845308a2043c4d9860e80bb004406d805d1ca6040c03a807e8207036c008805d1ca638bc71e8e65022a09748038e61030239a49da843081b7004402e810301b6060403a8115021e084408d8469006610e408f86290246014472c8e6705361182091c1230c5a1534060935f00e612f40968e3104ba1a0425684b1285a2e5a096c6d52279048e71484291cb9047e06090f482373944316811a81b7040c008805d0182048c06d8455155d036e008805d0206048c08a810f025a004431680db262e047a06dc62d1c9e393408d85310aae036a091c01101824bc49689317022a18a4091812d9ca2401c72f41238236047e8038e2b0852398a08dce2708523952081c01100ba046c08f8075022a38dc71d80110302001c081853d28f604b208fc01100ba048a08dce35200e0d4a02ecf3d08a6114461b40098012017408f8dbf0236373c0a28dd7061e51fc1a58d92823736fc08d8ddd2416375c0a2d1db01060dec2ea411b8236375c8f880b502b60dc208dc30f00e6046c6c9411f80ba002408f9117002206246dc947f0289062690581459b76476c15492e10db1047e88b8dbd023e10bc6dd411f9b7a0c3c0398d87023712f420e405d8012017400880230406047c04b81450a9a060408d818780223e8c7d5800708d200cc29e92b318be3ba20c0c0c12315051600880230406047c065811b872a021486c85d481973e8c062d0071f610176004809700b90286315856080db3e742178f9e80bb1244008911700ba01b403ac643040101b6008854d0046080c08f80c1231617240039483002201b47ce405d8022008c101811f00ea0afc86c833900b901d603a8f9c812f0c3c1ca405d80ba401c6d88ee500ca046414a913680bb3b849268f9e8013004410180091ad20304011811f1ca6025c02e864308aa3f2410094db155a398202ec2030046004408f80971ca600cc23480c10922032c80382c11cc20a0c2a685c900b9025e008811f012d01fe8038e608013002403f8d63092202846b38643018a491c6b040c58c8635746538ca3089e4e7c2cc91d3186a011c7b9862f047a0b2c2d48d6a8143)) (q (ReplayFast.packedGroup 6 0xc7c7b98cdf0216167c06a8675001a046c09983c9046640d42438a630a5e139208dc1f50a5e042603984bd09b901f60258011001218fc126805317c6003c26c84910c1646ac084807d023605ec03980f109a60cbc18f83fd094a042c53181e504361424003411b8012003c26c80530096004403e82b902c20efc93a41098c7e02862c980f080fb0fe415792190e5201cc1ff83fd25320efa025c00f09b2002431f80111976187c084902f0236012c157863f049a009c14280a08097014c025800f09b2046c84d8009021232ec008863f17c6124403e83ef0286109c191835b051207bc29280ca80fb014c00784d902360024084902f0c7e187c65d8011049a2f8c24882af004e09f41428255024201f45bf837500d1048613e84a71712001c0e58f6d0736378a03ec00900a62f8c007863f08de01f208dc00900b6042602580090c7e187c008824d268e182c06a800d070a4b64025868d0012182c00780110132046c08483ab2745046e004804b0c160c12084c63f268e187c06a860b049a00341c281eb0da634a465d92b9040601cc16781a9241212f4119905d1bfe07d2034c4d909222b6a025c0090c7e187c65d8011049a014c5f1800f09b21244309860d009601a48d58027249e0b3c143828504aa0284062842706b6298c0f780cb06ea072c3558b9117de2ff463b83870741032e26c8ff6818b06740e5810881430484221807fa01e0794882406980d2002203ec4d9092203941ba894680a7002431f80112622014c03e85d7018a183203ec0090022155c0298c8d262e430c00784d9092218fc06d807f205e032c013807d0c46061c2f3407d801201fc817863f0c1a1bf400880730dea0a5400784d90922155c8618053191a02849889317268e01f4042838281970024065807f801e136424880090022155c98b80530c7e4d1c2bf857d0aee009c0c086d30dfa01cc25e807f0f4a138a06dc333294a12a453140a18efe07a41e28a6280a700440049317262218fc9a3845700a640bc30686e90dea02843aa86bb19760dac1578073063a0a142cf8443004e0f4c33a40a1801218fc029860d0dea1ba437e902f052a0044988931708ae155c861800f09b212449a3809d019609f403980a10c46497c5ce82c100fe13e402884d7090e2e2412d91db0bed028622b859f0366115c24885a1087e187453181dd16b2417433a87190f4a0e04293409da622155c861863f06d61dfc21f81e914c5014e008800926224c5c22b8557001e18fc2b580a1013a1d5434392db0d76184c1918295055e162c33784a5044a00a48ed80530dbe036c8f68d6681b7136412e86cb0a621baa029c7651392014a04ec0090022155c98893170142115c00784d90922036c4bc845b0da61bd404e802704fa01cc09384bd0742138c0ad83751392097436f409d88b625e431f93470139036e38e93110aae430c31f860b0f02075c0f481e314c61e9c21f8623050e04a42078072814318fc9a3838d06d61bf430580d5013b00341c292d8801f002431f8011001e0274050817304de491c91d8dcc81430274050800f001218fc5f180db04fa051479d86d10236062e35581898c622ea208dcf8321d6376206dc09d0142003c004863f002203047e984130c1a036c08d418580e60fe495f83fd1f7a093c14940db801218fc050809d002203047e984130c1a40bc5f1800f0782036c95f83fd065a0c7c13d80e504363ea206dc0090c7e028404e801101823f4c209902f0c1a0f045f1800f01b504860bd80730242007a091c4911c52358c12f8b90813b02840078491001218fc9a380110aae430c9889317004e0274646812303021bf437a80c5030a40bc14a843300e63aac03e86230bce09240c3c28500c61aca03ec1b30b9e165430e807f02f601f20c2c009191a18fc9a385770b8a345431181b3058201cc03f817b234606146e194b3231106062ab8c8d2622430c31f86130c1a17142eb86230f0207a4531828501e50276050801100124c5c01393110aae003c248863f268e09f40a28f3b08ae027437e86e90dea01cc093902f03021d5435d8cbb06d60c74142859f087e110c33a848b091906065c4843f1739049e039863f0c1603542c583bf2746187c093824704fe11045c4409d801e0044004931701421b441fb846b2622115c79d827d0aae430c248863f0c26183403983bf09a60604343858b0d76167c1918623094a0b041128029013906065c487810f4e10fc10781e30b0a04a2050c0090aca0282091cdbb268a01e206dceab072e3f62050c00f0012028406d804b028a048c27980ca828b48ec6ea41238012003c24880110142036c5f1804b0de218fc15c902f05f200349a387030af60e1433a81eb028a403c88281e503022ba40918631093106065e382ea828f18fc30f8f73275d0516004863f00e63ef4245844306d9048e0418e3681b7002431f80110e8a03047e980db05f240bc15c811b8a9e3bac18092be81b7002400880c10c7e3f4c3a285290c19032e157902e818b1d542e58d14814318fc9a3804b0dfa0abca7692d880ff48c4269832b16b20a22025c63f0b01003e004863f0022026496881930182003c050802700fe113c025863f04a101fe31f92d10182064c22b8be300fe01cc062859f1f7901fe5f1863f03264b4406084570aa601fc0ee80731f7a13bca3a40a18022) (q (ReplayFast.packedGroup 6 0x333a093c00919f1048e0048ca882430054921411b85a2119c24e8531097e1444287817f0e2a02b431380290879042e53e872d14f5042614e86991b850396059847a81c71d2c624408d8bde06ac26c870f08560c2c8d4808c80cf019c89340db8c9a443206ac2b3273103360af92f50675032e0048ec0818b0ecc050d19d02e9027e15a817707b2075204ec2a1054e36a204dc159060d02660b29126812316640ae8d14811b46340fc407fa32e34ca03ec389139101a6995896c80c71b54317919318350186328834480b705b476f4059817e4bc2029cd950a82196201ec42b0e1e2b5a015c17d020a10ac5694011861e02ba006c12b201100260048011001a009e31f80bf067d003e34780e2801b002431f8011001a153487a84750182003c01385cb0bae475c30690210d0a0c7492f82d8804f18fc23a8be308ae1c7c1c6836b0dea167c03086ba801f0024008800d0a9a18fc23a90f5045a003c01381dd042212440bd80590b8a014a013c09900220024006800f004e1534646863f08ea43d4015859303ae07a401e849114c6016c2cd9321205e18341e08427213644c202dc00900a7345404f8072807b026c8e0402b81320044004800d001e009c116802b205e08441af80110012003404c800f004e0844248802b0c7e43d4060854d045a0fb4003803d0e460244a52805b00a610240314053a8a60e0201ec09900220024006800f004e1534646863f045a3aac02d8fd9086a035c780402b8c7e43d4060854d08ea15f42bb85c51a2a0844248809116b20b62013c54d191a18fc87a80c108ea4d1c38f91d7071a165437a85f500e60b640138554801f0024006822d00a600f403f80090c7e014c2488011001a43d42a684750182115c015808d001200f4817805309220034008863f21ea153423a80c108ae00ac007822d00d2024416e835f07da0e6c03e409183ea40fc5314069801200f4817829500a60044006863f21ea03042a6847508ae003c116814500d21e9417582b90d561b4413e8f3b031101a61f6807b1cb900f60298491001a0044004863f21ea153423a80c108ae00ac01e81dd00d100f60298491001a0044004863f21ea153423a80c108ae00ac01e808d83d201a604f9274807b014c248800d0022002431f90f50a9a11d4060845700561c8c007822d00d2182c346908b007a024404682eb011e14f471682e718d502361f68007011a01f2048d4850c7e081413e408d8702187457f407da3ce399a01ec053001a0044004863f21ea153423a80c108ae00ac391800f00d2422c305948509221c9c9a38073013e00f418b94a520ba3cec5c4406980a612440088009001a18fc87a80c10a9a11d422b800f045a184c8d58069153a01f4175853d05d901f61f68ae9000e0ba45664069852a014c0088009001a18fc87a80c10a9a11d422b800f045a051403487a505d60ae43558085024501a61f6849880a70844006402b8a9a187c046843f0922298c0e89042801f084438f849101390036004863f001e1364029800d005601a403e83e30c1901f631f817320f20d5a034c63f1a2a170c817860d0d0a08ec159870c809718fc2e585d71a2a3dcc5ae860c80570044004800d04de014c31f8173001e136404c802b0096403c88281ef03ca01f42f2861d00d2055c2488383186a2f5c1708c0680fb44141fc863f02e64d1c2bf857d0aee009c03e80910c164afc1dd831f06260f32048c3f900e6466c2aa831f24620f443d2407d86ae18742e3838101060e0a025c05300560fe40088009001a09bc31f8173001e1364248807d0122079c02540918c7e4fdc06d81dd06ae298c990915100ff01640bd404b802200240078053001a00ac03e813304de18fc0b981e5009640bc3068295257e3dcc1fe85cf043601ec1c1407d8c7e1364050826f0c7e05cc248807d08de036c1ab93210c1a4afc231832f063e315203ec26f0c7e01f4025860c80fb4afc231832f063e042c0f8404b8b8a0d5a015c00900a618fc00784d90922012c30686d300b6426c0158593084e01cc191835b097a37fc144402b80120044015807f0012003431f804b001e40bc14a805302e603141cb8eab012100ae02980090c7e00340b9804b0c1a003c26c801100b6426c251902f092201f4807910503b200aa03ec009009640bc006863f00b60a540298173001e1364062807d072e072a062c0090c7e11bc75584a70123476c72a407d8196003a015c02b039600fe01f828d0e7a1cd4607402b801218fc015404b801a002468a8cbb00a618fc00784d9002215fc2e2900f220a07bc0f2804b00fa13cc84c407da49e182c14380c4809700240068d150b8a4414297800f05664264369810880572a345728eab15ba133c2868fda801b014c004863f001a00ac3068185001218fc00784d900a60034015860d205e0f3c775402b8c7e104c17c8580801b00240298be3001e1364248863f00220934025800d205e183414a92bf03660cbc18f8cdf07fa042c015805921360a240f280e5043613e2015c0090c7e012c029800d0c1a4afc7b9859f065e0044126831f0216337c19381b308c61b1481783f917c6003c26c934703ea07c42378b7f00d202441ba802b05721c0c0288675019a47b420c400d80960044004863f049a014c5f1800f09b212449a3807d0c261b4c36292bf08c606cc346832f064e) (ReplayFast.packedGroup 6 0x18fc81680250c7e1b4c84593d700d9009631f82bd090a0fa430986d300de01b4037806b004a0af4817863f0c261bc41f493471a8203e4032824100ea428494681732022015a03ac24325fe0512032c06f004a0af4817863f0c260fa403984bd028e0efc2e291050a5e4c1c032406f8c7e0af43098703205e12140399347045a06d49188563028d01ae15e863f0c261b4c1f4848500e612f46a081ef03fe05342714025857a40bc31f86130da60fa42428073097a4d1c6a09267004a49cc1c2860102660c5c035806d80920722035c4e300cb06a493f827680bb18fc9a3808900d1012605784c101ed011e10d829702e500d60878aa08067041c3ac403182664a3a011d183009d000e001828d0046095403a81d7006214fc184941304564364127400380ea075c0118255006204ac0f0806b0c8600cc0f286d500060864227939f0016011c0f1862f00de1c3c62d400380460954001854d0069000e03a81d70046095401981e50daa01ac024845503ce000c29e81d509ba1164260806525c5012603a8033004601ac32181e503ae09540f1862f0a7a310a019c06b0c8601d40eb802304aa04ac01980490432000c0ea86f90bfe093c210945b045501262ab8643089e1664024933d00b900ce2ab806b01e600cc210822b0da6008c12a800300da075437c824e8067155c035803301e7483c10c403380d6155c39586430046095416c800300660752035c1e903c601d40eb862d00460954018856d289a08ac86c806b1f090306347871680eb18fc0118255006204ac0f082af257201cc3ae806b86ca4764127402383c604bc10c807503d2008c8ba81e6804704bc10c807503d200c4011821103aa1274035863f0c8a075c0f285370d5603040c580f308da31ec2b684a31902197ca1440f3987e536ca4680f2831711c42398c4481834e749de85c920964104238927680d7078c09782190422075424e807503d200c409581e103160304146853900d609a413781fd187a11bc63c426f894612a432f83230d7501ae10881d5031603041468539025e086424e807503d21aac0f2946f0aa201ac1378c7927ba1dc2137c07503d21aac0f28551025e086410881d5093a16e41e28b9484d308440ea818b01820a3429c81e300ea07a4018812b03c20eb40fec62d0c62075c0f286fb0b0601ca0c5c1e3025e086410881d5093a01d40f4803123724b440f285c9051a1aac318840b18fa308c16284a8825f08440ea812f03ca062c0f38f3d051a14eca1c94c8831701d40f480fd025e0794355821103aa14dc25d41858c7e1832097c6450aa2430c336812e82874ecc9f49284825f03ac06140758c8601d40f380fd025e154c9078ef7043104be0f3828d0186527c8d2821880eb09bc229812f051a0864a1881d480cb0da4127403580060752018c035043201940f3803103c647b40c2406580ca078c01a8219030a030403a81e9028615c431f911921ea07945f184130d5618c4649414383c6061401a821900ca01d40f481d7053618b40a1856104aa1b5498b81e480eb030403a92f103aa000c12a4065806a0a3410c818b00ca09520c5c28d061e4fc41274143830a00d410c81d70536407400282111ff20752032c00325fe0754116824e806f03fc25b849b22c600a42244035830a00d40f3803703c647b4014939e806f00d40f3818503d215c412f803703c609f40a1869908ca08aa01bc10f03ae00d40c2803704aa07a40f1827d00ca162432281e4806f00d40f38185006e154c08981e904be15c40f1827d0316075c087829b0c5a2e5c2c4821528f219140fe807304d21b4c0f285bf098a13243948c948317061401b8113006a09f40f181e703d2097c07581438c7e07a40f28be30315044e2a9920e806f00d40f3828d006e4e7c0149162806f06140f4803503ce097c8b4828c806b061422981e908a24d4c2c881e30ae216f4314862d0c62075c0f2811301aa08aa001c143054a000624e84670a6212fc7fc84370a22143c25a84b709ba00040018035006e0fac35f8679069e4f9423f87af0abe195a16cd31503c90b3e36a85410c5e0f5c57883c319090b2e0bd930302bd0b0e181814b1f7d0b0628d8448801300242db42bf8012163a151c00905450aee00482f48573002437242b580124cca152c00919a10a360048de88507002473e427f801235fa13dc0091d6d09de0048e7484eb0024751427380123a2a130c0091d3909660048d7284ab00246f94251801239c2127c0091bcd09360048e6e848f00246b64245801239ca121c00919ed08fe0048e6c847b002473c4233801239da118c0091d4108ae0048dee843700247544219801237c2106c0091aed08160048eb08403002474741ff801235e20fac0091ae907ce0048cac83e300246b841ef801235ba0f6c0091d1907ae0048e8083d300246fb41e7801235520f2c0091bf5078e0048dec83c3002466941df801239ea0eec0091d6907660048eb883af00246fc41d5801237d20e8c0091d4d072e0048e828393002474341c180123a7a0d9c0091d7506b60048d7a8353002475941a780123af20c9c0091d7d063e0048e84831300246be418780123a220c2c0091bd506060048e9882f7002473f417380123a4a0b2c0091d8505860048d8082bf002474a415d801232aa0adc00919fd05160048cfc82870024666412b8012))))) (q (q (q (ReplayFast.packedGroup 6 0x328c0db40138222014c00981771ac2328c0db80531946329c324847b0a5e02246b1812f047250dc36980f6825f014c09741778222004c0b5d0d10111004e32480090026048c0f9820d035a000496881fe828b46140fa401380121924029938300263584097cca51942358c094c0011ac9004e32489630a5e4e0c00480131ba64fac959804f0452363a009c6492706088400480131b9a01cc7de8467093a164421b40138c92258c29784bf09ba137c3698133016a06447528013005243540948ff909aa134c17d8cbd046d044612c8111011202e48658111011200246de812f1b7632d465c80011b7104be088808919160962088c1111b760c3c31b411180a6465c6ae405380a601d605980d480a709640298075017e022408893f1048d044603a8111028a01d409781ff00a602fc04481c703e905161bc82ba825f01d402980bf061e091c9f88088823f06b40d08329037101d60598053a222047c004805303e236bc0588d8500ea0bbc6d6411fa222047c029925503e1047e044934327e2022a03ac0530c0e07c2029c05300ea181c09740d78bc2047a03ac053004e082c06b8075205244ec13e8189057e022412e8107021e03ec507407581ae014c013820b0ae601d49b981070112190c08786c281af035c0a2818900a610448ee81f4828b014c06b844f041a016416d8089286206b206bc60700a7014c0ff80d585a2435c0e792a080a7035401380530112035c116827081af4bfc0454053828a035c06a808900a61914072852f28264d0c0454053a5fe4d0c0294145a4aa035e14d80d50112035c22f81f481af0354044837925fe0aea06ac0d501ae05148a981f4828b009c05881451b26065c0b588ed2205051600480b122a636240278141008e446c0fc40d781aa454c6e140d586f2035492a81fe81ab0de492a8009035a44642068160819b18fc8a482d10d320acc725803b230200548c8406188de0b02004c009220e018401280c7a3ce000a030c009220e0184063824d23ce000c05f945122321b32063d10700c2031c001800904ea476c88380c7000651cc1544061a20e0184063800301aa020a063c0bf0199018688380c703be441c00480d7047a1224030825081af441c00481450c863922069c0830005031e2a68009220e05dc0a080c70326000c05f80d725de065c0bf816b2386034a0c9d2e100110186076806082ef002426c84910012031c0a0910702ee000c97e8e49017e514484086bd01a612cc4e04177828233520a2cf21000503560ab800880c3445c0014009842200248838047000601840a2826102ee0a7406a821a82ef441c004804702b702140014145a20e0024023819280c3191400440478c8a4f5a004d1070472084403984cd001209ec88380250006098404280250006056c0a28295053240bc99581728013441c108807309a209dc0ec826102ee000c03080ed02e6002410d8047060604fc20383a282ef441c1088176832709ec0018177a22e09820afc6850e110576003803582be3e240bb8ddf02ba3fbc12f819304fa075c73180b3006a07547a9403583ae398c0c980b11e1e00d409f80ed03f100d60af8f8902ba3fbc2b881d71cc605dc13e8ddf04be07840fc802702d600d20f0c15f1f1205742088fee83af057c7c4829921a23d4c03d819302ae02d48dd8fe482bb064c0ae8fdb008a4e7a0eac107255105760ae8f5302ee46946ef415d800e05747ed815f1f1205dc8128dde82bb064c05c81771bbe1a240ae8fe482bf064c0af81cd85a245241fc90e482bf190c7f78007039a3f940af8ff10326506424481f8839b057c7f88007039a445c73141cd82ee377c07e81930166016c9b38f53020e18ca0dac2910b0505de69f819282bf48bc0c9415d8326011475292331e1d051ea0c8d5a825f009413f408b872a355c097808b072a355c1238d8700ea05746c6864500a5022e123815f0116051c6c9408b82ee36340da8d910356014c06d808a836b091c2d2819ba196115a0bbc1771b0d057e059815e82ef051c0ae8d9282bf0e546ab415d848e04e46ab814b8166181a0a3c395004e355a09cc0b519a904be0138d928117022c123412b895e1832093c5532151045e8a484d10a460d5207bc241046d03ce01281e6813f13440cd8392811302240f782d1013e36841088d9f21ae02ac00a817f03360a4c8c080af06ca03cc0e78d5881e713040ab8116813f07bc282808901170104039408983de02cc10e8d5880830b4486b80ab002a010455a92f7034501d6059847880df020c036c14902ae367a035c3fd01e1019603982d31f7a0a440324069821629fa032d3210c1901769f18f68804f0734012c02500ca08b4187802700ba072c027930304350176034807300ca134c26a830f045a017403581c126060982035c065061e009431f8d4100d6011c0ff817304b60c0c3f9821680d701941168027059601a4039806509a61354116863f268e350420882c3031205740d690a1058d01a6032802700e6134c26a830f0c7e4d1c6a081c9024e07bc0ac80690c2a05ea032c02500e618fc03282111c92027a032c0251a8201940d5806b00da499c927806f047e49fc0af406f83560684037814b06062a1c03a89e7027101d60d5810680df094493f804e80db18fc819406b804a022c0bb40658c7e40cc31f82070c7e019411d902c80cb) (ReplayFast.packedGroup 6 0x15bc8fe8d6b0c8a043c2c4408d80da014c01e8d630026359408d8d6080db0234048809d00f600f403682d1017202ac0c880b481235064045408d801e00f4a63408b807a003c029808b298e35a2045c053001e012c044803d0026022c6b28d632332357a045c053001e05ac025c2d121ce02e486582d3015606441ea91a306ee190c331403d807a004c007805305a201cc187925507aa439c26384c9017211c423986450c86468c91b8125259e02241858627065e0cb418f94170b4612ac32e86b7181100f6009803d0aa61544039804108e6452428083f9228900f601e94330096140c27e8705041201be8c083b52485012e009805302de05a4044808b00962ecc6b2404b82d205bc044927f011500f601e804b0109017e8ed804b801e0a54079827f1b7e43e414c8db2807b014c0018d5d002635940078d6900be18a43168d67009600f46b1405f80a6004c6b2800f1ad2000c02f8d63260a14c403786450096359c82f856d18fe3134237819a8097004c0298d651942329400185ab009501be029800f1ad2004c0018d6b00de15cc2b68d5b1ace190c0e6406f80a635740078d6923fa0a7c0298d5d001e35a400186cf028d017e02980131aca003c6b4800300de15443228963011214e402f8d670ada04f463f406f80a6003c6ae80131aca000c6b5853700be359c9f486ab01ae00d46ad941924a9017e029800300263594321803d8ece4e0c02f8d608027014c04880130422358a009c009011200f42a5853f0122004c26c80530006027c07b403d80120224048801309b2014c6ae806f001e35ac20586d5011a05f401e408d80de014c0488d6b0daa357400480890816023429f80a101b611c42398c0b0786311a06dc0a100de014c0488d6b0daa357431780090112102c0468013059e11bc60683c318b502860378053012235ac36a8d5d0c5e0024044808d0a7e004c00780a1059e2c1c237823b143e30d2050c47108e62b7a046c0090112024400980531aba01bc07480db1ad6023431780a10c86252a050c05301223574037862f0012022420580a10c86269a050c0530122136400180090752028206dc0db01d3014c04880030012022429f801309b235740378d670c5a04246b5854b139603a44e786db1abe0c4407b40e9800600243ab80e901ed042602980911aba01bc6b380030012022439586d5011a059c0a340f782ea041c07d89ee812301bc04880f38542096415393771b510246004938b011101f6238950717621864132904480df003c004808900a635a48cb82111bad017ea188088809700046b0403583160eb2009c009029a0222007c00f045a0e54007863f00a6000ca0a800f00120224116808b00a608446b1813b0026359c31f811117c635ac20586310d56308c582842b07864dec309400f8c7e004c0888053006a012c0018d6700e60bf411080b912c64e0c937940d17c635ac07880a70c621aac64d81db18ea003c5b6404b8c7e012c5f1805f05fa02e44b1938324de115ca06852f01e21fa475281db072e37649598d9480bf06b40c481610a6e18c435583ad13ad012e1108d37009500d604490d1006a017c03980890c7e4d1c00980531946359429c806f0aa251bca8586b1061e0f9422b940d2356022c03e81831626083c6e08225172a28348da84b10d0e2e6a037c053097a358c34c81531abd00d602f8073011218fc9a3801302222f8c04880f701e600d46648539207a01bc6da830f198606d42c180b5061610ac2788ad081e7017c0888013012218fc0448be301ee150c037830f0116070c0798dda81ef014c6b38d651ad614e4079c631075d02465f18073011218fc0888053201e4fdc22b940d0ab20fec94b844b05221324275872901160e2c162893f033a04dc6b5405f8112004c0888053018606b40c4900f27ee14e402f855902c20c3c318811e80bf03cc325804a8027014c32480131faa113c048949526624c44061404ba3ce07fa01fc44f2a0e165c5d88649209a047409540138222014c009805f0096048c04480c3021215142a5803f06560c74193866105fe3324690810d0d720f9c05a840b02ea148201fc6490026012c2378129021208e437b8565009604242a5801308de19240978f3301ee1b4c01f8333064240845fd403f809604242a5801300be048c1f08545011211bc297864904f20d8403982530c2212f47fd803f1bb103de3248013009611bc0948109047203da097c6490026012c08482390a8a152c23785ed025e0acc813412fa97e1832094c337064a0cc419a86670d4252b45fd857f04f1042602f80970096004c02f81230ab20224088919702120212091c0090172154c0d6812303e6083400081fe8097017c00986490222012c00480b9035a048c0f9820d000207fc33987070289012e02f804b045a0e52025c64908ea022402f81290ce61c1c37d842b0df601cc0db804b09e205241f68cc88253022409491971b9904a60448129198232fc6e980730a724a246c684d509a648d43714129a32e022202fc0531ac23294650812f1ac604a4088801300a604bc00180b9011205dc237854b1ad6102c02980030472358c05c80891946329c324822d048203dc6ab86e3214204ec113805f159505de0298003047202e4044812f1ac614fc6518ca70c9201cc116824101ee003c6ab90a10276017c573412f80a6)) (q (ReplayFast.packedGroup 6 0xa097d383000504aea7080028253541c0014127aa22000a092d4f30005048e5d88002823f501c001411da1ae000a08dd0cd00050466a06800282234114001410da5f2000a085d0ab000502c6058800282134b340014103a662000a07dc2c9000503de87c800281eb49bc00140f38fd2000a075c2d3000503a68cf800281b7451400140ad815a000a06bc2d10005034e1668002816f02dc00140398072000a05cc0b9000502ae0558002814f029c00140a98152000a065c1950005028e0518002814b029400140b38166000a022c0450005031e8c880028187001c1318e66817f18bc3158e3a817b451c00140af815e28545048387140d02be50b8a0d1416282428386531b91010e0018043049202a2050c321065a10b204fc0030a0201ac055409b927224cc256893081334604001409183f602443a187370ea230b2048c0910e7e1d2c64f409198521cc4615408d8e5e042a045c19702b204fc7834089800619ec9f18cea80eb0c8c940406785da1284033874b0e86308a033c4a1184a1d4464c405ba292000a02cc91f126606ec49540558a8614dc7a34053a45e000a012c047004a00241168066808f003c07e80250012041c2488046809324dc49582e91245011e00180b3125d00960128009045a05d401ec6651fed00ce70982631c3900960018009045a19940ba80b7020e003c07e849113d9004600880238422008c0128d331e59009600180b921ae000c05c913b25e25032011c0030296000c16890ab1c3602e497889a08023000c0088f470172008c06a8e568047008c7d391171fc5008e00180b901e900460018009002201d470c40178b5a000a008c009029d0036228800e800b096c8b440038022001400681dd00060164007400d801a000c00280090022072400780f90066113c77b820480070044002800d0012005c0458002802f0044002801703ba003400481c9017a462c05081d8802f0044002800d001207249ed80c2802300340048017004a061c00880050046003c083849101fa027c9e68a610006011c31681ea804b4a340078023802200348f38003004a02f488680528023004402a928d001d0046006863f0c8a005c0048505030e09cc01181eb091200f479080110091015631f864500a70034004801700aa014c02d853d09c9016e0f6853f09c90156029802327e2015436a831b050602640694055819602840b2402384e61b540f64017818e4f6c0068009000a003c0838023241e124400b9245031d008e0028491001e00343218009020e031c946800d0a96009400481ed04e603f4530862f03d5005e07f85fc801b008c02d8003001a01548f881590282014c00793e3002d011e0128273008e059200bc073002e09149a181d080ab4f6c00792330466026c9f0402380b6000c0068005092201540448023001e03f48f881b32556098c94f402380b6000c0068025000a124402a808d011247c40d9856d0c5a340c011408da3e2069a044c0050922003402d800300aa47c40e04055826605640a0814d00a6003c07e808900aa19149eb81ea80ab01541184089801e00940448edf021e0ae413e8f6d1719022605793430395016e8f3800d80b6000c002800d03ba098481e8083222e05cc044837d04f5016e002800d03ba190c0d48235001e4f8c102844f293e02fc019400d800a0164007800d00b64c4c001405b80b2003c0d483b1040a4344233849d086e07242c88090801b00140b9800d011a000a006c00500b2003c0d48025001a09ec1308205283a163202cc0fd22be098202ad3cd000d014e0998157224e000a008d3430005001606b805301b600440f5827501d2000c8df816d00b6003c100857300b208c4087827d04be0854a6b8aa1000a034402a40e980a6004406b80db01020ad2008c0d700a6004406d80848023035c02982110006004413981a7237e016c007818104b6016c8df80bf0aa6016488c82b9021e09f408181648023035c02980db0022154c05f91bf02da016c007805922324b4415c810f04fa3db43148b9715420c3c31086d30a064fa45d08743050604fc8a981f8802303a4008817b055a0c3c1c7401181d2072c1a0801081d305c4893800f26f24a9c0bd40db852a03a406d8003240e09cc117829b03964de40bd40db81d2084415085d50532069c0c090d903be130c86c80b501b6077a074c295042207ac13a81c1240e000c15482a70402436405a824d0986036e2e8811880a7035c02980db052a03a42a981270e0e540c2638aea81d3009400183f50545014e01280530005036e012815a81af036c0078211061e035c29c927f049a4344001802503be5044953825126f208fa06dc21121a2000c8e880bd27b62d4c06b927f047a028414140d7a7e208ca061d0d10005028607d91b6813f002495881bc813b03c40ce409180124d5410281a91a1e4c5c0ec408d84c240f40b9408ba1a20722044c15702aa086a02fc66f0cba1252029cd3303d500f602780090395004e29792bc801f003c02f8551007a004c0d680530116022406181070b0d022e00780eb00bf00f402f81fe801f00f40298003001e09fc00981ad02c2022c0ff84bf0daa14cc7b7408b807a003c12c805300060c3c09c827e80bf00f4029805f000501b60c881f6807b014c01e806d1ac6003c6b48d5d011650646ad829b011a01149cf8d6704fa) (ReplayFast.packedGroup 6 0x6ac06480d500360c8c18f80f10222044c2c08479016e06ac215860d2082067408681f902de3db41a6411388de04641878140822311ec05b80c9063e03c41918023061606ac21580d500361604306830f034641040b7819d030605747b680e596ea2dec2858b0e8193008c0d5801b0aa203241f992b7084a0c3c03a813e8193154423a864b016e006c06a81bf0c1a1a1c039858b098e158c35d8323094a02ec1ed40238046035408980e50a0a046a04ec09d033a0ffc1fe8725022201cc0648184823704bc2a8842b003646f4187809d033a0ffc09f411381ca15440fc8027025e154400384d9230a033a072c01b025e039423d80b70ce600ca00dc01b0c1601cc148847b016e11d4092870101aa0f6c08f94912369006e03984c50df60a44097842b08ea1c04308811b01aa044c00d411b8bae46f2089c2910e021bec13584a7004e1bec380826b02261c0437d86ef062a33d4039820909962eea089c6fb02ba11ec03980a5098e13b458e8ffd033d03d6124817281db1afc36e40d5824a06da067ce210aa23862065c0530113000c13680888163049406f8627065a168a020c04100e5022e043842c80db049409393c1014d00de043803680a7042c00f8135030d007e0d5805300da002406a80b101da065c045801f0196066478340cba3e248cc786401f816202e401c81070042029c04980cb050a007c067807281ab01b40d5800901aa396c0018e61007214c409c94511c19035603691e71f56021467385d521b24ac47834089810a000a036c0b90356042c03680d5000501b60d5810b222e01da029c0b9002204ec04f804b8c7e016a023c20f026d000e0198011000500fe72993e31cc1000e05c8157007e000c72693e31cad000e00183db02c100fe0b48003017200fc9f183db201e011c988815c807f02e41ed900f1ca64c443c740038172049400181530096014c25f853109ba1b4c08180f501d6190c0a3803f0646394c3c785570ab5014e08181351c99012e00180b91c9e01140898fd5089e04e472b8e61028a38240ae84c10259000e05c8125026a03ac04493e31cae00fc023815d0236000c9198e088007155c05c80030095011e7308339025900fe32180b9027601cc98c93f7097a3ef429784dd0b8a1b4c0c240338066385c00893e31c3500ce66d801100ee049402380730066113c3248129024615242ce8597090e3844098825b094a00fc191817116f900ce70e8033008e01dc029806d1c22124c70a4047808a01dc70f8103018e3874316814f0b22011a008c22d02d61414008418b9a6601da068c99101a224ba08dc0870846046a021c04302e50626317916c830f05841ed80b9021204ba0c0c1811a75060e0338781000d05f62e6817c830315d43a98747182105f6125836102e505ee238846f094d042608480f30c32011a0bbc1ab016e05dc07f80b7092201343b08a5c82ef14fc29c8e5682eb08440124107807202dc054404d809a041a0b9c04d050105c6026827882df013413e400f88aa003a010c021001d02de05b800e807300e4007406580ca4fda04ec72b01390316062817c811b1b4c046416da2be00d20acc0bf22d105562408072829f02fc82d4145817243a20a1cad91e6104d605c92f08257035c14740938166024a05fc263006902ee022844c816b02641d3814e806f0d64216401380ee00d404780b30026465c71d40138002113c0098077006e000203bc001011e02e401a81031e5d00d604780b9006a02ec0d780bb006a05b404780b901fa055405a80770d5e001c35584bb097214bc29b849b02563cb205dc035029205b201ac16d011e02e40598e1302b2023c05c80b31c26050c71c853901fe1694000811f017604d400386ab006a18a405f8e3d17c601cc18781451f7a3804078859f030648a40e981c4826b023c05c80b31c26050c71c853901fe05b4099804d0aa2041c09a85b1099638020a1c08f017202cc709816d02661a942d78545011e02e40598e1301fe169402680070286150c355810714d905b6947816c806b001c2a1803520961d320b6c08f017202cc0418e1282b305240c64047808a011a086c779033a001a047c1570001011e226820f24e90006922804700023e7c1088f9c808f4f8c02380b3017238d48688f28808f00049f18f9d008e023c9788f28811f4f8c0008f9d24fe4344770810d1c69011e9f180011f3a2d4c003804d1f42528c023855308da041c07e93510d564fa452b4047809a115c23b4001811e000404784d9009a05640238f9e82b313648d280251e59023e004808f248a3e7a047c159016202e404784152232001a0acd3e323ce38d2000d3031e5234446868000811f023c0ac80ed00ed040e227810282d7136401241698172055a085c00f01ae042a0b3c1ab02d206c44d28167126505a64a9892102cf021c80c416581660352066cf6d255101b60668072800701b400140418082000a03ec07d000500fe01f800282c34dcc00141218242000a025c04b0005045e08b8002819b0334001406f80de000a0add36900050196032800281cb039400140c5818a000a0abd0cb0005054e33d8002829f490c001414da82e000a0a5c2d50005051e7228002828b0fec00141418896000a09fc355000504f6a0c800281ab0354001413b8442000a06fc0df0005021e043800282733a940014137a0ca))) (q (q (ReplayFast.packedGroup 6 0x11bc8b58c110e82303a01bc32d063e05ca007c009017200e4006800f006e0164395804304a61562021c00f006e0164033872b0012010c238807d043e0044000840b18110166004809108e60672023c46f0a32048a01bc0370e5610ac0638015016900e605b8008806f00240528107001200dc239803700721cac84e835b001e011c07e8a17011a2852023c037001e03f401c872b213a0d6c00480a500d2011c16f80010012028c030800d0201011e5148a2b0e5a28b201cc72b0a3a140201bc72b213a0d6c1a8800f006e02fc07e8009014a00e45378a27146629b40b1872d0e82286c53880dd14d500e61f88009014a1cac01c8a810e6e2a1401dc03b00e500e600487470e621d0c53d8a29150628e406e8163144100de395909d06b6003c07e8a15141a1d0c509400f8e5605d402c8037247e002405980b701ae003c06380bd197600e4023806a80b3002405c817500b21cac03c850100e101e61ae909c80e301c4004400f8e56002405c800f00b201c602d8471003901b610182ab01f501ae06980ad080200541334059801a1cac004847301721564129805a80ab052c01d80ac807305341ae86a10b26190c4cf865d016100b600680851cb5007600e8c11005a304a00ec01d188e1cfc631401d8e66038a007c35d08590026004829500b10026006801f003a01ac004800d004a0034158872b0ab2027c03c807080130034035801d0e5600e4004855900aa01e4007808f007a2692007c00f00d901e6006909108f5015629e800d00a9015e0068b21009d00f6395830b01950026006800902f200f2004c00901d100e603580570039003e01c8107024e003a02bc05700f21cac04f803d801a03a401e4079801a1cac03c80250ab101e60068491138a268c39f89ba80db0034395806d0ab201c603889ad13561cc44d2407180e227843a589d080e31ccc39f89ce80db003400480e90cca25444a18733129d01ae00e872b26f6021c215808b1a720f041ae835b00d605d400684910e561564068828a80d70034012800d01160d6c1ae82c50ab22664335904d0511003e006872b0ab24e94394861b0cb611f4007806680cb003409980e080bf0034332400f801e1ad200ec05f003a262202fc72b013e094c23d80730c36148c055401d8e2a017c4c0801d0e76190c4c1405f80be260c236897c80bf1cbc39a873d130e26149db897a80b3026400a811c80af0ecc090811c8013003400480c4808f01140be9079170100c61928331085900b63988c0a803b26044c487370e7e1cc44c2897b0426261a006c01d021600c4006401d80a6042c04b81650065003600e90d10019007600680530037062c08540178086016a006c21100a6042c00d80b3006603fc006804d003a0c3c01685390e92005a00ec30f00a6042c0268211003602cc01980ff001a007401685390e9a1d2409e805b0086154437f8a6f0a06017c8fd8a69022a17cc0818e528087140401bc3f901b500b69f88e08803b4914085401b80a6042c026806b00ae0034016823b003624a41e3869116a61c2a00dc02d123e015c029801b06f20e44495842b01de46e200dc02d003a015c085808f001a00dc00d82b703f2065c027862f0a6e1d3200dc0430b4a00dc085808f078224ac496801b127217742f180488037042c0478053001a006c3a78f59254e069200dc92d0036042a021c03700a64ecc49c8043078224ac0238f570ea21d3c3a64047821602fc491816f044624d42d9892d0037006c49b404383f21aac79c403780a6042ca3686ff02da3ce2016c01d123e015c029810b12761a940218929073e00b42a8946d08ee13fc281811907b6132c02380a7017601d4908809a805b014c085809f127a00b44958037085500b634d82f302160cf41ef92c70f7200b403c40438d4a24ec00e891f00ae014c26c8b5300860de41cc842b1255010e04f923f127a24e439686bf0cf207e437083b90fde24ac83e8349258d007600e8933125e139c039403786f2023c01b808b06ba0ee41e08923127224a449d80bf04b6526a00ec053003a18cc48f80570a5e06ec23d805902ce03bc045836728d601d200ec05700a6042c3958551237251b423b893300b2046407780870ec602a405384ff06ce02743c4893d099624c40d1828700ea141c0388f850086007405740578216023c029800d012a015c03289250baa000c0ba86330aa224cc29c8bab009d0196085808f012a0194065405780ae01ae07e810a80cb03fc0854057924a03ac1bc80950216023c029805705ca0b8c16b89371256249c036826d00d60194045406b811e0b8c49582e504b602fc035406d926e042c047825b017e03ac1bc8053006601944d8806b86ba0d4449c892901b20692032c55128da107c3b98477023201b404d405780ae042a011c1490285006e084864307b5003631f8c1d0422006c06a80c9021a003435b86870c190036006847b016e008c0d580c908560354013801b00ce019433980c280cb003423a80d508f602dc08c80c90036008c0d5842b00ce0574086830b00ca02b42808cba80cb01ac032409da11a083c27d4065814a03d4072400d821a008c064830b035610ac06a801b0bde1364849809d022211bc04f80ed001a0192076c0431352269c4d689ab12d219e40768dc482230c2c0d5842b08f202dc0268479016e03fc523410d8046) (ReplayFast.packedGroup 5 0x26006802702b602cc0478025032e013c004864d293e4a9c02e4009832e023c0b7810f1eda169a003c00d001e0c2c003801100120094006800102a100460068001001e06ac07c802509221564026815d0a722972003c00f0616479c09e8001001a001c81e8f82801f003400f800d0216006c01980b3004a0102004c0b700424552000c72b00120054018808100020c2c05b803d00ed0006009800d001e1cac00a870f0002192400880168003003400080150062002405c80191e920dcc7e24001801a004400a872b001e1c3c00480b70002055400e4011802200340158031002a052401b841700f500ae0158629002a045c0394013801a00c400480b7001e1cac00a870f002602e403f402b801a00c400480b7001e1cac00a870f002600bc0068037001e0054395870f001202e400c803101020144324802a806f0034007872b002a1c843874019801a1694007872b002a153c00480b7017202fc01a842b047618c4845870d0d0a006401b847102f6307c5bc84f521461874039804500a9006600680150e56003c00480b7006a00c405c80810da60c2c2038011009e015c79a84bf0032138201bc0150e56002405b80350c6202e42158c0d001a0054395800f0c7e1c3a018c00d001202e405b80b3006600b60ba8176803300340824015827a005402580150032190c02d4019801a1cac0078e97003200b400480b9007205bc7b68031006e0f2c5508a9b08163f1a01bc00f0062003400a8019001e0024395812b00b61b241db847302be15e200ac0d7002900b601c8001005a040c00e403187820eac09540158e56003c0398055002a01ba016c009016600e40008035020601447da91eb1c750066018800f005a0ed400480b301721cac03780d700b6006400a805500c900c6006800f0e56002405c80b3007211c431f8643018205bca0180bf16f900b600480b3017204ac1b7805e803b003401a80131f51003e00780b90011003e395801d00620284215800f06b20b14073803900da05c200ec03b001202cc05b801d006e003c12b802d2046394a01bc009016e00b400080370816018200ec009016e00b40008037081600742a08062807700748cb8037801202dc0168001016602e4044401d801a002405b802d0172003c12b801d20463cfa016c009016e003c3958045005a01640a580f1008e01f4033402d82fa413c094401d801202dc007872b0002102c00e8043209e003400480b70002102c00e8061016606040c4802d052a03dc673401d801202dc092800f0e5611cc238801d181630443518743181e0d842ef80f5006e00ec06f40618c7e003c3958043213e0612021c00900ce)) (q (ReplayFast.packedGroup 3 0x323405980cf1cba382c0bb400f80a6003c0138032801f45a400680bf004e3962005c08121a2032c03b40058016020c002400b80a600140118084800b059471e8003001e002c0028e2e801f00340038e5b0006398429a817701fe00fc079817f0389002e006815b0006396c1168608801300340164007801a0094006800f021612440038009001a06ac02680ff02ee24ba004d0d1001d001e006800f0216001c0d580b3004a023c202815b01d6002415893430126002c09380a700ea314c0b880cd001a042c059800f011e1014075815b004a001c004934303560ac4049800b014e01d40b8812718a6100c32680ff0091) (q (ReplayFast.packedGroup 2 0x160299245000a040c00940058206059492290d100290006002800b004e003c00080ff0a7e001c8b1817f005200240534007800e0712006c00d1f5100560068e4c8027003479f4011801a3962000c001001f009c0014001a34a003402980011c9a3cfc05980ff009a1d6a000c053001e00040068fd5089e) (ReplayFast.packedGroup 1 0x1ae041c0028001251a01da000c0070002445c0b28002800f4a34002c165000a001c00881590005001e0038005006a0032003d1170001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31460 : (runProg 6 (evenMask 217) (s31460,get4 s31460 0) p31460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h74 h85 h88 h98 h102 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u104 (R u101 Z1987 101) 104) 119)
  have u40 := (R u104 Z2011 104)
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s31460 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3992 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z859 65),Z4932,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1603,Z5688,Z1603,Z1603⟩,⟨(R (R Z2778 u38 38) u182 182),(R Z6920 u88 88),(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨Z247,Z4348,Z247,Z247⟩,⟨(R Z1040 u88 88),Z5054,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u121 Z2093 121),Z5840,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),(R Z7070 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z596,Z4676,Z596,Z596⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨(R Z2380 u102 102),Z6150,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3201,Z7369,Z3201,Z3201⟩⟩,⟨⟨Z726,(R Z4806 u8 8),Z726,Z726⟩,⟨Z1504,(R Z5377 u36 36),Z1504,Z1504⟩,⟨Z2582,Z6747,Z2582,Z2582⟩,⟨Z3316,Z7554,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4076,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z921,Z4963,Z921,Z921⟩,⟨Z1648,Z5743,Z1648,Z1648⟩,⟨(R u119 (R Z2854 u117 117) 119),Z6945,(R u119 (R Z2854 u117 117) 119),(R u119 (R Z2854 u117 117) 119)⟩⟩,⟨⟨(R Z326 u135 135),Z4456,(R Z326 u135 135),(R Z326 u135 135)⟩,⟨Z1111,Z5082,Z1111,Z1111⟩,⟨Z2211,Z5953,Z2211,Z2211⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7114 u88 88),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z651,(R Z4734 u8 8),Z651,Z651⟩,⟨(R u91 Z1380 91),Z5221,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2421,Z6388,Z2421,Z2421⟩,⟨(R u119 Z3246 119),Z7407,(R u119 Z3246 119),(R u119 Z3246 119)⟩⟩,⟨⟨Z772,(R (R Z4849 u8 8) u36 36),Z772,Z772⟩,⟨Z1520,Z5405,Z1520,Z1520⟩,⟨(R u119 Z2639 119),Z6788,(R u119 Z2639 119),(R u119 Z2639 119)⟩,⟨Z3566,(R Z7656 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4164,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z945 27),Z4997,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1800,(R Z5767 u36 36),Z1800,Z1800⟩,⟨(R u119 Z2890 119),Z6983,(R u119 Z2890 119),(R u119 Z2890 119)⟩⟩,⟨⟨(R u104 Z397 104),Z4540,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1148,Z5120,Z1148,Z1148⟩,⟨(R u37 Z2285 37),Z6008,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3112 57),Z7167,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4753 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1397 27),(R Z5282 u42 42),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2451,Z6531,Z2451,Z2451⟩,⟨Z3275,Z7457,Z3275,Z3275⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R Z4873 u8 8) u42 42),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1541,(R (R Z5464 u36 36) u42 42),Z1541,Z1541⟩,⟨Z2674,(R Z6828 u88 88),Z2674,Z2674⟩,⟨Z3620,Z7704,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z179,Z4272,Z179,Z179⟩,⟨Z1007,(R Z5025 u42 42),Z1007,Z1007⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R Z5787 u36 36),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨(R u121 Z2934 121),Z7028,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4608 u42 42),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1210,(R Z5153 u36 36),Z1210,Z1210⟩,⟨(R (R Z2353 u38 38) u174 174),Z6068,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨Z3181,(R Z7334 u88 88),Z3181,Z3181⟩⟩,⟨⟨Z700,(R Z4782 u8 8),Z700,Z700⟩,⟨(R u91 Z1429 91),Z5348,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2503 57),Z6722,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3297,(R Z7507 u88 88),Z3297,Z3297⟩⟩,⟨⟨Z816,(R Z4903 u8 8),Z816,Z816⟩,⟨(R u27 Z1564 27),Z5579,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2692,Z6878,Z2692,Z2692⟩,⟨Z3861,Z7833,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R Z4008 u8 8),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4940,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1622,(R Z5709 u36 36),Z1622,Z1622⟩,⟨Z2794,Z6927,Z2794,Z2794⟩⟩,⟨⟨Z284,Z4380,Z284,Z284⟩,⟨(R u85 Z1073 85),Z5061,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u121 Z2106 121),Z5850,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),Z7078,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4692,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1348,Z5190,Z1348,Z1348⟩,⟨Z2389,Z6274,Z2389,Z2389⟩,⟨Z3205,Z7387,Z3205,Z3205⟩⟩,⟨⟨Z739,(R Z4812 u8 8),Z739,Z739⟩,⟨Z1508,(R Z5382 u42 42),Z1508,Z1508⟩,⟨(R Z2590 u98 98),Z6768,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3460,Z7560,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,⟨Z925,Z4976,Z925,Z925⟩,⟨Z1655,Z5750,Z1655,Z1655⟩,⟨Z2859,Z6953,Z2859,Z2859⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z4472,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1115,Z5086,Z1115,Z1115⟩,⟨(R Z2221 u108 108),Z5957,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3052,Z7122,Z3052,Z3052⟩⟩,⟨⟨(R Z665 u69 69),(R Z4738 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1384 91),Z5244,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2430 u103 103),(R Z6450 u88 88),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3260,(R Z7425 u88 88),Z3260,Z3260⟩⟩,⟨⟨Z776,(R Z4856 u8 8),Z776,Z776⟩,⟨Z1529,Z5412,Z1529,Z1529⟩,⟨Z2649,(R Z6794 u88 88),Z2649,Z2649⟩,⟨Z3575,(R Z7674 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4180,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z967 91),(R Z5003 u42 42),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1813 u103 103),(R Z5773 u36 36),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u104 Z2897 104),Z6989,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4556 u36 36) u42 42),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1186 85),Z5136,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z2310 101),Z6026,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3138 121),Z7296,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4761 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1401 27),Z5304,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2465,Z6658,Z2465,Z2465⟩,⟨Z3279,Z7475,Z3279,Z3279⟩⟩,⟨⟨Z804,(R Z4882 u8 8),Z804,Z804⟩,⟨Z1545,(R Z5478 u42 42),Z1545,Z1545⟩,⟨Z2680,Z6836,Z2680,Z2680⟩,⟨Z3784,Z7722,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z185,Z4292,Z185,Z185⟩,⟨Z1014,Z5036,Z1014,Z1014⟩,⟨(R u37 Z1971 37),(R Z5793 u42 42),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2939 121),Z7035,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4628,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1219,(R Z5161 u42 42),Z1219,Z1219⟩,⟨Z2358,Z6083,Z2358,Z2358⟩,⟨Z3186,(R Z7340 u88 88),Z3186,Z3186⟩⟩,⟨⟨Z707,(R Z4788 u8 8),Z707,Z707⟩,⟨Z1470,Z5356,Z1470,Z1470⟩,⟨(R Z2537 u117 117),Z6728,(R Z2537 u117 117),(R Z2537 u117 117)⟩,⟨Z3302,Z7513,Z3302,Z3302⟩⟩,⟨⟨Z820,Z4909,Z820,Z820⟩,⟨(R u27 Z1571 27),Z5595,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2696,Z6886,Z2696,Z2696⟩,⟨Z3874,Z7839,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4024 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4947,Z898,Z898⟩,⟨Z1629,(R Z5715 u36 36),Z1629,Z1629⟩,⟨(R (R Z2802 u102 102) u117 117),Z6932,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z4416,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5067,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5854,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2979 121),Z7084,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z618,Z4708,Z618,Z618⟩,⟨(R Z1356 u74 74),(R Z5199 u42 42),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2404 u175 175),(R Z6303 u88 88),(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨Z3209,Z7392,Z3209,Z3209⟩⟩,⟨⟨Z752,(R (R Z4829 u8 8) u42 42),Z752,Z752⟩,⟨Z1512,(R Z5387 u42 42),Z1512,Z1512⟩,⟨Z2594,Z6775,Z2594,Z2594⟩,⟨Z3508,(R Z7634 u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,Z4983,Z929,Z929⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5754 u36 36) u42 42),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2877,Z6958,Z2877,Z2877⟩⟩,⟨⟨Z381,Z4504,Z381,Z381⟩,⟨(R u85 Z1129 85),Z5096,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u44 Z2233 44),Z5972,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3091,Z7139,Z3091,Z3091⟩⟩,⟨⟨(R Z670 u69 69),(R Z4743 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1389 91),Z5266,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2436 44),(R Z6478 u88 88),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3267,(R Z7431 u88 88),Z3267,Z3267⟩⟩,⟨⟨Z781,(R (R Z4861 u8 8) u36 36),Z781,Z781⟩,⟨Z1533,Z5432,Z1533,Z1533⟩,⟨Z2656,Z6802,Z2656,Z2656⟩,⟨Z3589,(R Z7679 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4212,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z979 91),(R Z5014 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 Z1851 104),(R Z5778 u36 36),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z2920 57),Z7005,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4572 u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5141,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u101 Z2317 101),Z6031,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3155 u117 117),Z7304,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z686,(R Z4767 u8 8),Z686,Z686⟩,⟨(R u91 Z1421 91),Z5321,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u104 Z2475 104),Z6698,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3283,Z7480,Z3283,Z3283⟩⟩,⟨⟨Z808,(R Z4888 u8 8),Z808,Z808⟩,⟨Z1550,Z5516,Z1550,Z1550⟩,⟨Z2684,Z6855,Z2684,Z2684⟩,⟨Z3828,Z7727,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z189,Z4308,Z189,Z189⟩,⟨Z1029,Z5041,Z1029,Z1029⟩,⟨(R u104 Z2056 104),(R Z5803 u42 42),(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u121 Z2943 121),Z7057,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4644,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1227 u8 8) u152 152),Z5174,(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,⟨Z2365,Z6090,Z2365,Z2365⟩,⟨Z3193,Z7348,Z3193,Z3193⟩⟩,⟨⟨Z717,(R Z4794 u8 8),Z717,Z717⟩,⟨(R u85 Z1482 85),Z5360,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u34 Z2557 34),Z6734,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3306,Z7519,Z3306,Z3306⟩⟩,⟨⟨Z824,Z4916,Z824,Z824⟩,⟨(R u91 Z1585 91),(R Z5623 u42 42),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2762,Z6892,Z2762,Z2762⟩,⟨Z3880,Z7847,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4040 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,(R Z4957 u42 42),Z911,Z911⟩,⟨Z1635,Z5735,Z1635,Z1635⟩,⟨(R u119 Z2839 119),Z6940,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z300,(R Z4436 u42 42),Z300,Z300⟩,⟨Z1107,Z5075,Z1107,Z1107⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5869,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7092,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z643 u141 141),Z4724,(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u27 Z1371 27),Z5204,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2414,Z6348,Z2414,Z2414⟩,⟨(R Z3233 u55 55),Z7400,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z759,(R Z4842 u8 8),Z759,Z759⟩,⟨Z1516,Z5398,Z1516,Z1516⟩,⟨(R u119 Z2626 119),(R Z6781 u88 88),(R u119 Z2626 119),(R u119 Z2626 119)⟩,⟨Z3536,(R Z7640 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z933,Z4988,Z933,Z933⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R Z5760 u36 36) u42 42),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨(R Z2885 u40 40),(R Z6977 u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u104 Z388 104),Z4524,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1139,Z5111,Z1139,Z1139⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R Z5983 u88 88),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R Z3101 u108 108),Z7162,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z674,(R Z4748 u8 8),Z674,Z674⟩,⟨(R u91 Z1393 91),(R Z5273 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2442 44),Z6518,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3271,Z7440,Z3271,Z3271⟩⟩,⟨⟨Z789,(R (R Z4868 u8 8) u42 42),Z789,Z789⟩,⟨Z1537,Z5443,Z1537,Z1537⟩,⟨Z2665,(R Z6820 u88 88),Z2665,Z2665⟩,⟨Z3614,(R Z7686 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z173,Z4244,Z173,Z173⟩,⟨Z996,(R Z5020 u36 36),Z996,Z996⟩,⟨(R u37 Z1879 37),(R Z5783 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2930 121),Z7023,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R Z4588 u36 36),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨Z1203,Z5147,Z1203,Z1203⟩,⟨Z2329,Z6042,Z2329,Z2329⟩,⟨Z3174,Z7315,Z3174,Z3174⟩⟩,⟨⟨(R u10 Z690 10),(R Z4777 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1425 91),Z5341,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2484 u108 108),Z6716,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3293,Z7487,Z3293,Z3293⟩⟩,⟨⟨Z812,(R Z4899 u8 8),Z812,Z812⟩,⟨(R u27 Z1554 27),(R Z5550 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2688,Z6873,Z2688,Z2688⟩,⟨Z3841,Z7786,Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z193,Z4328,Z193,Z193⟩,⟨(R Z1036 u88 88),Z5049,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R (R Z2060 u102 102) u103 103) 104),Z5819,(R u104 (R (R Z2060 u102 102) u103 103) 104),(R u104 (R (R Z2060 u102 102) u103 103) 104)⟩,⟨(R u57 Z2947 57),Z7064,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z576 10),Z4660,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5178,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2374,Z6110,Z2374,Z2374⟩,⟨Z3197,Z7364,Z3197,Z3197⟩⟩,⟨⟨Z721,(R Z4800 u8 8),Z721,Z721⟩,⟨Z1500,Z5369,Z1500,Z1500⟩,⟨Z2571,Z6742,Z2571,Z2571⟩,⟨Z3312,Z7536,Z3312,Z3312⟩⟩,⟨⟨Z828,Z4925,Z828,Z828⟩,⟨(R u91 Z1592 91),(R Z5671 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2771,Z6898,Z2771,Z2771⟩,(R Z3976 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3996 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4934,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1606,Z5695,Z1606,Z1606⟩,⟨(R (R Z2779 u38 38) u182 182),Z6921,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z4356,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R Z1041 u88 88),Z5055,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u121 Z2096 121),Z5847,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2955 57),Z7071,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z608,Z4680,Z608,Z608⟩,⟨(R u10 Z1324 10),Z5185,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R Z2381 u102 102),Z6234,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3202,Z7383,Z3202,Z3202⟩⟩,⟨⟨Z728,(R Z4809 u8 8),Z728,Z728⟩,⟨Z1505,(R Z5378 u36 36),Z1505,Z1505⟩,⟨Z2585,Z6764,Z2585,Z2585⟩,⟨Z3339,Z7556,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4080,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,Z4964,Z922,Z922⟩,⟨Z1651,Z5747,Z1651,Z1651⟩,⟨(R u119 (R (R Z2855 u103 103) u117 117) 119),(R Z6947 u88 88),(R u119 (R (R Z2855 u103 103) u117 117) 119),(R u119 (R (R Z2855 u103 103) u117 117) 119)⟩⟩,⟨⟨Z331,Z4460,Z331,Z331⟩,⟨Z1112,Z5083,Z1112,Z1112⟩,⟨(R Z2217 u108 108),Z5954,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7115 u88 88),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z654,(R Z4735 u8 8),Z654,Z654⟩,⟨(R u91 Z1381 91),Z5235,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2424,Z6390,Z2424,Z2424⟩,⟨(R u119 Z3251 119),Z7408,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z773,(R (R Z4850 u8 8) u42 42),Z773,Z773⟩,⟨(R Z1526 u158 158),Z5407,(R Z1526 u158 158),(R Z1526 u158 158)⟩,⟨Z2644,Z6789,Z2644,Z2644⟩,⟨Z3568,(R Z7657 u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4168,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z951 27),Z4999,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1801,(R Z5770 u36 36),Z1801,Z1801⟩,⟨(R u119 (R u104 Z2891 104) 119),Z6986,(R u119 (R u104 Z2891 104) 119),(R u119 (R u104 Z2891 104) 119)⟩⟩,⟨⟨(R Z400 u88 88),Z4544,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1156,Z5122,Z1156,Z1156⟩,⟨(R u37 Z2291 37),Z6014,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3118 57),Z7171,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z679,(R Z4757 u8 8),Z679,Z679⟩,⟨(R u27 Z1398 27),Z5293,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2454 44),Z6598,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3276,Z7458,Z3276,Z3276⟩⟩,⟨⟨(R (R Z801 u8 8) u144 144),(R (R Z4874 u8 8) u42 42),(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨Z1542,(R Z5472 u36 36),Z1542,Z1542⟩,⟨Z2675,Z6833,Z2675,Z2675⟩,⟨Z3763,Z7718,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z181,(R Z4276 u36 36),Z181,Z181⟩,⟨Z1008,(R Z5026 u42 42),Z1008,Z1008⟩,⟨(R u101 Z1898 101),(R Z5788 u36 36),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2935 121),Z7030,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4612 u42 42),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1212,(R Z5154 u36 36),Z1212,Z1212⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6080,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨Z3182,(R Z7337 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z701,(R Z4783 u8 8),Z701,Z701⟩,⟨(R u91 Z1430 91),Z5349,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2516 121),Z6725,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3299,(R Z7508 u88 88),Z3299,Z3299⟩⟩,⟨⟨Z817,Z4904,Z817,Z817⟩,⟨(R u27 Z1565 27),Z5587,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2693,Z6880,Z2693,Z2693⟩,⟨Z3862,Z7834,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4012 u8 8) u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4944,Z883,Z883⟩,⟨Z1626,(R Z5710 u36 36),Z1626,Z1626⟩,⟨Z2797,Z6928,Z2797,Z2797⟩⟩,⟨⟨Z285,(R Z4384 u36 36),Z285,Z285⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5062,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2109 121),Z5851,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2976 121),Z7079,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4696,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1351,Z5191,Z1351,Z1351⟩,⟨Z2392,Z6276,Z2392,Z2392⟩,⟨Z3206,Z7388,Z3206,Z3206⟩⟩,⟨⟨Z742,(R Z4815 u8 8),Z742,Z742⟩,⟨Z1509,(R Z5383 u42 42),Z1509,Z1509⟩,⟨(R Z2591 u98 98),Z6770,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3463,Z7561,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4096,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,Z4977,Z926,Z926⟩,⟨(R Z1656 u88 88),Z5751,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2870,Z6954,Z2870,Z2870⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4476 u36 36),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u85 Z1126 85),Z5089,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2222,Z5958,Z2222,Z2222⟩,⟨(R u44 Z3069 44),Z7123,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4740 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1385 91),Z5245,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2432 u103 103),(R Z6458 u88 88),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3264,(R Z7428 u88 88),Z3264,Z3264⟩⟩,⟨⟨Z777,(R Z4857 u8 8),Z777,Z777⟩,⟨Z1530,Z5413,Z1530,Z1530⟩,⟨Z2651,Z6795,Z2651,Z2651⟩,⟨Z3577,(R Z7675 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z139,Z4184,Z139,Z139⟩,⟨(R u91 Z971 91),Z5005,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1814 u103 103),(R Z5774 u36 36),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u104 Z2899 104),Z6991,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4560 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R Z5138 u36 36),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u101 Z2311 101),Z6028,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3143 121),Z7298,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4764 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1402 27),Z5305,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 Z2469 104),Z6660,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3280,Z7476,Z3280,Z3280⟩⟩,⟨⟨Z805,(R Z4885 u8 8),Z805,Z805⟩,⟨Z1546,Z5481,Z1546,Z1546⟩,⟨Z2681,Z6838,Z2681,Z2681⟩,⟨Z3786,Z7723,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z186,Z4296,Z186,Z186⟩,⟨Z1018,Z5038,Z1018,Z1018⟩,⟨(R u37 Z1973 37),(R Z5798 u42 42),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),Z7053,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4632,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1222 u8 8) u152 152),(R Z5163 u42 42),(R (R Z1222 u8 8) u152 152),(R (R Z1222 u8 8) u152 152)⟩,⟨Z2359,Z6084,Z2359,Z2359⟩,⟨Z3187,(R Z7342 u88 88),Z3187,Z3187⟩⟩,⟨⟨Z711,(R (R Z4789 u8 8) u36 36),Z711,Z711⟩,⟨(R Z1472 u21 21),Z5357,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2541,Z6730,Z2541,Z2541⟩,⟨Z3303,Z7516,Z3303,Z3303⟩⟩,⟨⟨Z821,Z4910,Z821,Z821⟩,⟨(R u27 Z1572 27),(R Z5599 u42 42),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2698,Z6887,Z2698,Z2698⟩,⟨Z3875,Z7841,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z901,Z4949,Z901,Z901⟩,⟨Z1630,(R Z5716 u36 36),Z1630,Z1630⟩,⟨(R (R Z2803 u102 102) u117 117),(R Z6934 u88 88),(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z4424,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5070,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5857,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2980 121),Z7089,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,Z4712,Z621,Z621⟩,⟨(R Z1357 u74 74),Z5201,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2406 u175 175),Z6308,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨Z3210,Z7394,Z3210,Z3210⟩⟩,⟨⟨Z754,(R Z4836 u8 8),Z754,Z754⟩,⟨Z1513,(R Z5388 u42 42),Z1513,Z1513⟩,⟨(R Z2616 u55 55),Z6776,(R Z2616 u55 55),(R Z2616 u55 55)⟩,⟨Z3509,(R Z7637 u88 88),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4112,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z930,Z4984,Z930,Z930⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5755 u36 36) u42 42),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2880 u40 40) u55 55),(R Z6971 u88 88),(R (R Z2880 u40 40) u55 55),(R (R Z2880 u40 40) u55 55)⟩⟩,⟨⟨(R u104 Z383 104),Z4512,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u85 Z1130 85),Z5098,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u44 Z2242 44),Z5974,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3096,Z7158,Z3096,Z3096⟩⟩,⟨⟨Z671,(R Z4744 u8 8),Z671,Z671⟩,⟨(R u91 Z1390 91),Z5267,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,(R Z6482 u88 88),Z2438,Z2438⟩,⟨Z3268,(R Z7433 u88 88),Z3268,Z3268⟩⟩,⟨⟨Z783,(R (R Z4865 u8 8) u36 36),Z783,Z783⟩,⟨Z1534,Z5437,Z1534,Z1534⟩,⟨Z2658,Z6803,Z2658,Z2658⟩,⟨Z3593,(R Z7681 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R Z4216 u36 36),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z980 91),(R Z5015 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1854,(R Z5779 u36 36),Z1854,Z1854⟩,⟨(R u57 Z2923 57),Z7006,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R Z4576 u36 36),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u119 Z1193 119),Z5144,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u101 Z2320 101),Z6032,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,Z7306,Z3158,Z3158⟩⟩,⟨⟨Z687,(R Z4773 u8 8),Z687,Z687⟩,⟨(R u91 Z1422 91),Z5325,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u104 Z2476 104),Z6700,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3284,Z7482,Z3284,Z3284⟩⟩,⟨⟨Z809,(R Z4890 u8 8),Z809,Z809⟩,⟨Z1551,Z5525,Z1551,Z1551⟩,⟨Z2685,Z6869,Z2685,Z2685⟩,⟨Z3829,Z7729,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z190,Z4312,Z190,Z190⟩,⟨Z1030,Z5042,Z1030,Z1030⟩,⟨(R u104 Z2057 104),(R Z5805 u42 42),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2944 121),Z7059,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4648,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5175,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2367,Z6098,Z2367,Z2367⟩,⟨Z3194,Z7349,Z3194,Z3194⟩⟩,⟨⟨(R Z718 u74 74),(R Z4795 u8 8),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1483,(R Z5363 u36 36),Z1483,Z1483⟩,⟨(R u34 Z2560 34),(R Z6736 u88 88),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3308,Z7521,Z3308,Z3308⟩⟩,⟨⟨Z825,Z4919,Z825,Z825⟩,⟨(R u91 Z1586 91),Z5644,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2764,Z6895,Z2764,Z2764⟩,⟨Z3881,Z7850,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4044 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z914,Z4959,Z914,Z914⟩,⟨Z1636,Z5736,Z1636,Z1636⟩,⟨(R u119 Z2841 119),Z6941,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),Z4444,(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨Z1108,Z5077,Z1108,Z1108⟩,⟨Z2170,Z5870,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7107 u88 88),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z644 u141 141),Z4728,(R Z644 u141 141),(R Z644 u141 141)⟩,⟨(R u27 Z1377 27),Z5205,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2415,(R Z6354 u88 88),Z2415,Z2415⟩,⟨Z3234,Z7402,Z3234,Z3234⟩⟩,⟨⟨Z765,(R Z4843 u8 8),Z765,Z765⟩,⟨Z1517,Z5400,Z1517,Z1517⟩,⟨(R u119 Z2627 119),Z6782,(R u119 Z2627 119),(R u119 Z2627 119)⟩,⟨Z3539,(R Z7642 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4152 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z934,Z4994,Z934,Z934⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),(R Z5761 u36 36),(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R u119 Z2886 119),(R Z6978 u88 88),(R u119 Z2886 119),(R u119 Z2886 119)⟩⟩,⟨⟨Z390,Z4528,Z390,Z390⟩,⟨Z1140,Z5115,Z1140,Z1140⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z5986,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R Z3102 u108 108),Z7163,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z675,(R Z4749 u8 8),Z675,Z675⟩,⟨Z1394,(R Z5274 u36 36),Z1394,Z1394⟩,⟨Z2445,Z6522,Z2445,Z2445⟩,⟨Z3272,Z7441,Z3272,Z3272⟩⟩,⟨⟨Z793,(R (R Z4869 u8 8) u42 42),Z793,Z793⟩,⟨Z1538,Z5458,Z1538,Z1538⟩,⟨(R (R Z2668 u36 36) u180 180),(R Z6823 u88 88),(R (R Z2668 u36 36) u180 180),(R (R Z2668 u36 36) u180 180)⟩,⟨Z3615,Z7699,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z175,Z4252,Z175,Z175⟩,⟨Z1001,(R Z5021 u42 42),Z1001,Z1001⟩,⟨(R u37 Z1880 37),(R Z5784 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2931 121),Z7024,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z512,(R Z4592 u42 42),Z512,Z512⟩,⟨Z1205,(R (R Z5148 u36 36) u42 42),Z1205,Z1205⟩,⟨Z2345,Z6044,Z2345,Z2345⟩,⟨Z3178,Z7316,Z3178,Z3178⟩⟩,⟨⟨Z691,(R Z4778 u8 8),Z691,Z691⟩,⟨(R u91 Z1426 91),(R Z5343 u42 42),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2488,Z6717,Z2488,Z2488⟩,⟨Z3294,(R Z7501 u88 88),Z3294,Z3294⟩⟩,⟨⟨Z813,(R Z4900 u8 8),Z813,Z813⟩,⟨(R u27 Z1558 27),Z5567,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2689,Z6874,Z2689,Z2689⟩,⟨Z3858,Z7790,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4332 u36 36),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1037 u88 88),Z5051,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R (R Z2061 u102 102) u103 103) 104),Z5820,(R u104 (R (R Z2061 u102 102) u103 103) 104),(R u104 (R (R Z2061 u102 102) u103 103) 104)⟩,⟨(R u57 Z2948 57),Z7065,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4664,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5179,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2376 u102 102),Z6112,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3198,Z7365,Z3198,Z3198⟩⟩,⟨⟨(R Z722 u74 74),(R Z4802 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1501,Z5372,Z1501,Z1501⟩,⟨Z2574,Z6743,Z2574,Z2574⟩,⟨Z3313,Z7538,Z3313,Z3313⟩⟩,⟨⟨Z829,(R Z4927 u36 36),Z829,Z829⟩,⟨(R u91 Z1596 91),(R Z5674 u42 42),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2774 u38 38) u182 182),Z6900,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩,(R Z3980 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4000 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z866 65),Z4935,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1620,Z5699,Z1620,Z1620⟩,⟨Z2790,Z6923,Z2790,Z2790⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z4364,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u85 Z1069 85),Z5056,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2100 121),Z5848,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2973 121),Z7073,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4684,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1329,Z5187,Z1329,Z1329⟩,⟨Z2382,Z6236,Z2382,Z2382⟩,⟨Z3203,Z7384,Z3203,Z3203⟩⟩,⟨⟨Z733,(R Z4810 u8 8),Z733,Z733⟩,⟨Z1506,(R Z5379 u36 36),Z1506,Z1506⟩,⟨(R Z2588 u98 98),Z6765,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3341,Z7557,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4084 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z923,Z4967,Z923,Z923⟩,⟨(R Z1653 u88 88),Z5748,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u119 (R (R Z2856 u103 103) u117 117) 119),Z6948,(R u119 (R (R Z2856 u103 103) u117 117) 119),(R u119 (R (R Z2856 u103 103) u117 117) 119)⟩⟩,⟨⟨Z334,Z4464,Z334,Z334⟩,⟨Z1113,Z5084,Z1113,Z1113⟩,⟨(R Z2219 u108 108),Z5955,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7117 u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z660,(R Z4736 u8 8),Z660,Z660⟩,⟨(R u91 Z1382 91),Z5240,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2427,Z6398,Z2427,Z2427⟩,⟨(R u119 Z3252 119),Z7410,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z774,(R Z4852 u8 8),Z774,Z774⟩,⟨Z1527,Z5408,Z1527,Z1527⟩,⟨Z2647,Z6790,Z2647,Z2647⟩,⟨Z3570,(R Z7659 u88 88),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4172,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z954 27),Z5000,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,(R Z5771 u36 36),Z1811,Z1811⟩,⟨(R u119 (R u104 Z2893 104) 119),Z6987,(R u119 (R u104 Z2893 104) 119),(R u119 (R u104 Z2893 104) 119)⟩⟩,⟨⟨Z406,Z4548,Z406,Z406⟩,⟨(R Z1169 u21 21),Z5125,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z2304 101),Z6016,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3132 121),Z7293,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z680,(R (R Z4758 u8 8) u36 36),Z680,Z680⟩,⟨(R u27 Z1399 27),Z5294,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u104 Z2463 104),Z6600,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3277,Z7460,Z3277,Z3277⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R (R Z4875 u8 8) u42 42),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨Z1543,(R Z5474 u42 42),Z1543,Z1543⟩,⟨Z2676,Z6834,Z2676,Z2676⟩,⟨Z3776,Z7719,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z182,(R Z4280 u42 42),Z182,Z182⟩,⟨Z1011,(R Z5027 u42 42),Z1011,Z1011⟩,⟨(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117),(R Z5789 u42 42),(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117),(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117)⟩,⟨(R u121 Z2937 121),Z7031,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4616 u42 42),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1214,(R Z5156 u36 36),Z1214,Z1214⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6081,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨Z3183,(R Z7338 u88 88),Z3183,Z3183⟩⟩,⟨⟨Z705,(R Z4785 u8 8),Z705,Z705⟩,⟨Z1447,Z5350,Z1447,Z1447⟩,⟨(R u121 Z2523 121),Z6726,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3300,(R Z7509 u88 88),Z3300,Z3300⟩⟩,⟨⟨Z818,Z4905,Z818,Z818⟩,⟨(R u27 Z1566 27),(R Z5588 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2694,Z6882,Z2694,Z2694⟩,⟨Z3864,Z7836,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4016 u8 8) u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z4945,Z894,Z894⟩,⟨Z1627,(R Z5713 u36 36),Z1627,Z1627⟩,⟨(R (R Z2800 u102 102) u117 117),Z6929,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨Z287,Z4396,Z287,Z287⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z5064 u42 42),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z2112,Z5852,Z2112,Z2112⟩,⟨(R u121 Z2977 121),Z7081,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4700,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1354 u74 74),Z5192,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2401,(R Z6301 u88 88),Z2401,Z2401⟩,⟨Z3207,Z7389,Z3207,Z3207⟩⟩,⟨⟨Z747,(R Z4822 u8 8),Z747,Z747⟩,⟨Z1510,(R Z5384 u42 42),Z1510,Z1510⟩,⟨(R Z2592 u98 98),Z6773,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3465,Z7563,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4100,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,Z4978,Z927,Z927⟩,⟨(R Z1657 u88 88),Z5752,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2872,Z6955,Z2872,Z2872⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4480 u42 42),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1127 85),Z5090,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2229 44),Z5959,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3074,Z7125,Z3074,Z3074⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4741 u8 8) u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1387 91),Z5247,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2433 u103 103),(R Z6472 u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3265,(R Z7429 u88 88),Z3265,Z3265⟩⟩,⟨⟨Z778,(R Z4858 u8 8),Z778,Z778⟩,⟨Z1531,Z5415,Z1531,Z1531⟩,⟨Z2652,Z6800,Z2652,Z2652⟩,⟨Z3578,(R Z7677 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z4188,Z141,Z141⟩,⟨(R u91 Z973 91),(R (R Z5012 u36 36) u42 42),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1817 u103 103),(R Z5775 u36 36),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u104 Z2902 104),Z7003,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4564 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1188 85),(R Z5139 u42 42),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z2313 101),Z6029,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),Z7301,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4765 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1403 27),Z5307,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u104 Z2470 104),Z6688,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3281,Z7478,Z3281,Z3281⟩⟩,⟨⟨Z806,(R Z4886 u8 8),Z806,Z806⟩,⟨Z1547,Z5487,Z1547,Z1547⟩,⟨Z2682,Z6850,Z2682,Z2682⟩,⟨Z3789,Z7724,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z187,Z4300,Z187,Z187⟩,⟨Z1019,Z5039,Z1019,Z1019⟩,⟨(R u104 Z2054 104),(R Z5799 u42 42),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2941 121),Z7054,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4636,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1224 u8 8) u152 152),Z5170,(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨Z2361,Z6086,Z2361,Z2361⟩,⟨Z3188,Z7344,Z3188,Z3188⟩⟩,⟨⟨Z712,(R (R Z4790 u8 8) u42 42),Z712,Z712⟩,⟨(R u85 Z1475 85),Z5358,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u34 Z2553 34),Z6732,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3304,Z7517,Z3304,Z3304⟩⟩,⟨⟨Z822,(R Z4912 u42 42),Z822,Z822⟩,⟨(R u91 Z1580 91),(R Z5616 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2699,(R Z6889 u88 88),Z2699,Z2699⟩,⟨Z3876,Z7843,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z906 u2 2) u146 146),Z4950,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1631,(R Z5718 u42 42),Z1631,Z1631⟩,⟨(R (R Z2804 u102 102) u117 117),Z6935,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z4428,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1095,Z5071,Z1095,Z1095⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z5862,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2981 121),Z7090,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z640 u141 141),Z4716,(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R Z1358 u74 74),Z5202,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2409,Z6334,Z2409,Z2409⟩,⟨Z3211,Z7396,Z3211,Z3211⟩⟩,⟨⟨Z755,(R Z4838 u8 8),Z755,Z755⟩,⟨Z1514,Z5390,Z1514,Z1514⟩,⟨(R u119 Z2621 119),Z6778,(R u119 Z2621 119),(R u119 Z2621 119)⟩,⟨Z3512,(R Z7638 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4116,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z931,Z4985,Z931,Z931⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5757 u36 36) u42 42),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2881 u55 55),(R Z6973 u88 88),(R Z2881 u55 55),(R Z2881 u55 55)⟩⟩,⟨⟨Z384,(R Z4516 u36 36),Z384,Z384⟩,⟨(R u85 Z1131 85),Z5100,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R Z5981 u88 88),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R Z3099 u108 108),Z7159,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4745 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1391 91),(R (R Z5268 u36 36) u42 42),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,Z6514,Z2439,Z2439⟩,⟨Z3269,Z7438,Z3269,Z3269⟩⟩,⟨⟨Z784,(R (R Z4866 u8 8) u36 36),Z784,Z784⟩,⟨Z1535,Z5439,Z1535,Z1535⟩,⟨Z2660,Z6805,Z2660,Z2660⟩,⟨Z3595,(R Z7682 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),Z4228,(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨Z985,(R Z5017 u36 36),Z985,Z985⟩,⟨(R u104 Z1863 104),(R Z5780 u36 36),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z2927 57),Z7008,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z4580 u36 36),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u119 Z1194 119),Z5145,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u101 Z2322 101),Z6038,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,(R Z7308 u88 88),Z3172,Z3172⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4775 u8 8) u42 42),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1423 91),Z5327,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2477,Z6713,Z2477,Z2477⟩,⟨Z3291,Z7483,Z3291,Z3291⟩⟩,⟨⟨Z810,(R Z4891 u8 8),Z810,Z810⟩,⟨Z1552,Z5529,Z1552,Z1552⟩,⟨Z2686,Z6870,Z2686,Z2686⟩,⟨Z3830,Z7731,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z191,Z4320,Z191,Z191⟩,⟨Z1031,Z5043,Z1031,Z1031⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),(R Z5811 u42 42),(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u121 Z2945 121),Z7062,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z560,Z4652,Z560,Z560⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5176,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2368,Z6100,Z2368,Z2368⟩,⟨Z3195,Z7350,Z3195,Z3195⟩⟩,⟨⟨(R Z719 u74 74),(R Z4796 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u85 Z1493 85),Z5366,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2563,Z6737,Z2563,Z2563⟩,⟨Z3309,Z7533,Z3309,Z3309⟩⟩,⟨⟨Z826,Z4921,Z826,Z826⟩,⟨(R u91 Z1590 91),(R Z5665 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2766,Z6896,Z2766,Z2766⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4048 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z918,Z4960,Z918,Z918⟩,⟨Z1642,Z5737,Z1642,Z1642⟩,⟨(R u119 Z2850 119),Z6942,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),Z4448,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨Z1109,(R Z5079 u42 42),Z1109,Z1109⟩,⟨(R u44 Z2175 44),Z5871,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7112 u88 88),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z647,Z4732,Z647,Z647⟩,⟨(R u91 Z1378 91),Z5214,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2418,Z6358,Z2418,Z2418⟩,⟨(R u119 Z3239 119),Z7405,(R u119 Z3239 119),(R u119 Z3239 119)⟩⟩,⟨⟨Z768,(R Z4846 u8 8),Z768,Z768⟩,⟨Z1518,Z5403,Z1518,Z1518⟩,⟨Z2630,Z6784,Z2630,Z2630⟩,⟨Z3563,(R Z7654 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4156 u42 42),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z935,Z4995,Z935,Z935⟩,⟨(R (R Z1791 u33 33) u163 163),(R Z5764 u36 36),(R (R Z1791 u33 33) u163 163),(R (R Z1791 u33 33) u163 163)⟩,⟨(R u119 Z2887 119),(R Z6979 u88 88),(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨(R u104 Z392 104),Z4532,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1141,Z5116,Z1141,Z1141⟩,⟨Z2276,Z5996,Z2276,Z2276⟩,⟨(R Z3103 u108 108),Z7164,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4750 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1395 27),(R Z5276 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2447 44),Z6524,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3273,Z7443,Z3273,Z3273⟩⟩,⟨⟨Z796,(R (R Z4870 u8 8) u42 42),Z796,Z796⟩,⟨Z1539,Z5460,Z1539,Z1539⟩,⟨(R (R Z2670 u36 36) u180 180),(R Z6824 u88 88),(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,⟨Z3616,Z7700,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z176,Z4256,Z176,Z176⟩,⟨Z1002,(R Z5022 u42 42),Z1002,Z1002⟩,⟨(R u37 Z1881 37),(R Z5785 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2932 121),Z7026,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4596 u42 42),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1206,(R Z5149 u36 36),Z1206,Z1206⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6046,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨Z3179,Z7317,Z3179,Z3179⟩⟩,⟨⟨Z695,(R Z4780 u8 8),Z695,Z695⟩,⟨(R u91 Z1427 91),Z5346,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),(R Z6719 u88 88),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3295,(R Z7503 u88 88),Z3295,Z3295⟩⟩,⟨⟨Z814,(R Z4901 u8 8),Z814,Z814⟩,⟨(R u27 Z1559 27),Z5569,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2690,Z6875,Z2690,Z2690⟩,⟨Z3859,Z7791,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4336 u42 42),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1038 u88 88),Z5052,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R Z2063 u102 102) 104),Z5832,(R u104 (R Z2063 u102 102) 104),(R u104 (R Z2063 u102 102) 104)⟩,⟨(R u57 Z2950 57),Z7067,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4668,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5180,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2377 u102 102),Z6146,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3199,Z7366,Z3199,Z3199⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4803 u8 8) u36 36),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1502,(R (R Z5373 u36 36) u42 42),Z1502,Z1502⟩,⟨Z2578,Z6744,Z2578,Z2578⟩,⟨Z3314,Z7552,Z3314,Z3314⟩⟩,⟨⟨Z830,Z4930,Z830,Z830⟩,⟨(R u91 Z1597 91),(R Z5677 u42 42),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2776 u38 38) u182 182),Z6917,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩,(R Z3984 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4004 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4939,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1621,(R (R Z5708 u36 36) u42 42),Z1621,Z1621⟩,⟨Z2792,Z6926,Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z4368,(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u85 Z1070 85),Z5060,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2102 121),Z5849,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2974 121),Z7076,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4688,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1344,Z5188,Z1344,Z1344⟩,⟨Z2388,(R Z6246 u88 88),Z2388,Z2388⟩,⟨Z3204,Z7385,Z3204,Z3204⟩⟩,⟨⟨Z738,(R Z4811 u8 8),Z738,Z738⟩,⟨Z1507,(R Z5381 u36 36),Z1507,Z1507⟩,⟨Z2589,(R Z6767 u88 88),Z2589,Z2589⟩,⟨Z3456,Z7558,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z4088 u42 42),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z924,Z4972,Z924,Z924⟩,⟨(R Z1654 u88 88),Z5749,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u119 (R (R Z2858 u103 103) u117 117) 119),Z6950,(R u119 (R (R Z2858 u103 103) u117 117) 119),(R u119 (R (R Z2858 u103 103) u117 117) 119)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z4468,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1114,Z5085,Z1114,Z1114⟩,⟨(R Z2220 u108 108),Z5956,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7119,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z663,(R Z4737 u8 8),Z663,Z663⟩,⟨(R u91 Z1383 91),Z5241,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2429 u103 103),Z6400,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u119 Z3257 119),(R Z7423 u88 88),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z775,(R Z4855 u8 8),Z775,Z775⟩,⟨Z1528,Z5409,Z1528,Z1528⟩,⟨Z2648,Z6792,Z2648,Z2648⟩,⟨Z3572,(R Z7673 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4176,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z964 91),(R Z5002 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1812 u103 103),(R Z5772 u36 36),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2896,Z6988,Z2896,Z2896⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4552,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5127,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u101 Z2307 101),Z6018,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3137 121),(R Z7295 u88 88),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z681,(R (R Z4759 u8 8) u42 42),Z681,Z681⟩,⟨(R u27 Z1400 27),Z5299,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2464,Z6654,Z2464,Z2464⟩,⟨Z3278,Z7474,Z3278,Z3278⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R Z4876 u8 8),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1544,(R Z5477 u42 42),Z1544,Z1544⟩,⟨Z2677,Z6835,Z2677,Z2677⟩,⟨Z3780,Z7720,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z184,Z4288,Z184,Z184⟩,⟨Z1013,Z5030,Z1013,Z1013⟩,⟨(R u37 Z1969 37),(R Z5790 u42 42),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2938 121),Z7033,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4624,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1216,(R Z5158 u42 42),Z1216,Z1216⟩,⟨Z2356,Z6082,Z2356,Z2356⟩,⟨Z3184,(R Z7339 u88 88),Z3184,Z3184⟩⟩,⟨⟨Z706,(R Z4786 u8 8),Z706,Z706⟩,⟨(R Z1469 u21 21),(R Z5354 u42 42),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2529 121),Z6727,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3301,(R Z7511 u88 88),Z3301,Z3301⟩⟩,⟨⟨Z819,Z4908,Z819,Z819⟩,⟨(R u27 Z1570 27),Z5591,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2695,Z6885,Z2695,Z2695⟩,⟨Z3873,Z7837,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4020 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z4946,Z896,Z896⟩,⟨Z1628,(R Z5714 u36 36),Z1628,Z1628⟩,⟨(R Z2801 u117 117),Z6931,(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨(R Z294 u69 69),Z4412,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5066,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5853,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),(R Z7083 u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4704,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1355,Z5197,Z1355,Z1355⟩,⟨(R Z2403 u175 175),(R Z6302 u88 88),(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨Z3208,Z7391,Z3208,Z3208⟩⟩,⟨⟨Z751,(R Z4827 u8 8),Z751,Z751⟩,⟨Z1511,(R Z5386 u42 42),Z1511,Z1511⟩,⟨(R Z2593 u98 98),Z6774,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3483,Z7565,Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,Z4979,Z928,Z928⟩,⟨(R Z1658 u88 88),(R (R Z5753 u36 36) u42 42),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2874,Z6956,Z2874,Z2874⟩⟩,⟨⟨Z380,Z4488,Z380,Z380⟩,⟨(R u85 Z1128 85),Z5091,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2230 44),Z5970,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3089,Z7127,Z3089,Z3089⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4742 u8 8) u42 42),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1388 91),Z5261,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2435,(R Z6474 u88 88),Z2435,Z2435⟩,⟨Z3266,(R Z7430 u88 88),Z3266,Z3266⟩⟩,⟨⟨Z780,(R (R (R Z4859 u8 8) u36 36) u42 42),Z780,Z780⟩,⟨Z1532,Z5431,Z1532,Z1532⟩,⟨Z2654,Z6801,Z2654,Z2654⟩,⟨Z3579,(R Z7678 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4192,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u91 Z977 91),(R Z5013 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1850 104),(R Z5776 u36 36),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2915 57),Z7004,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4568 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5140,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u101 Z2316 101),Z6030,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3150 121),Z7303,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z685,(R Z4766 u8 8),Z685,Z685⟩,⟨(R u27 Z1404 27),Z5316,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2471,Z6690,Z2471,Z2471⟩,⟨Z3282,Z7479,Z3282,Z3282⟩⟩,⟨⟨Z807,(R Z4887 u8 8),Z807,Z807⟩,⟨Z1549,Z5493,Z1549,Z1549⟩,⟨Z2683,Z6853,Z2683,Z2683⟩,⟨Z3792,Z7726,Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z188,Z4304,Z188,Z188⟩,⟨Z1025,Z5040,Z1025,Z1025⟩,⟨(R u104 Z2055 104),(R Z5800 u42 42),(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u121 Z2942 121),(R Z7056 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4640,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1225 u8 8) u152 152),Z5173,(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨Z2362,Z6088,Z2362,Z2362⟩,⟨Z3192,Z7347,Z3192,Z3192⟩⟩,⟨⟨Z713,(R Z4793 u8 8),Z713,Z713⟩,⟨(R u85 Z1481 85),Z5359,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2554,Z6733,Z2554,Z2554⟩,⟨Z3305,Z7518,Z3305,Z3305⟩⟩,⟨⟨Z823,Z4914,Z823,Z823⟩,⟨(R u91 Z1584 91),(R Z5622 u42 42),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2753,Z6890,Z2753,Z2753⟩,⟨Z3879,Z7845,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4036 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z909 u2 2) u146 146),Z4951,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨Z1632,Z5734,Z1632,Z1632⟩,⟨(R u119 Z2837 119),Z6937,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4432 u36 36),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1106,Z5074,Z1106,Z1106⟩,⟨(R (R Z2168 u74 74) u98 98),Z5863,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2982 121),Z7091,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z642 u141 141),Z4720,(R Z642 u141 141),(R Z642 u141 141)⟩,⟨(R u27 Z1363 27),Z5203,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2411,Z6346,Z2411,Z2411⟩,⟨(R Z3232 u55 55),(R Z7399 u88 88),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z758,(R (R Z4840 u8 8) u42 42),Z758,Z758⟩,⟨Z1515,Z5397,Z1515,Z1515⟩,⟨Z2623,Z6779,Z2623,Z2623⟩,⟨Z3515,(R Z7639 u88 88),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z932,Z4986,Z932,Z932⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R Z5758 u36 36) u42 42),(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨(R (R Z2884 u40 40) u55 55),(R Z6976 u88 88),(R (R Z2884 u40 40) u55 55),(R (R Z2884 u40 40) u55 55)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4520 u42 42),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1138,Z5104,Z1138,Z1138⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R Z5982 u88 88),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨Z3100,Z7160,Z3100,Z3100⟩⟩,⟨⟨Z673,(R Z4747 u8 8),Z673,Z673⟩,⟨(R u91 Z1392 91),(R Z5271 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2441 44),Z6516,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3270,Z7439,Z3270,Z3270⟩⟩,⟨⟨Z787,(R (R Z4867 u8 8) u36 36),Z787,Z787⟩,⟨Z1536,Z5441,Z1536,Z1536⟩,⟨Z2662,(R Z6818 u88 88),Z2662,Z2662⟩,⟨Z3596,(R Z7684 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z4240,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z989,(R Z5018 u36 36),Z989,Z989⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5782 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),Z7022,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R Z4584 u36 36),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨Z1202,Z5146,Z1202,Z1202⟩,⟨Z2325,Z6040,Z2325,Z2325⟩,⟨Z3173,Z7314,Z3173,Z3173⟩⟩,⟨⟨(R u10 Z689 10),(R Z4776 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1424 91),Z5340,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u104 Z2481 104),Z6715,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3292,Z7485,Z3292,Z3292⟩⟩,⟨⟨Z811,(R Z4898 u8 8),Z811,Z811⟩,⟨Z1553,(R (R Z5542 u36 36) u42 42),Z1553,Z1553⟩,⟨Z2687,Z6871,Z2687,Z2687⟩,⟨Z3832,Z7783,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z192,Z4324,Z192,Z192⟩,⟨Z1035,Z5048,Z1035,Z1035⟩,⟨(R u104 (R (R Z2059 u102 102) u103 103) 104),(R Z5814 u42 42),(R u104 (R (R Z2059 u102 102) u103 103) 104),(R u104 (R (R Z2059 u102 102) u103 103) 104)⟩,⟨Z2946,Z7063,Z2946,Z2946⟩⟩,⟨⟨Z565,Z4656,Z565,Z565⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5177,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2371,Z6106,Z2371,Z2371⟩,⟨Z3196,Z7352,Z3196,Z3196⟩⟩,⟨⟨(R Z720 u74 74),(R Z4797 u8 8),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1496,Z5367,Z1496,Z1496⟩,⟨Z2568,Z6739,Z2568,Z2568⟩,⟨Z3311,Z7535,Z3311,Z3311⟩⟩,⟨⟨Z827,Z4924,Z827,Z827⟩,⟨(R u91 Z1591 91),(R Z5669 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2768,Z6897,Z2768,Z2768⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4052,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z920,Z4962,Z920,Z920⟩,⟨Z1645,Z5739,Z1645,Z1645⟩,⟨(R u119 (R (R Z2853 u103 103) u117 117) 119),Z6943,(R u119 (R (R Z2853 u103 103) u117 117) 119),(R u119 (R (R Z2853 u103 103) u117 117) 119)⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),Z4452,(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨Z1110,Z5081,Z1110,Z1110⟩,⟨(R u44 Z2179 44),Z5872,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7113 u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z648,(R Z4733 u8 8),Z648,Z648⟩,⟨(R u91 Z1379 91),Z5215,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2420,Z6386,Z2420,Z2420⟩,⟨(R u119 Z3245 119),Z7406,(R u119 Z3245 119),(R u119 Z3245 119)⟩⟩,⟨⟨Z771,(R Z4847 u8 8),Z771,Z771⟩,⟨Z1519,Z5404,Z1519,Z1519⟩,⟨(R u119 Z2632 119),Z6787,(R u119 Z2632 119),(R u119 Z2632 119)⟩,⟨Z3564,(R Z7655 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4160,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z941 27),Z4996,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1799,(R Z5765 u36 36),Z1799,Z1799⟩,⟨(R u119 (R u104 Z2888 104) 119),(R Z6981 u88 88),(R u119 (R u104 Z2888 104) 119),(R u119 (R u104 Z2888 104) 119)⟩⟩,⟨⟨(R u104 Z394 104),Z4536,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1147 u88 88),Z5119,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z2278 37),Z6006,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),Z7166,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4752 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1396 27),(R Z5279 u42 42),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2448 44),Z6529,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3274,Z7455,Z3274,Z3274⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R (R Z4872 u8 8) u42 42),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨Z1540,Z5462,Z1540,Z1540⟩,⟨(R (R Z2673 u36 36) u180 180),(R Z6826 u88 88),(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,⟨Z3619,Z7702,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z178,Z4264,Z178,Z178⟩,⟨Z1005,(R Z5023 u42 42),Z1005,Z1005⟩,⟨(R u37 Z1885 37),(R Z5786 u36 36),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2933 121),Z7027,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4600 u42 42),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1208,(R Z5150 u36 36),Z1208,Z1208⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),(R Z6054 u88 88),(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨Z3180,(R Z7332 u88 88),Z3180,Z3180⟩⟩,⟨⟨Z699,(R Z4781 u8 8),Z699,Z699⟩,⟨(R u91 Z1428 91),Z5347,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2499 57),Z6720,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3296,(R Z7506 u88 88),Z3296,Z3296⟩⟩,⟨⟨Z815,(R Z4902 u8 8),Z815,Z815⟩,⟨(R u27 Z1560 27),Z5572,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2691,Z6877,Z2691,Z2691⟩,⟨Z3860,Z7795,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4344,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1039,Z5053,Z1039,Z1039⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z5839,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨(R u57 Z2951 57),Z7068,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4672,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5183,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2379 u102 102),Z6148,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3200,Z7367,Z3200,Z3200⟩⟩,⟨⟨Z724,(R (R Z4804 u8 8) u42 42),Z724,Z724⟩,⟨Z1503,(R Z5376 u36 36),Z1503,Z1503⟩,⟨Z2580,Z6745,Z2580,Z2580⟩,⟨Z3315,Z7553,Z3315,Z3315⟩⟩,⟨⟨(R Z852 u21 21),Z4931,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1598 91),Z5687,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2777 u38 38) u182 182),Z6918,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩,(R Z3988 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31460 ok31460)
