import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s34360 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 8781641067768174051376) (lf 57349)) (node (lf 122608365609119) (lf 131952938418187) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980074677) (lf 9150620990736868098106) (lf 16980074677) (lf 16980074677)) (node (lf 1892455) (lf 9445624753240890982408) (lf 1892455) (lf 1892455))) (node (node (lf 756688309476966532) (lf 3440955) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 10773348927599370633220) (lf 136354475827320) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 9445602264933327044768) (lf 135799081926668) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9298240007367613317292) (lf 891789697402585100) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702671) (lf 6346391613663047041048) (lf 11879702671) (lf 11879702671)) (node (lf 16040714383) (lf 135801497845808) (lf 16040714383) (lf 16040714383)) (node (lf 7852564533) (lf 130851414065166) (lf 7852564533) (lf 7852564533))) (node (node (lf 120407194837147) (lf 878307490654584856) (lf 120407194837147) (lf 120407194837147)) (node (lf 466995) (lf 6862999530218191224862) (lf 466995) (lf 466995)) (node (lf 1567320846287716380) (lf 15972810803) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 141304224653533) (lf 108861986488346) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335431) (lf 3326229) (lf 15972810820) (lf 1335431)) (node (lf 35736342749209) (lf 878304193998700596) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671697289372) (lf 1135032465456332900) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16175128745) (lf 6493893502061884063756) (lf 16175128745) (lf 16175128745))) (node (node (lf 918828892453732493) (lf 3227975) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3288670247) (lf 139654084452478) (lf 3288670247) (lf 3288670247)) (node (lf 56630151012359) (lf 1112497969141694478) (lf 56630151012359) (lf 56630151012359)) (node (lf 9372026984762366017710) (lf 8707854071681992327180) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822230220957885309074) (lf 3449251) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189365801) (lf 1144046256949018648) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327672045589) (lf 5369266227) (lf 64327672045589) (lf 64327672045589)) (node (lf 974935) (lf 720657309608706068) (lf 974935) (lf 974935))) (node (node (lf 51129505521677) (lf 954870333855924252) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564839) (lf 7084360464600666636328) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 8781280757807751200776) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358985919) (lf 96767761055776) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 130855172161606) (lf 9463472261)) (node (lf 123705863938201) (lf 1116999922454822970) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953575583) (lf 806221308240166920) (lf 12953575583) (lf 12953575583)) (node (lf 8255299691) (lf 6493947545257412608012) (lf 8255299691) (lf 8255299691))) (node (node (lf 97316511015053) (lf 3375445) (lf 97316511015053) (lf 97316511015053)) (node (lf 12550774947) (lf 123156846215212) (lf 12550774947) (lf 12550774947)) (node (lf 876635) (lf 9932529684) (lf 876635) (lf 876635)) (node (lf 1007733) (lf 87970459942926) (lf 1007733) (lf 1007733))) (node (node (lf 1253401) (lf 3342721) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 8412490002516081475612) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248573974) (lf 108863664291910) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615675) (lf 108861583835156) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682645) (lf 963877533244899358) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120639529) (lf 9372062974519473537064) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579599) (lf 8191020976244990836744) (lf 140202699579599) (lf 140202699579599)) (node (lf 1729453183866994752) (lf 1071944679627030560) (lf 1729453183866994752) (lf 1729453183866994752)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 1153043558988234832) (lf 13355835527)) (node (lf 15235080355) (lf 1035944475614822484) (lf 15235080355) (lf 15235080355)) (node (lf 11806492703664302850080) (lf 9127223304) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1639378441399517284) (lf 8781370831999322030092) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5570207763) (lf 3318163) (lf 5570207763) (lf 5570207763)) (node (lf 1941677) (lf 136354475409528) (lf 1941677) (lf 1941677)) (node (lf 129757137707148) (lf 1062947928685772826) (lf 129757137707148) (lf 129757137707148)) (node (lf 2023635) (lf 1152999578522910734) (lf 2023635) (lf 2023635))) (node (node (lf 6789122479188201341064) (lf 116561319952468) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827363070096) (lf 1008922875233206300) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 104576584825608357357961242) (lf 2023504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492573) (lf 792718201376342042) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 17044242358287) (lf 123158389915688) (lf 17044242358287) (lf 17044242358287)) (node (lf 11585104751532957909018) (lf 9150422825756193669166) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140752589668512) (lf 792708306576998408) (lf 140752589668512) (lf 140752589668512)) (node (lf 141303956250817) (lf 1071953475719954480) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 548869) (lf 3244301) (lf 990900775847247940) (lf 548869)) (node (lf 122608365592731) (lf 1135014320024813612) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953493677) (lf 1117024661869101120) (lf 12953493677) (lf 12953493677)) (node (lf 16040911075) (lf 1071931485487497224) (lf 16040911075) (lf 16040911075))) (node (node (lf 122891) (lf 3350935) (lf 122891) (lf 122891)) (node (lf 6912598055) (lf 139653010710654) (lf 6912598055) (lf 6912598055)) (node (lf 680003) (lf 1112511163147206668) (lf 680003) (lf 680003)) (node (lf 69826438094895) (lf 9395896332) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 99516071190675) (lf 3309935) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015240155279) (lf 1008898685708599320) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 990888681219186736) (lf 6107603027) (lf 6107603027)) (node (lf 16712114389) (lf 6493947549655459119124) (lf 16712114389) (lf 16712114389))) (node (node (lf 981886983952629915) (lf 1026927927625547800) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 417831) (lf 1008911880250982430) (lf 417831) (lf 417831)) (node (lf 139103322218709) (lf 1062971569863491678) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549869) (lf 1071941381092147226) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597603) (lf 3473689) (lf 1071977664975962180) (lf 1597603)) (node (lf 1297071879269629976) (lf 123158390014004) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4362592315) (lf 139654084690046) (lf 4362592315) (lf 4362592315)) (node (lf 16711983273) (lf 78074720927756) (lf 16711983273) (lf 16711983273))) (node (node (lf 9961593105863866925062) (lf 3162443) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 10920724719606218145800) (lf 711652313672171544) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1035941177349128326) (lf 12013649934) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372022478413690945710) (lf 8781713105571002810380) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681343016) (lf 1008893188418813980) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510330785941) (lf 557107) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023639) (lf 792714902841458708) (lf 2023639) (lf 2023639))) (node (node (lf 88521223397525) (lf 1026927927893983260) (lf 88521223397525) (lf 88521223397525)) (node (lf 2023591) (lf 1008908582387138600) (lf 2023591) (lf 2023591)) (node (lf 12913288357382577569822) (lf 7305550239107557474312) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 140204578824415) (lf 8781442900588476366880) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1105927) (lf 3326241) (lf 8781650087062056714310) (lf 1105927)) (node (lf 106113677861009) (lf 963877535526600768) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325179) (lf 666607519627640840) (lf 17114325179) (lf 17114325179)) (node (lf 16846266603) (lf 8117261023746805940236) (lf 16846266603) (lf 16846266603))) (node (node (lf 88520417976457) (lf 3408215) (lf 88520417976457) (lf 88520417976457)) (node (lf 128655344124076) (lf 1035926880006225972) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794253) (lf 806241100657721370) (lf 1794253) (lf 1794253)) (node (lf 1007699) (lf 792711605111881742) (lf 1007699) (lf 1007699))) (node (node (lf 10330320810210796666888) (lf 16107724811) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 106114751766673) (lf 7822203199355556839452) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976533143) (lf 13289021510) (lf 122609976533143) (lf 122609976533143)) (node (lf 8255266875) (lf 999880487445594132) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537312397) (lf 1116999920575774750) (lf 10537312397) (lf 10537312397)) (node (lf 12416622745) (lf 1080969475228434476) (lf 12416622745) (lf 12416622745)) (node (lf 8265145767599913156766) (lf 693629114774667272) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358969585) (lf 129753110380576) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1122313) (lf 3391797) (lf 129757136912476) (lf 1122313)) (node (lf 6778429475) (lf 1144030866671910996) (lf 6778429475) (lf 6778429475)) (node (lf 106115691323553) (lf 990866690986631176) (lf 106115691323553) (lf 106115691323553)) (node (lf 1639378441399468076) (lf 96766418878476) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10403094675) (lf 3375461) (lf 10403094675) (lf 10403094675)) (node (lf 130304007577741) (lf 136355549151352) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465167) (lf 891800691847618592) (lf 5436465167) (lf 5436465167)) (node (lf 1859795) (lf 8191246159524894654478) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635278472) (lf 16107307019) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417827) (lf 131956428996636) (lf 417827) (lf 417827)) (node (lf 14832853147) (lf 122057803939920) (lf 14832853147) (lf 14832853147)) (node (lf 14020102025499227553884) (lf 8117360110635189665818) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 52231030431759) (lf 1116985074618007563) (lf 52231030431759) (lf 52231030431759)) (node (lf 16845889723) (lf 9150422829054728552500) (lf 16845889723) (lf 16845889723)) (node (lf 106993846205060452603936802) (lf 74772159954952) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9482770506747171700928) (lf 8191246178216592326704) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 548871) (lf 3162383) (lf 1153030364848504900) (lf 548871)) (node (lf 8191075032088930599054) (lf 954870335063883822) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 16980123821) (lf 131956429455444) (lf 16980123821) (lf 16980123821)) (node (lf 15503777959) (lf 129751499767816) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206988890263601156) (lf 3522881) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15503532199) (lf 1135032463510175844) (lf 15503532199) (lf 15503532199)) (node (lf 1859779) (lf 666610813599121422) (lf 1859779) (lf 1859779)) (node (lf 13503584176538181550126) (lf 1071933684510752780) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108525703317) (lf 3391859) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 1008908581313396760) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 999897535378866224) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 84672327663636) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888236565) (lf 1144021517937393688) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515699) (lf 131956429013022) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344076) (lf 5903588682303826657288) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 129752707727386) (lf 2089087) (lf 2089087)))) (node (node (node (lf 73733) (lf 3195163) (lf 990900775847329862) (lf 73733)) (node (lf 123705863954589) (lf 1116999922052169780) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341807) (lf 1144052859924365436) (lf 4228341807) (lf 4228341807)) (node (lf 136354878750888) (lf 5903624713299868942348) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 113810124972175) (lf 3293515) (lf 113810124972175) (lf 113810124972175)) (node (lf 101716705222793) (lf 123155772473372) (lf 101716705222793) (lf 101716705222793)) (node (lf 4765294601) (lf 806229005626982420) (lf 4765294601) (lf 4765294601)) (node (lf 17248952559) (lf 8781316789903305113614) (lf 17248952559) (lf 17248952559))) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (node (lf 1369129474381430824) (lf 6420223628153316507676) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1098999269653364884) (lf 120958292295748) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693423836756623416) (lf 8781442893991406600212) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 86322065875085) (lf 1135014318951071772) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362543157) (lf 9298023796645367906344) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195679) (lf 8781289765007005958152) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881521099733975230) (lf 999887084515262496) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 15838576720) (lf 2617368583)) (node (lf 8264866511433774596240) (lf 131954483134528) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1581121) (lf 806241099449761800) (lf 1581121) (lf 1581121)) (node (lf 1958123) (lf 9445426597056309575692) (lf 1958123) (lf 1958123))) (node (node (lf 6493974569610265067656) (lf 3178845) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3288702989) (lf 131953878761530) (lf 3288702989) (lf 3288702989)) (node (lf 1925327) (lf 891811142845382682) (lf 1925327) (lf 1925327)) (node (lf 111830139851395718072385586) (lf 8781442890692871716878) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10330428900450345582600) (lf 107212988088350) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132504104607913) (lf 1080962877084827676) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108007568553853078) (lf 999907975236206643) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 120956211920916) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117288054694580748428) (lf 878297596123529256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711688377) (lf 131956429127724) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 720650711733633032) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358904001) (lf 8781641058972081029152) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 92919001325703) (lf 3359031) (lf 130856782774366) (lf 92919001325703)) (node (lf 6778331141) (lf 1117010368419266646) (lf 6778331141) (lf 6778331141)) (node (lf 12953526433) (lf 806222408020246540) (lf 12953526433) (lf 12953526433)) (node (lf 139104396091565) (lf 891789696731480076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026184060943) (lf 6198808653873847435288) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449862223) (lf 10737836064) (lf 7449862223) (lf 7449862223)) (node (lf 2007157) (lf 990869989521752078) (lf 2007157) (lf 2007157))) (node (node (lf 32437673615379) (lf 138551552508028) (lf 32437673615379) (lf 32437673615379)) (node (lf 1466531) (lf 1135039057962696732) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 135805658841168) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768221) (lf 84667764604954) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521357615255) (lf 1144021519011135528) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 131956429193268) (lf 12819325083) (lf 12819325083)) (node (lf 1876069) (lf 1071931485487398920) (lf 1876069) (lf 1876069)) (node (lf 9482761497348356702400) (lf 999895880608383024) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 130849266335812) (lf 1204357)) (node (lf 8191210140077751713934) (lf 131954482987054) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16979959965) (lf 1144046260975550548) (lf 16979959965) (lf 16979959965)) (node (lf 16175128805) (lf 8707854069482969071624) (lf 16175128805) (lf 16175128805))) (node (node (lf 112711552868493) (lf 3227973) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503581351) (lf 1135033563021803622) (lf 15503581351) (lf 15503581351)) (node (lf 6912860231) (lf 98415820701710) (lf 6912860231) (lf 6912860231)) (node (lf 140203907735759) (lf 129751768203276) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403384938639) (lf 1026943870544150552) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995624981) (lf 108856349327411) (lf 51132995624981) (lf 51132995624981)) (node (lf 9298276040562678857908) (lf 8781343814799604269076) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51129237069845) (lf 878297595318222876) (lf 51129237069845) (lf 51129237069845)) (node (lf 2023609) (lf 1135039058096914462) (lf 2023609) (lf 2023609)) (node (lf 9298154428528259072156) (lf 76974940848136) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634747966) (lf 8707863086577828479002) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 1153030364848586822) (lf 4630618117)) (node (lf 106113677910161) (lf 954870335869190202) (lf 106113677910161) (lf 106113677910161)) (node (lf 8523341871) (lf 12013461584) (lf 8523341871) (lf 8523341871)) (node (lf 7449976939) (lf 8117234002149041668108) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837191354318991) (lf 3244369) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 828759099802173576) (lf 123155906691102) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 180325276237832) (lf 98416223354900) (lf 180325276237832) (lf 180325276237832)) (node (lf 16175177905) (lf 693632413309550606) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429642899) (lf 3359103) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783081) (lf 7822176177757792567324) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 129754385449028) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 990873288056537108) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 878300893987373086) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543145) (lf 131956429094952) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 7305577260705321746440) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841401) (lf 108862389141536) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 11208302727) (lf 3408175) (lf 1062970465587003472) (lf 11208302727)) (node (lf 1335331) (lf 963886881576763476) (lf 1335331) (lf 1335331)) (node (lf 11806208975238511067168) (lf 891811141637423112) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 68726792478821) (lf 87970325725196) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 792721505079378056) (lf 3342685) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1450157) (lf 131955623592020) (lf 1450157) (lf 1450157)) (node (lf 1053962173398220994) (lf 990876586591281178) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2007251) (lf 990869989521653774) (lf 2007251) (lf 2007251))) (node (node (lf 88520954912905) (lf 107214061830190) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497320616) (lf 8486340029205837201436) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241869851) (lf 1112519963132674118) (lf 6241869851) (lf 6241869851)) (node (lf 9372081034554964132026) (lf 8781650059574266019860) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52229017165851) (lf 864783491928686632) (lf 52229017165851) (lf 52229017165851)) (node (lf 9150449853405299277976) (lf 1144046258291195948) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345474209) (lf 8191075019440519381000) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224751809) (lf 11811717168) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 92919001391241) (lf 3506487) (lf 8781650099156684619868) (lf 92919001391241)) (node (lf 10773348927599370633250) (lf 126458871177318) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 17248559265) (lf 135799081828364) (lf 17248559265) (lf 17248559265)) (node (lf 9298240007368016167084) (lf 999876089398984716) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29139004497941) (lf 3178861) (lf 29139004497941) (lf 29139004497941)) (node (lf 11142328850567662002214) (lf 7895909108658213191704) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714439) (lf 135801497747504) (lf 16040714439) (lf 16040714439)) (node (lf 8121131061) (lf 1152999578523009038) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590957989897477251082) (lf 878296495538143256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11363716797751741530132) (lf 1008900885134540830) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718605909) (lf 16577691740) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599005) (lf 1062934181703090202) (lf 16980599005) (lf 16980599005))) (node (node (lf 88521357582479) (lf 954870334929666092) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953542813) (lf 1080980471284400186) (lf 12953542813) (lf 12953542813)) (node (lf 13134604257418382426180) (lf 8117459179931387346952) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3326211) (lf 129754184122416) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 8781650074967428808752) (lf 90117)) (node (lf 87421577519247) (lf 131952938606636) (lf 87421577519247) (lf 87421577519247)) (node (lf 12550774941) (lf 1135039059975962682) (lf 12550774941) (lf 12550774941)) (node (lf 13208400242012121219110) (lf 9127460872) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 756688309946753158) (lf 3473723) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1368103) (lf 138553498501131) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 12013633548) (lf 1597507) (lf 1597507)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999))) (node (node (lf 83418980732527781374738436) (lf 3162479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 1008893188150378520) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770998018190) (lf 11811577904) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852433461) (lf 140747018862606) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008776339) (lf 954870333587488792) (lf 102815008776339) (lf 102815008776339)) (node (lf 516153) (lf 1008905283181117470) (lf 516153) (lf 516153)) (node (lf 12839492372788973043740) (lf 15973376110) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050861) (lf 10335420442) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1597575) (lf 3375385) (lf 17180917828) (lf 1597575)) (node (lf 35736342732825) (lf 878307492533633076) (lf 35736342732825) (lf 35736342732825)) (node (lf 1135009372759752860) (lf 131956832206950) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 16711999657) (lf 639588117464072204) (lf 16711999657) (lf 16711999657))) (node (node (lf 918828892453707908) (lf 3375433) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825606697) (lf 1135043458626453624) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821735768159698950) (lf 98415820800014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855513644349823500462) (lf 8781641047976964751372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230218758660702340) (lf 3473785) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622125) (lf 6641539521041959993372) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879364) (lf 12013142084) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2040055) (lf 87970862596116) (lf 2040055) (lf 2040055))) (node (node (lf 51129237020685) (lf 963877533110681628) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564823) (lf 1008905283852206120) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 5460875831733246869512) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 8117360113933724549152) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10000343173) (lf 3178785) (lf 140750776959046) (lf 10000343173)) (node (lf 106113677893777) (lf 1135014320964337722) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114341567) (lf 1112467182413004808) (lf 17114341567) (lf 17114341567)) (node (lf 13355992209000642732130) (lf 693631312992616460) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 88520417992841) (lf 3391829) (lf 88520417992841) (lf 88520417992841)) (node (lf 12550791331) (lf 131952939237420) (lf 12550791331) (lf 12550791331)) (node (lf 12175328519692063621130) (lf 12013699092) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 958563) (lf 8781370833098833657870) (lf 958563) (lf 958563))) (node (node (lf 18143619751945) (lf 107213926793227) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849681) (lf 1080958479038251036) (lf 132503030849681) (lf 132503030849681)) (node (lf 122609976631495) (lf 108859637760070) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523833451) (lf 8117459186528457113620) (lf 8523833451) (lf 8523833451))) (node (node (lf 10805813389) (lf 123158389833758) (lf 10805813389) (lf 10805813389)) (node (lf 8120639513) (lf 9372080988917983051816) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579551) (lf 8781316786604770230280) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002361) (lf 1153009474127659040) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13355901063) (lf 3309873) (lf 1071986461069115472) (lf 13355901063)) (node (lf 1859747) (lf 131955624009812) (lf 1859747) (lf 1859747)) (node (lf 12953575601) (lf 12013600776) (lf 12953575601) (lf 12953575601)) (node (lf 1639370194860933164) (lf 792710504794947596) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1812127763) (lf 3342687) (lf 1812127763) (lf 1812127763)) (node (lf 15906218125) (lf 138553498665084) (lf 15906218125) (lf 15906218125)) (node (lf 5436465223) (lf 792721498770374688) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 891790796914212878) (lf 2056419) (lf 2056419))) (node (node (lf 720660063086346376) (lf 15033983120) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466419) (lf 8486466129995403804700) (lf 1466419) (lf 1466419)) (node (lf 14967087323) (lf 120952453726259) (lf 14967087323) (lf 14967087323)) (node (lf 68727329366109) (lf 7305703371390492999706) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 34636696870927) (lf 1026927928699289640) (lf 34636696870927) (lf 34636696870927)) (node (lf 1414197357163462682) (lf 131956429144110) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 140752589652128) (lf 96766150443016) (lf 140752589652128) (lf 140752589652128)) (node (lf 141303956119745) (lf 891809488611885104) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 90119) (lf 3260685) (lf 999907975236206660) (lf 90119)) (node (lf 122606218043535) (lf 1144021519279570988) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953493661) (lf 1135039060378615872) (lf 12953493661) (lf 12953493661)) (node (lf 15504007367) (lf 1152996279988125704) (lf 15504007367) (lf 15504007367))) (node (node (lf 221195) (lf 3375425) (lf 221195) (lf 221195)) (node (lf 11342766243) (lf 1035953271707844708) (lf 11342766243) (lf 11342766243)) (node (lf 811075) (lf 1112518859728715788) (lf 811075) (lf 811075)) (node (lf 13503584176538450182222) (lf 990868890010124300) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117108257235091) (lf 3342703) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458762415) (lf 1080958478769815576) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586579) (lf 990890336124108848) (lf 6107586579) (lf 6107586579)) (node (lf 16712114357) (lf 693635711039127572) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983818403986) (lf 131954482806808) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 417815) (lf 1080969474288910366) (lf 417815) (lf 417815)) (node (lf 123709890928797) (lf 1112519964743286878) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549853) (lf 1153006175592775706) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 873787397950718084) (lf 3490073) (lf 1071978764487606340) (lf 873787397950718084)) (node (lf 1297071879269613592) (lf 1026927929504596020) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 4362592303) (lf 1135043460572610680) (lf 4362592303) (lf 4362592303)) (node (lf 16712081577) (lf 8190993956846249820172) (lf 16712081577) (lf 16712081577))) (node (node (lf 9961593105864873598986) (lf 3195211) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 97318121824393) (lf 810731505474502680) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575395639430) (lf 16577052686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194349) (lf 666610814739972110) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 11215908654132681343016) (lf 8412426952121298173980) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206549) (lf 1466436) (lf 134705007206549) (lf 134705007206549)) (node (lf 1693423836756623476) (lf 792714903646765076) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 88521223397517) (lf 1035935127148740636) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023575) (lf 9150422822457658785832) (lf 2023575) (lf 2023575)) (node (lf 12913288357382309134366) (lf 639585919246123016) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 140203773386943) (lf 87966299488288) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 9445732873716808532038) (lf 1006706695)) (node (lf 123705863905425) (lf 123158390112320) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819226783) (lf 693629112828510216) (lf 12819226783) (lf 12819226783)) (node (lf 1941739) (lf 8191048000041778364428) (lf 1941739) (lf 1941739))) (node (node (lf 97316510998665) (lf 3424599) (lf 97316510998665) (lf 97316510998665)) (node (lf 128655344107682) (lf 131953476108340) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925325) (lf 98416626008090) (lf 1925325) (lf 1925325)) (node (lf 1007667) (lf 96766553096206) (lf 1007667) (lf 1007667))) (node (node (lf 10330428900450345598996) (lf 107212585435160) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 132504104607917) (lf 1008901984511967260) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553951430) (lf 16577511494) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114833147) (lf 1062930883168305172) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572181645) (lf 1135014319085289502) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622837) (lf 1008922876306948140) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194654) (lf 84671522357256) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358969569) (lf 130852622024736) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 2751668233) (lf 3424565) (lf 130856648556636) (lf 2751668233)) (node (lf 3557138473) (lf 123159665205334) (lf 3557138473) (lf 3557138473)) (node (lf 141300197744817) (lf 990890333439754248) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104396091627) (lf 8117360102938608271372) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 3391845) (lf 14161191059) (lf 14161191059)) (node (lf 15906218125) (lf 138554572406908) (lf 15906218125) (lf 15906218125)) (node (lf 6375989319) (lf 87966299349024) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 8781541969884674048014) (lf 1859763) (lf 1859763))) (node (node (lf 828750302635262088) (lf 16107307075) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 417811) (lf 1117015863360159772) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 122053777408080) (lf 14967070931) (lf 14967070931)) (node (lf 14020088513050675347548) (lf 8191147086930162090010) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 86440483642843358226989070) (lf 1116985074618228776) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1532059) (lf 9297996781644673400884) (lf 1532059) (lf 1532059)) (node (lf 15504023779) (lf 9127362568) (lf 15504023779) (lf 15504023779)) (node (lf 9482770506747171569856) (lf 8781541988576371720240) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 548883) (lf 3211535) (lf 655428) (lf 548883)) (node (lf 8191210140627843104918) (lf 123158389964846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980123805) (lf 1135030265627770964) (lf 16980123805) (lf 16980123805)) (node (lf 131407143526599) (lf 130851011411976) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988891270258698) (lf 3547567) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11745419427) (lf 1144039662764933220) (lf 11745419427) (lf 11745419427)) (node (lf 6778691653) (lf 693632411363393550) (lf 6778691653) (lf 6778691653)) (node (lf 140203907735787) (lf 1152998479011381260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190661) (lf 3424627) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819226767) (lf 9150422813661565763608) (lf 12819226767) (lf 12819226767)) (node (lf 8043744303020015894674) (lf 1112511165563125808) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443547861) (lf 8117261028144852451348) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888236557) (lf 878288799225069596) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564857) (lf 1117015863494377502) (lf 1564857) (lf 1564857)) (node (lf 8265136760400524181660) (lf 630578719186059272) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023726687) (lf 130852219371546) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4630585349) (lf 3277083) (lf 999907975236288582) (lf 4630585349)) (node (lf 88521357598865) (lf 1135014320561684532) (lf 88521357598865) (lf 88521357598865)) (node (lf 4228341791) (lf 135801497608240) (lf 4228341791) (lf 4228341791)) (node (lf 136355549855912) (lf 666609715228344332) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 783713206245908614) (lf 3342667) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12416589993) (lf 1026906486611935260) (lf 12416589993) (lf 12416589993)) (node (lf 5436399625) (lf 693635714461679636) (lf 5436399625) (lf 5436399625)) (node (lf 16175194289) (lf 6493947546356924235790) (lf 16175194289) (lf 16175194289))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 1369129474381414440) (lf 6641584557038233780252) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 134154714497172) (lf 135804450734148) (lf 134154714497172) (lf 134154714497172)) (node (lf 17249018101) (lf 891794094777991188) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361557) (lf 1144021518205829148) (lf 10537361557) (lf 10537361557)) (node (lf 3825639465) (lf 9371810772940340330536) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862871) (lf 5682263782215928414216) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881518900173848766) (lf 1062937480237973536) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4764852231) (lf 3375401) (lf 15972810832) (lf 4764852231)) (node (lf 8265006124671624773784) (lf 1116999922857476160) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862583857) (lf 74771354509320) (lf 70922862583857) (lf 70922862583857)) (node (lf 1925347) (lf 6493974566855176880140) (lf 1925347) (lf 1925347))) (node (node (lf 720655664502898824) (lf 3195229) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7315267629) (lf 123158188392512) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 84667764465690) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 891790796243107854) (lf 2023669) (lf 2023669))) (node (node (lf 88520954929301) (lf 107213659177000) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030800529) (lf 7822257242551085383708) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076798001593970114710) (lf 999907980940656710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816747) (lf 129752305074196) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 878300894658461736) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 1135030262943416364) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490653) (lf 720650712538939400) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358772929) (lf 8781650066171335786528) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 84122371432581) (lf 3408183) (lf 130857722298476) (lf 84122371432581)) (node (lf 6778429485) (lf 1135024766928781398) (lf 6778429485) (lf 6778429485)) (node (lf 17248559289) (lf 806241099718197260) (lf 17248559289) (lf 17248559289)) (node (lf 132507057627309) (lf 76971183210508) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (node (lf 61026049777679) (lf 6346382606463792283672) (lf 61026049777679) (lf 61026049777679)) (node (lf 6375989263) (lf 12013797408) (lf 6375989263) (lf 6375989263)) (node (lf 8389599349) (lf 999877188910710798) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738740763) (lf 139651064135806) (lf 50031738740763) (lf 50031738740763)) (node (lf 1466515) (lf 1144046257217454108) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 140754065293392) (lf 16846119067) (lf 16846119067)) (node (lf 17249050875) (lf 10335322138) (lf 17249050875) (lf 17249050875))) (node (node (lf 88521357615247) (lf 878297596391964716) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 1117015864970772532) (lf 16845856923) (lf 16845856923)) (node (lf 7315693667) (lf 1152996279988027400) (lf 7315693667) (lf 7315693667)) (node (lf 3162371) (lf 1071953475720052784) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 14764703812) (lf 1335429)) (node (lf 1318945) (lf 1116999921649516590) (lf 1318945) (lf 1318945)) (node (lf 864793395117523100) (lf 131956429471830) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 16711999717) (lf 8781641045777941495816) (lf 16711999717) (lf 16711999717))) (node (node (lf 774704907479523460) (lf 3260741) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503515783) (lf 1144040762276560998) (lf 15503515783) (lf 15503515783)) (node (lf 6912925767) (lf 78073312083982) (lf 6912925767) (lf 6912925767)) (node (lf 140203907735727) (lf 130851279847436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283269) (lf 3375481) (lf 117110136283269) (lf 117110136283269)) (node (lf 131404458745999) (lf 131956428963864) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 108863664209988) (lf 46734814781461) (lf 46734814781461)) (node (lf 991351) (lf 9445426601454356086804) (lf 991351) (lf 991351))) (node (node (lf 51129237069837) (lf 878300893853155356) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564851) (lf 1144046257351671838) (lf 1564851) (lf 1564851)) (node (lf 9298167940976408625308) (lf 8117197971152999383048) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634616894) (lf 8781650062872800903194) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 172037) (lf 3490077) (lf 120959567364166) (lf 172037)) (node (lf 123705863954577) (lf 123158390063162) (lf 123705863954577) (lf 123705863954577)) (node (lf 8523341855) (lf 2023475) (lf 8523341855) (lf 8523341855)) (node (lf 7315742819) (lf 8191020978444014092300) (lf 7315742819) (lf 7315742819))) (node (node (lf 927837191354310790) (lf 3260753) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11745468579) (lf 131951999713310) (lf 11745468579) (lf 11745468579)) (node (lf 745551) (lf 135799618699284) (lf 745551) (lf 745551)) (node (lf 141303419347121) (lf 84671925010446) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671546503) (lf 3383707) (lf 10671546503) (lf 10671546503)) (node (lf 97318524493969) (lf 1008898685977034780) (lf 97318524493969) (lf 97318524493969)) (node (lf 52232641470535) (lf 130853897093188) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523849851) (lf 999880487445495828) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832345243) (lf 878304192522305566) (lf 14832345243) (lf 14832345243)) (node (lf 4362543129) (lf 1117015864165466152) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612375) (lf 666607517010395144) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841345) (lf 10738073632) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355786375) (lf 3440943) (lf 1071977664975962192) (lf 13355786375)) (node (lf 319523) (lf 123159530078219) (lf 319523) (lf 319523)) (node (lf 11806492703664705568816) (lf 1112497968739041288) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 59930565189677) (lf 8117288045344570212364) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 792721505079361672) (lf 3162463) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879686285) (lf 123159664787542) (lf 11879686285) (lf 11879686285)) (node (lf 15906611405) (lf 990890334647713818) (lf 15906611405) (lf 15906611405)) (node (lf 2007219) (lf 999877188910612494) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349909) (lf 107214464483380) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855234388183685070992) (lf 1080966175619760156) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8255168603) (lf 655411) (lf 8255168603) (lf 8255168603)) (node (lf 2072701) (lf 720660607338283034) (lf 2072701) (lf 2072701))) (node (node (lf 18144022421519) (lf 878307491728326696) (lf 18144022421519) (lf 18144022421519)) (node (lf 1531963) (lf 1008905284254859310) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 8707583853505326350344) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224686305) (lf 990888681219326000) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 6198790635083801870468) (lf 3522871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10773348923201055637508) (lf 16107962379) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 106115288670369) (lf 891811141905858572) (lf 106115288670369) (lf 106115288670369)) (node (lf 8855504637150434525356) (lf 1062926485121695756) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46731190542357) (lf 3195245) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943850287122137102) (lf 1008892088638734360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893165199) (lf 891809487940640816) (lf 13893165199) (lf 13893165199)) (node (lf 8389566565) (lf 120955809267726) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957988797898440714) (lf 878297595049787416) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12416622741) (lf 1080958479172468766) (lf 12416622741) (lf 12416622741)) (node (lf 68725718556701) (lf 16577708126) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 1071941381092048922) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606352326807) (lf 123158389948460) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980123835) (lf 1035951072080609338) (lf 16980123835) (lf 16980123835)) (node (lf 15906676963) (lf 8191246156226359771144) (lf 15906676963) (lf 15906676963)) (node (lf 3514795) (lf 130853695766576) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 108857020432452) (lf 155653)) (node (lf 105014032031887) (lf 131954482970668) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980074669) (lf 9298276008120105762874) (lf 16980074669) (lf 16980074669)) (node (lf 13208400238163494748198) (lf 990866690986868744) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 756688309946753156) (lf 3506491) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3154452519) (lf 138553498501187) (lf 3154452519) (lf 3154452519)) (node (lf 565315) (lf 16577036300) (lf 565315) (lf 565315)) (node (lf 69826438324271) (lf 8191246158425383026700) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83418980840616371454885892) (lf 3211631) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97318524477583) (lf 1080950782188306456) (lf 97318524477583) (lf 97318524477583)) (node (lf 22549241934) (lf 12013928496) (lf 22549241934) (lf 22549241934)) (node (lf 16980582645) (lf 8781650056275731136526) (lf 16980582645) (lf 16980582645))) (node (node (lf 837756402579759250) (lf 963877532842246168) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 466967) (lf 1008908581716049950) (lf 466967) (lf 466967)) (node (lf 1567320846287667228) (lf 17180917879) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 17249050845) (lf 990876586591518746) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1335443) (lf 3408153) (lf 999920069864292420) (lf 1335443)) (node (lf 1297054836638056472) (lf 954870335466537012) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 1135012671294636188) (lf 136355549806712) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 16712081637) (lf 7305550241306580729868) (lf 16712081637) (lf 16712081637))) (node (node (lf 1171471) (lf 3408201) (lf 1171471) (lf 1171471)) (node (lf 3288670217) (lf 1144050657881211000) (lf 3288670217) (lf 3288670217)) (node (lf 1035945575865442498) (lf 135799216144398) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9372026984762365821102) (lf 8707863078881247084556) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416622121) (lf 6862900449926877265948) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262509879316) (lf 7986610244) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2089207) (lf 8117288049742616723476) (lf 2089207) (lf 2089207))) (node (node (lf 10478164982626875818004) (lf 123155771842588) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 2023615) (lf 9150395800859894513704) (lf 2023615) (lf 2023615)) (node (lf 12913288357382577635406) (lf 5903597689503081414664) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 141304358887615) (lf 8191147090228696973344) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10000375941) (lf 3211553) (lf 8191345269503022563398) (lf 10000375941)) (node (lf 123705863938193) (lf 1144021520219095098) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325103) (lf 666607515064238088) (lf 12819325103) (lf 12819325103)) (node (lf 16040960235) (lf 693631313797922828) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015049) (lf 3490133) (lf 97316511015049) (lf 97316511015049)) (node (lf 102266259734690) (lf 131953073455150) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695949) (lf 720660606197432346) (lf 1695949) (lf 1695949)) (node (lf 958515) (lf 792711604306575374) (lf 958515) (lf 958515))) (node (node (lf 31338296188949) (lf 107215269134347) (lf 31338296188949) (lf 31338296188949)) (node (lf 97318390276241) (lf 9297933718055750565916) (lf 97318390276241) (lf 97318390276241)) (node (lf 122609976631447) (lf 135802974240838) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523833435) (lf 9932767252) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506840682637) (lf 1026927928028200990) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526453) (lf 1080959579623637036) (lf 12953526453) (lf 12953526453)) (node (lf 140202699514015) (lf 693629113969360904) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304359002353) (lf 120957017227296) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13356032135) (lf 3326257) (lf 1153052355081388112) (lf 13356032135)) (node (lf 3557105699) (lf 1117009268907638868) (lf 3557105699) (lf 3557105699)) (node (lf 12953575585) (lf 9127780360) (lf 12953575585) (lf 12953575585)) (node (lf 1639378441399517228) (lf 7305703363693911605260) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 5570256915) (lf 3514795) (lf 5570256915) (lf 5570256915)) (node (lf 11879686285) (lf 139653010292862) (lf 11879686285) (lf 11879686285)) (node (lf 6376005711) (lf 98417028661280) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 108861181181966) (lf 2056403) (lf 2056403))) (node (node (lf 828750302635278484) (lf 125357412974692) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 434227) (lf 1026943870812586012) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 120958292295760) (lf 14832853203) (lf 14832853203)) (node (lf 14020102025499227619436) (lf 792718202181648410) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 52228882915343) (lf 1035935127954047016) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564859) (lf 1144046258425413678) (lf 1564859) (lf 1564859)) (node (lf 6913040483) (lf 8781442887394336833544) (lf 6913040483) (lf 6913040483)) (node (lf 141303419248833) (lf 108863462883376) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 155655) (lf 3293453) (lf 1062958370958917700) (lf 155655)) (node (lf 122608365592719) (lf 878300895061114926) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980123829) (lf 1144046259633373248) (lf 16980123829) (lf 16980123829)) (node (lf 16040911047) (lf 120955406614536) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 11745435815) (lf 131956697751652) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 1071955127001006092) (lf 1630403) (lf 1630403)) (node (lf 13503516619794991923246) (lf 999876089399083020) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 86321931657349) (lf 3482023) (lf 86321931657349) (lf 86321931657349)) (node (lf 131403519221903) (lf 6862999526919656341528) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 1112510066051481648) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 7305604288900155785236) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952621714) (lf 1116999920173121560) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 516119) (lf 1080980469405351966) (lf 516119) (lf 516119)) (node (lf 139103322218653) (lf 5239505895649074839560) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980484317) (lf 120956614574106) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 872488965) (lf 3522841) (lf 1153052355081388100) (lf 872488965)) (node (lf 88521357631641) (lf 1035935128759353396) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592287) (lf 1135043461646352504) (lf 4362592287) (lf 4362592287)) (node (lf 136355549855972) (lf 8781289767206029213708) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 87420906365063) (lf 3244363) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879653543) (lf 954846693550620696) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 990869989521514510) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141303419363565) (lf 666610815545278478) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838675991) (lf 3375485) (lf 5838675991) (lf 5838675991)) (node (lf 1369121227842879528) (lf 1080950782456741916) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134155184283858) (lf 974916) (lf 134155184283858) (lf 134155184283858)) (node (lf 13872528070710259515448) (lf 96766955749396) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805813403) (lf 131954482839580) (lf 10805813403) (lf 10805813403)) (node (lf 9076653869361316282518) (lf 9371783751342576058408) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658223678075989245982) (lf 78074452492296) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 9445881521099734106334) (lf 10737975328) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 14764703824) (lf 4764803079)) (node (lf 123708011454617) (lf 1026927930309902400) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325167) (lf 720650710592782344) (lf 17114325167) (lf 17114325167)) (node (lf 16040943843) (lf 8707556834106585333772) (lf 16040943843) (lf 16040943843))) (node (node (lf 97317584773261) (lf 3490135) (lf 97317584773261) (lf 97317584773261)) (node (lf 128655344124066) (lf 1116991673299042356) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695939) (lf 135800021352474) (lf 1695939) (lf 1695939)) (node (lf 811059) (lf 8117360104038119899150) (lf 811059) (lf 811059))) (node (node (lf 10330428896601853558792) (lf 85771571191836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833297) (lf 6862999529118679597084) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553951382) (lf 990900775847247923) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 1071938082557263892) (lf 16980599019) (lf 16980599019))) (node (node (lf 14832345237) (lf 1144021518340046878) (lf 14832345237) (lf 14832345237)) (node (lf 12953526441) (lf 1080980470344876076) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161129118) (lf 8191047997842755108872) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358969537) (lf 140748226822176) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 9740061028098481635332) (lf 3506485) (lf 140752253354076) (lf 9740061028098481635332)) (node (lf 6778363945) (lf 1026938375871692886) (lf 6778363945) (lf 6778363945)) (node (lf 141300197744801) (lf 1071955126732570632) (lf 141300197744801) (lf 141300197744801)) (node (lf 139104396091621) (lf 8191147079233580695564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 139654084034686) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 98417028759584) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 9445624756539425865742) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 16107724944) (lf 1269787) (lf 1269787)) (node (lf 1482931) (lf 1135030261869674524) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 135804584968272) (lf 16846151899) (lf 16846151899)) (node (lf 14020102025498824900700) (lf 8781442897289941483546) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 86441664369572614550798358) (lf 1116999921246863400) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2056379) (lf 1008922876843819060) (lf 2056379) (lf 2056379)) (node (lf 15369789603) (lf 990866690986770440) (lf 15369789603) (lf 15369789603)) (node (lf 9482770506746634698944) (lf 11811815472) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 120952453726276) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 1026927929101942830) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12148121757) (lf 1117024663211278420) (lf 12148121757) (lf 12148121757)) (node (lf 131407143297191) (lf 140746616209416) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652997285959254020) (lf 3178821) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15503515811) (lf 131956831969382) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 806241099852414990) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203907735783) (lf 120955675049996) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235077) (lf 3506547) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 1008911879848329240) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1062947930162167856) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 8191048004439824875540) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521691) (lf 878294296783290396) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515687) (lf 1135030262003892254) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344028) (lf 7305541231908302716936) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023726655) (lf 8191345245313766752282) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1409392645) (lf 3326235) (lf 1062958370958999622) (lf 1409392645)) (node (lf 106113677910169) (lf 1144021519816441908) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341883) (lf 98418102820912) (lf 8523341883) (lf 8523341883)) (node (lf 136355549839528) (lf 666609716033650700) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 927828394321764486) (lf 3178833) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11879653513) (lf 131951865495580) (lf 11879653513) (lf 11879653513)) (node (lf 5436383241) (lf 792714901700608020) (lf 5436383241) (lf 5436383241)) (node (lf 141303419363505) (lf 693632412504244238) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429659287) (lf 3473789) (lf 14429659287) (lf 14429659287)) (node (lf 97318524526737) (lf 6862945485923151052828) (lf 97318524526737) (lf 97318524526737)) (node (lf 1098999269653364884) (lf 122052099473459) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018041) (lf 81369229721620) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230805) (lf 878294296917508126) (lf 121506572230805) (lf 121506572230805)) (node (lf 3825639449) (lf 1008922876038512680) (lf 3825639449) (lf 3825639449)) (node (lf 123710025162911) (lf 5903624711100845686792) (lf 123710025162911) (lf 123710025162911)) (node (lf 9408965512754617893054) (lf 1071944679626932256) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 17180917840) (lf 9597689991)) (node (lf 8265006124671624773776) (lf 1135014321366990912) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 70922862534689) (lf 98415418048520) (lf 70922862534689) (lf 70922862534689)) (node (lf 2056427) (lf 720652910756888588) (lf 2056427) (lf 2056427))) (node (node (lf 792713258540826760) (lf 3244381) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 59926672416781) (lf 131954281414720) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925315) (lf 10335182874) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 78070694838286) (lf 2056437) (lf 2056437))) (node (node (lf 84122774184073) (lf 94567664214060) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607889) (lf 1008908581581832220) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794139) (lf 1062958375723958342) (lf 1794139) (lf 1794139)) (node (lf 17114816731) (lf 130851816718356) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022454287) (lf 878304193193394216) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 1117024660526923820) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212065) (lf 87970057289736) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304224751857) (lf 891809487940780080) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 92918464454789) (lf 3424567) (lf 140753327095916) (lf 92918464454789)) (node (lf 6778429445) (lf 1144031966183538774) (lf 6778429445) (lf 6778429445)) (node (lf 12953460897) (lf 76970377764876) (lf 12953460897) (lf 12953460897)) (node (lf 139104127590573) (lf 9395798028) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29138736029715) (lf 3539303) (lf 29138736029715) (lf 29138736029715)) (node (lf 61027123585039) (lf 6641530511643681980440) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731087) (lf 990879885126164512) (lf 7449731087) (lf 7449731087)) (node (lf 8121131109) (lf 1062927584633421838) (lf 8121131109) (lf 8121131109))) (node (node (lf 85231410240267290920763402) (lf 878287699444989976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1482805) (lf 1008898686111252510) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 14764703795) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 990876586591420442) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 105014166282395) (lf 878300894926897196) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953542837) (lf 1135030263480287284) (lf 12953542837) (lf 12953542837)) (node (lf 7852630117) (lf 891787498379329544) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 120958090969136) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 14898937924) (lf 1597573)) (node (lf 18144022470681) (lf 1135014320159031342) (lf 18144022470681) (lf 18144022470681)) (node (lf 1135012671697354924) (lf 9150621006130030886998) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 15504023721) (lf 8781650052977196253192) (lf 15504023721) (lf 15504023721))) (node (node (lf 918820095555379332) (lf 3342661) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8486285992611741450374) (lf 136355549569144) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839052807) (lf 135799216046094) (lf 5839052807) (lf 5839052807)) (node (lf 140203773452463) (lf 140746884644876) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6641530511650192507012) (lf 3408249) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715618958) (lf 1117015863091724312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327672045637) (lf 108859637678148) (lf 64327672045637) (lf 64327672045637)) (node (lf 1040503) (lf 6493974571253223391252) (lf 1040503) (lf 1040503))) (node (node (lf 18143888187405) (lf 878304192388087836) (lf 18143888187405) (lf 18143888187405)) (node (lf 1466535) (lf 8412490009113151242280) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 8190984947447971807240) (lf 1826911) (lf 1826911)) (node (lf 141304358985967) (lf 792721499911225376) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 122059079008326) (lf 4630683653)) (node (lf 123708011454623) (lf 1026927929907249210) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 1466487) (lf 12953575611) (lf 12953575611)) (node (lf 8255283307) (lf 8781316788803793485836) (lf 8255283307) (lf 8255283307))) (node (node (lf 79724190736521) (lf 3293521) (lf 79724190736521) (lf 79724190736521)) (node (lf 12550791341) (lf 131952670801960) (lf 12550791341) (lf 12550791341)) (node (lf 876623) (lf 81369229582356) (lf 876623) (lf 876623)) (node (lf 17248952497) (lf 720654010268516366) (lf 17248952497) (lf 17248952497))) (node (node (lf 14429708439) (lf 3441023) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849705) (lf 9150341751067296202780) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248672278) (lf 140746078847027) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615723) (lf 1071938082557165588) (lf 8389615723) (lf 8389615723))) (node (node (lf 88521223348365) (lf 878307491057238046) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120705081) (lf 1135030262674980904) (lf 8120705081) (lf 8120705081)) (node (lf 122610245099679) (lf 81372987424776) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023808577) (lf 990879885126402080) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10134610055) (lf 3457327) (lf 1153042459476590672) (lf 10134610055)) (node (lf 811043) (lf 123159530987604) (lf 811043) (lf 811043)) (node (lf 11806492703664705568800) (lf 98415418146824) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68726792478765) (lf 8191075021639542636556) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1204243) (lf 3211615) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 125359359131748) (lf 15906250925) (lf 15906250925)) (node (lf 14832738445) (lf 999883785980239898) (lf 14832738445) (lf 14832738445)) (node (lf 2056439) (lf 1062927584633323534) (lf 2056439) (lf 2056439))) (node (node (lf 101715094446217) (lf 107214867136570) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497320592) (lf 9150422815860589019164) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087579) (lf 1466448) (lf 6376087579) (lf 6376087579)) (node (lf 70926889607277) (lf 87971265249306) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 52229017165847) (lf 954870334661230632) (lf 52229017165847) (lf 52229017165847)) (node (lf 1414164371814629402) (lf 1008908582789791790) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709958095008) (lf 8781370829800298774536) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224686273) (lf 999895880608284720) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 684626317392527492) (lf 3359035) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10773348927599102148612) (lf 16107962435) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 141300197695665) (lf 1112497969007476748) (lf 141300197695665) (lf 141300197695665)) (node (lf 9298240007368015970476) (lf 1071933684510654476) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801155093) (lf 3244397) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 9150287705672744402968) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 96762392371248) (lf 16040845519) (lf 16040845519)) (node (lf 8389566549) (lf 122055320911886) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957989897410068490) (lf 878300893584719896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16443154581) (lf 1008901984646184990) (lf 16443154581) (lf 16443154581)) (node (lf 1567320846287716436) (lf 15839158380) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141304224719069) (lf 1153006175592677402) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014166282383) (lf 1026927928967725100) (lf 105014166282383) (lf 105014166282383)) (node (lf 12550840493) (lf 131956429242426) (lf 12550840493) (lf 12550840493)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 140749300564016) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 13288128580) (lf 286725)) (node (lf 122606218076303) (lf 1116999921515298860) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980074653) (lf 131956429291584) (lf 16980074653) (lf 16980074653)) (node (lf 13208400242012120989734) (lf 999873890375827464) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 106507) (lf 3522875) (lf 106507) (lf 106507)) (node (lf 6912548903) (lf 138553499082876) (lf 6912548903) (lf 6912548903)) (node (lf 581699) (lf 1112510063635562508) (lf 581699) (lf 581699)) (node (lf 69826438291503) (lf 8781541968785162420236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403519221927) (lf 6346436649659320827928) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 16577331248) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 5903651739295679725588) (lf 16712114405) (lf 16712114405))) (node (node (lf 981871590655615122) (lf 123158389784600) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516147) (lf 9150422816960100646942) (lf 516147) (lf 516147)) (node (lf 139103053766869) (lf 1112518865097424988) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 999883785980477466) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3424537) (lf 1062970465587003460) (lf 1597587)) (node (lf 1297071879269629980) (lf 963877534721294388) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1564735) (lf 138554573062268) (lf 1564735) (lf 1564735)) (node (lf 16175112361) (lf 639588118269378572) (lf 16175112361) (lf 16175112361))) (node (node (lf 9961593097067773902854) (lf 3457353) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3825541129) (lf 1144052856904466556) (lf 3825541129) (lf 3825541129)) (node (lf 963883583311200390) (lf 9529876494) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9372026984762097385646) (lf 8781650055176219508748) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957885309060) (lf 3539321) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605737) (lf 7895918118056491204636) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308434414017740820) (lf 16576544836) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023655) (lf 8781370836397368541204) (lf 2023655) (lf 2023655))) (node (node (lf 10478164982626875817996) (lf 123158389817372) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1368215) (lf 7084387486198430908456) (lf 1368215) (lf 1368215)) (node (lf 12913148743045081579550) (lf 639585918440816648) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 141304358756543) (lf 8707655924293503942688) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 81373256810629) (lf 3277089) (lf 8781641079862801956934) (lf 81373256810629)) (node (lf 123708011454621) (lf 954870336271843392) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 806225706286743560) (lf 12819325087) (lf 12819325087)) (node (lf 15906726115) (lf 84671790792716) (lf 15906726115) (lf 15906726115))) (node (node (lf 97317584773263) (lf 3359063) (lf 97317584773263) (lf 97317584773263)) (node (lf 128654538801314) (lf 837768496401563700) (lf 128654538801314) (lf 128654538801314)) (node (lf 1679555) (lf 792718200235491354) (lf 1679555) (lf 1679555)) (node (lf 1007715) (lf 7305703364793423233038) (lf 1007715) (lf 1007715))) (node (node (lf 84626873552489231146975240) (lf 125357412614155) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030833321) (lf 6862972507520915324956) (lf 132503030833321) (lf 132503030833321)) (node (lf 118211661586583) (lf 13288128563) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523833403) (lf 990873288056635412) (lf 8523833403) (lf 8523833403))) (node (node (lf 14832378013) (lf 131954482855966) (lf 14832378013) (lf 14832378013)) (node (lf 12416622761) (lf 7822284272944942678060) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194702) (lf 7305604282303086018568) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304359002337) (lf 122056528871456) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 7305658333200028598407) (lf 3375413) (lf 122060555403356) (lf 7305658333200028598407)) (node (lf 6778331171) (lf 1135023667417153620) (lf 6778331171) (lf 6778331171)) (node (lf 17248559295) (lf 16577003528) (lf 17248559295) (lf 17248559295)) (node (lf 13429788191944845590572) (lf 792710505600253964) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10134659219) (lf 3342691) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 131956697333860) (lf 15906250925) (lf 15906250925)) (node (lf 7449747535) (lf 135800424005664) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 8117459183229922230286) (lf 2056371) (lf 2056371))) (node (node (lf 828746454143238280) (lf 126456924602470) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 483379) (lf 1035951070067343388) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 122052099571763) (lf 16846135515) (lf 16846135515)) (node (lf 14020102025499227619420) (lf 96767358402586) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52228882882575) (lf 131954482937896) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325083) (lf 1008908583192444980) (lf 12819325083) (lf 12819325083)) (node (lf 7181492323) (lf 891787497708224520) (lf 7181492323) (lf 7181492323)) (node (lf 9482770506747171700960) (lf 8117459201921619902512) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 286727) (lf 3326221) (lf 1071965570347876420) (lf 286727)) (node (lf 7010483411371519295630) (lf 878307492130979886) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953428125) (lf 1026943874570682452) (lf 12953428125) (lf 12953428125)) (node (lf 16040911015) (lf 122054918258696) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206980094170578948) (lf 3440961) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11342766215) (lf 1117018065000661092) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 1112519959240359948) (lf 1728707) (lf 1728707)) (node (lf 13503584176538449985582) (lf 1062926485121794060) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 99516339658901) (lf 3359091) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745419407) (lf 1008905282778464280) (lf 11745419407) (lf 11745419407)) (node (lf 14698602707) (lf 999895880608145456) (lf 14698602707) (lf 14698602707)) (node (lf 16980549845) (lf 693635711844433940) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 1135014318682636312) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 1008923974879068190) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053717661) (lf 5682227753418909384712) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 122056126218266) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409359877) (lf 3162395) (lf 13288210502) (lf 1409359877)) (node (lf 88521357631633) (lf 131954483036212) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523358271) (lf 1144050660901109880) (lf 8523358271) (lf 8523358271)) (node (lf 131956832239784) (lf 5682263784414951669772) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 96217938927759) (lf 3260747) (lf 96217938927759) (lf 96217938927759)) (node (lf 11342766217) (lf 954848892573876252) (lf 11342766217) (lf 11342766217)) (node (lf 5436399685) (lf 693635709898276884) (lf 5436399685) (lf 5436399685)) (node (lf 132507192107185) (lf 81373390077966) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838725143) (lf 3391869) (lf 5838725143) (lf 5838725143)) (node (lf 1369129474381430828) (lf 6346436651858344083484) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 120960574963860) (lf 2023492) (lf 120960574963860) (lf 120960574963860)) (node (lf 1693419988264583224) (lf 8191147083631627206676) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 121506840682651) (lf 1116999920441557020) (lf 121506840682651) (lf 121506840682651)) (node (lf 1515577) (lf 9150449844055423057960) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 8117206978352254140424) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106302) (lf 990879885126303776) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1543626759) (lf 3309861) (lf 14898937936) (lf 1543626759)) (node (lf 123708011454609) (lf 1035935129564659776) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325151) (lf 792708304630841352) (lf 17114325151) (lf 17114325151)) (node (lf 16846282987) (lf 8781343810401557757964) (lf 16846282987) (lf 16846282987))) (node (node (lf 97317584773257) (lf 3490139) (lf 97317584773257) (lf 97317584773257)) (node (lf 1417261) (lf 123157785739322) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 891797393312735258) (lf 1794255) (lf 1794255)) (node (lf 679987) (lf 8191147080333092323342) (lf 679987) (lf 679987))) (node (node (lf 10330428900450345598984) (lf 107212853870620) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751733905) (lf 1008905283046899740) (lf 106114751733905) (lf 106114751733905)) (node (lf 1108003719927611542) (lf 990900781685899334) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980599003) (lf 1153002877057892372) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345229) (lf 878296496611885096) (lf 14832345229) (lf 14832345229)) (node (lf 12953526425) (lf 9150539918246993887276) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918370892693662) (lf 8781343808202534502408) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358904033) (lf 8191345248612301635616) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 84122371432583) (lf 3522869) (lf 129757271130206) (lf 84122371432583)) (node (lf 6778429481) (lf 131955758227542) (lf 6778429481) (lf 6778429481)) (node (lf 12953526449) (lf 1112519958971924488) (lf 12953526449) (lf 12953526449)) (node (lf 132507057823917) (lf 8781442889593360089100) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161240211) (lf 3359079) (lf 14161240211) (lf 14161240211)) (node (lf 26941189316623) (lf 5829873772398985314328) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181903) (lf 87968916832288) (lf 5302181903) (lf 5302181903)) (node (lf 9224480056518695862450) (lf 9530114062) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437673631771) (lf 136352529252472) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532083) (lf 1117024659453181980) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 130853897093200) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768237) (lf 891797393312874522) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86441664369572614550765582) (lf 1135014319756378152) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16845856923) (lf 1035951071677956148) (lf 16845856923) (lf 16845856923)) (node (lf 8634112179769926238370) (lf 999873890375729160) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9482770504547611443392) (lf 990888681219424304) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 122052099571780) (lf 1106053)) (node (lf 8191210140627843072142) (lf 1035935128356700206) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 16980025517) (lf 1135039061720793172) (lf 16980025517) (lf 16980025517)) (node (lf 9076870067985174806694) (lf 8191345235418162102280) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293082253) (lf 3195205) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419399) (lf 1117019164512288870) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 1112485874513608718) (lf 1630279) (lf 1630279)) (node (lf 132507192058031) (lf 122055186694156) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452239) (lf 1008923974476415000) (lf 16040452239) (lf 16040452239)) (node (lf 51132995625029) (lf 1071955129416925232) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443416757) (lf 8707556838504631844884) (lf 16443416757) (lf 16443416757))) (node (node (lf 15944730714125) (lf 878296495806578716) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515671) (lf 1144037461258649630) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811278492) (lf 630578719991365640) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70927023595583) (lf 8781641055673546145818) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 106501) (lf 3375389) (lf 1071965570347958342) (lf 106501)) (node (lf 123705863954585) (lf 878307492936286266) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228243487) (lf 135802974158899) (lf 4228243487) (lf 4228243487)) (node (lf 1925227) (lf 81373255860236) (lf 1925227) (lf 1925227))) (node (node (lf 927837190414786694) (lf 3211601) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416524425) (lf 774706006990356510) (lf 12416524425) (lf 12416524425)) (node (lf 180325276237892) (lf 806241100255068180) (lf 180325276237892) (lf 180325276237892)) (node (lf 17248952557) (lf 7305604285601620901902) (lf 17248952557) (lf 17248952557))) (node (node (lf 10671546515) (lf 3539325) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849709) (lf 7084306414808068325404) (lf 132503030849709) (lf 132503030849709)) (node (lf 134155184283796) (lf 122057803939908) (lf 134155184283796) (lf 134155184283796)) (node (lf 1153058410315284664) (lf 9932668948) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361549) (lf 878296495940796446) (lf 10537361549) (lf 10537361549)) (node (lf 8120639541) (lf 1080980470076440616) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862863) (lf 666607516205088776) (lf 140202833862863) (lf 140202833862863)) (node (lf 2105473) (lf 891800692518862880) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3522857) (lf 999920069864292432) (lf 10134560903)) (node (lf 8265006124671490523280) (lf 1144021520621748288) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 70922862469153) (lf 135798813392904) (lf 70922862469153) (lf 70922862469153)) (node (lf 1941613) (lf 720652911562194956) (lf 1941613) (lf 1941613))) (node (node (lf 792721505079378060) (lf 3277149) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 7315234829) (lf 123159530569812) (lf 7315234829) (lf 7315234829)) (node (lf 1925339) (lf 12013748250) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 9530015758) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929289) (lf 107213927612460) (lf 88520954929289) (lf 88520954929289)) (node (lf 7084346957107568115856) (lf 8412553052910864777244) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376104027) (lf 1071965574978715718) (lf 6376104027) (lf 6376104027)) (node (lf 17114816699) (lf 8191345242015231868948) (lf 17114816699) (lf 17114816699))) (node (node (lf 34636831121435) (lf 864783491727163403) (lf 34636831121435) (lf 34636831121435)) (node (lf 16711622809) (lf 1135039059036438572) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 8117288043145546956808) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224751841) (lf 96762392510512) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 92919001325701) (lf 3473719) (lf 140753461313646) (lf 92919001325701)) (node (lf 10773132750418941853700) (lf 125359359549540) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 17248559281) (lf 98415686483980) (lf 17248559281) (lf 17248559281)) (node (lf 9298240007368016167116) (lf 990868890010025996) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46732801122323) (lf 3391851) (lf 46732801122323) (lf 46732801122323)) (node (lf 11142112670088899641358) (lf 6862891440528599253016) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972615) (lf 98418102403120) (lf 14966972615) (lf 14966972615)) (node (lf 8121131093) (lf 1071934784022380558) (lf 8121131093) (lf 8121131093))) (node (node (lf 85232590831888008332066826) (lf 878294296514854936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825639445) (lf 1080956280149180446) (lf 3825639445) (lf 3825639445)) (node (lf 1810525) (lf 14765416540) (lf 1810525) (lf 1810525)) (node (lf 16980599021) (lf 999883785980379162) (lf 16980599021) (lf 16980599021))) (node (node (lf 122606352326811) (lf 878307491996762156) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953542829) (lf 8412670162993851039802) (lf 12953542829) (lf 12953542829)) (node (lf 7315693637) (lf 108860778528776) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 122057602613296) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 15838576708) (lf 1204359)) (node (lf 35736342749213) (lf 1144021519413788718) (lf 35736342749213) (lf 35736342749213)) (node (lf 1135012671697354908) (lf 131956697989220) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 16712081639) (lf 9445804897225986129928) (lf 16712081639) (lf 16712081639))) (node (node (lf 918828891648401540) (lf 3162439) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1384489) (lf 138554572824700) (lf 1384489) (lf 1384489)) (node (lf 6912794631) (lf 891811142040076302) (lf 6912794631) (lf 6912794631)) (node (lf 9372026984762366017742) (lf 8191345237617185357836) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7822122132367603810436) (lf 3424633) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 1135030261601239064) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 135802974158916) (lf 51132995510293) (lf 51132995510293)) (node (lf 974951) (lf 720657308803399700) (lf 974951) (lf 974951))) (node (node (lf 51129505521685) (lf 878307490923020316) (lf 51129505521685) (lf 51129505521685)) (node (lf 1466519) (lf 6862999535715749363752) (lf 1466519) (lf 1466519)) (node (lf 69825364451415) (lf 8707493781512778776584) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358985951) (lf 7305703374689027883040) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 565253) (lf 3440927) (lf 129755660517446) (lf 565253)) (node (lf 88521223381137) (lf 131954483085370) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953575599) (lf 135804450734131) (lf 12953575599) (lf 12953575599)) (node (lf 7449960547) (lf 5903651734897633214476) (lf 7449960547) (lf 7449960547))) (node (node (lf 88520417992845) (lf 3342673) (lf 88520417992845) (lf 88520417992845)) (node (lf 15772016813) (lf 837764098355052588) (lf 15772016813) (lf 15772016813)) (node (lf 745539) (lf 81371847065620) (lf 745539) (lf 745539)) (node (lf 1153054011731837104) (lf 720654011073822734) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783057) (lf 1008900885000323100) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104419007622332438) (lf 108857020432435) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389615707) (lf 891794095449096212) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805813397) (lf 954870333990141982) (lf 10805813397) (lf 10805813397)) (node (lf 3825541145) (lf 1144046258022760488) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612319) (lf 8117233999950018412552) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889590849) (lf 999887084515360800) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 1071978764487606352) (lf 11208351879)) (node (lf 1368227) (lf 1026937276360065108) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705503264) (lf 135798813491208) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 68726792429613) (lf 8707583855704349605900) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1812111379) (lf 3277151) (lf 1812111379) (lf 1812111379)) (node (lf 1417357) (lf 16107962512) (lf 1417357) (lf 1417357)) (node (lf 15906480269) (lf 1112511164086730778) (lf 15906480269) (lf 15906480269)) (node (lf 2023651) (lf 1071934784022282254) (lf 2023651) (lf 2023651))) (node (node (lf 101715631349897) (lf 107215269789760) (lf 101715631349897) (lf 101715631349897)) (node (lf 8855301943827497287824) (lf 1008911880116764700) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8255135771) (lf 974928) (lf 8255135771) (lf 8255135771)) (node (lf 68727732019293) (lf 8117288053041151606810) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52229017165839) (lf 963877533915988008) (lf 52229017165839) (lf 52229017165839)) (node (lf 1414197357364863026) (lf 8412553062806469427246) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 1153045214564941984) (lf 792708305771692040) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141303956250849) (lf 1062946276330995760) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 756683911430455428) (lf 3391803) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10773348927599370584068) (lf 16107962563) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 141300197695649) (lf 98415686582284) (lf 141300197695649) (lf 141300197695649)) (node (lf 9298226494919463764140) (lf 1152998479011282956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801187861) (lf 3309933) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 9297861658262689251352) (lf 12819243183) (lf 12819243183)) (node (lf 14966972559) (lf 98418102501424) (lf 14966972559) (lf 14966972559)) (node (lf 8389566517) (lf 129751902421006) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008792731) (lf 878304192119652376) (lf 102815008792731) (lf 102815008792731)) (node (lf 1098979476296319124) (lf 1080959578684112926) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1567303803656110108) (lf 16577822828) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 17249050869) (lf 891797393983979546) (lf 17249050869) (lf 17249050869))) (node (node (lf 122606352326799) (lf 1035935128222482476) (lf 122606352326799) (lf 122606352326799)) (node (lf 12550840477) (lf 1117015865373425722) (lf 12550840477) (lf 12550840477)) (node (lf 134156258156770) (lf 8781541966586139164680) (lf 134156258156770) (lf 134156258156770)) (node (lf 3383707) (lf 8191345257408394657840) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p34360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17ac30b51fb8e661fc2403c92b100d47e624784d891af235c483889aa33f1a6c8cf51f78eaa1ec28fac2bf09b147ce18983aca3e301548f7c04300f50c6e3d2831b0d4947b618b90888a9f1ca42a7464d8dde193424884d8a3d70dd409151e98caa1bba8f3c651059121964448864a3cb143437751e38e6a0eb2488c9110da1478600f818ca3930c5c32891c89083239442051df826645328eed1a3116d461e103918691f723ec49588b6903b24ac40e51dba07a13cc77251238e52448a8ecc105103f246440f482f905e24a444a48cb9242232a8ebc2630055475641789291085474e02a80bd016d474618b91a0a27f158c89f51cf817a43528e6c055008202f403f51cb917e21264448848a2431ca4890464d8c9e193437751c9859a008405d51c788da0eb439a87f0a38b0f6c16651c3865e089c17681d30175470627384e5209123fe40688e111fe46fe2fb8662a30b07dc8c251bd8ada193c26c51bb804e13628dcc56f031146de13182cca36b0f6c16451b38f461a928d8c4910ddd46b60d591ad013946be1ba8280a35b13240c351ab82b201f28d4c0190315469e2b7818c901f222440751a58d621e743524847920e211a8d1c92b11a5468632886a4a33f1944166802909b1467605f9183002e02d28cdc65109b1466605d919780aa036a8c9c5630f46464a8cac5632327174c2e6519180aa02f405a518f81d243728c6c055018602d28c5c02d22f9462632882cca30f03a48c2c56f030d460e26e80bf038a02728c0c02d012145fe43188bca2fb12f423f517b8e521c942e851798e521c942e35177838e095a8bac30d016d45ce1f58188a2e3064c8a780df224d20ce48388328eff1dcc3bf86eea2df016c254516d854a0cb223fd167012111b6236847f075945ae263916986e60dc40155167a12a19928b2c2a504ed458e30684a8a2c31d6c332515f862e02da431c8e110c545762579042a2b700648acc4df0145455e246908b075a12a4255828b09ee00ac288854ca2ab45448a9c2af0759454615b815d0101430626d90c0a29f021c01a819d011d453603f807d07a605928a5c1f903fa0eb28a4c035012a425433145cf91c223fa2e5c5cf099e172a8a3c4d109ae17228a2c6990d2613628a1c1390a9943ce392844921e51ec639287b08a63071c0df8530a2830e5c1c98218a27f17542cb48b39166130a89ec897116d44264078889117d200e48c88029273442449c513b902644e649588faa15f1c8c85750f5a1ea0de289bc3d7215d44d622187d109010f861b3816f07c144ce1b383e0a2630e5c1c9820ea25f24ec49c512d8aba07940bb512b87461202894d11f0121225e4958896a24f05dc892d0991009448e09e91218a1a153a88fc80f1112227288ec8db125222d2435c92110d5446e07e837890fb24ec43e511983363c2a88bc5fb0ddd445609785070a7d085610a8378a2271c942d987b10746154a87cd0f906f114de1b3843302de1c6c1e1812b0a6d4446386866d0f1d443e22686a2918f1c6c37b908d0e5e4424463486f8e220dfa29bc1ed071e14dc41f47fd8ffa21ba1bcc36506f14436392874b0f59230e49888c29eb706647ad510ba2060532884c93b123544061e0871b220121564868854a20f223c48fc921123d44160a791038ff62492880c2a90e5e21544868922842b21a448e421184220e8c10a4e3f833238fa87fc22521fb201c87dc92b108922463fe8890904f209c0a748f1921a23c287cc8250295243e411814a8fff1ffc48786d0a1ef4394411482590d2209287ac88d10d324c443450f38eae1ec2438c7ff10e20e3a477c93b11dd43c60a58459104f209c490888e9e0f06847834829877e0aa40a78855121a20a2877c71506fd3c964458458860f0c1c1d64c59895e3162415c19b03263c923fdc7fb105543b61b787250eae1bba1bfc36d06fd43ae7ef87611fb543a621890e78e820f7a872c93b118d438e3a587aea1c3070412b50df8a1a14ca86ec569030d30be39481350a1a15320b5c6d50dca14c20b1c16b072e058a604cc09185a1eec61750db83ee4366074818688fb11f423583aca1af23f444cc919113115063908540a1ab137402281cb0139216e17d838f10b614de490887489531234254452f8a5e1b6429b50d38daa1b94296485d921a2172868c1170a65433e01b82d101224336196880712562182865c0b5016e01fc03e813d08960f4c84550c9831e1662863c3030d45431640590c3920e235a860c64b09b142fe32284d8a17b0b8c33d50bb82b20472427c8e1109d42e62b586eea16f0f9c0fa8184a16b0bc405450b385c619f2858c56f09b1424e01b90930123021c04850af8e0a1cda054c089015142b618080b6a157008400d82b500fd42a61e78480a14f14f436888c91262244244fc929113d42961c78867127621c2851c0290042183425450a18286089284fc05301510436227874b0219427640288119252204284dc15707594266494882ea12f20c44958812a12b23fc470880ca12709ec848c809109b2464426508f88520f7e1b383dea11b141c29e410d8e4a16e43e387b0820f041c086802aa1171c9c14883aca113140405d5087879e09240b4469d8e4a1a74842c2990c2d420e09a854ca1030acc15683ac983b1c7c3908c1ca0ff10a42158be0a0fb0ec422d507b8bca180a395c71b0e55) (ReplayFast.packedGroup 6 0x4ba62ac81d524ca05da973c2b501ad4b960ae920ca5c721c442982a8824f123409352e1a5b608944238816a5bf05541d652dd80ca0eb296dc4f303be029a96cc05309de07540c992d7814e4274047478789b61e1c2958598a163191485852d5879205a2969c65121614b4616382cb051a4b3e222831ca593137c96452cd858e006c05152cb8082032404e52c985c6028a963c4df019a0ba405052c5a23e48da961c2d101214b0613185eea34b4694082529d8e164a7295fd2af213d02160678084a57b0bf416352bb89e6079405552b9823a1c5c08f52b790e24ad6411814ea29707fc27f918c8633030c280831922964632959c0c300aa457e280915ea56317642cb52af9026201c04852ad8c92191c37752ab81be065c48a52a98f0219f28d7c515092646bc09052a7901e22ca952c9090dde192426c52a3862e0b32950c4f323254a7e16e867aa43f191427c86ab243d4a5e2799296a53b0f2c39b41278c8a47fa090c1270032048294dc64b05ba0b1a8e0c5710ddd11ee06391c1061a0c640fe81f92296420423d835ea3f3136c33b87758f0e1dd448491f90ddd4a660cb9262a52f0794053529589be0104064929385c6027a948c5012321040e28f8102a51f0b7415a86b906b54a3684e909ea517201c04a52898ef61bba943c4db0f0219da93ed27d0ced4a164028094a50711243ab87b4a22f17f488b528191e221d293fc2ed065949f63ad8582a4f714342a6524b89ea492a93cc833098549de2f8867aa4eb1914355867a81bb03740bd52738ab205ea938c5570afd426e0af909a913b2274937c80f011d20be417926aa4db1e8c2e3526b81be06640bb5269826e04ec01552679022029a932c833102e029a931c0df02ed498640980a6a4bf1d84334525d819a0b6c900801b0135496e38985fea4b319642c1482f905e48da900c2db2401495e30684a4a16313f4858525585da02a2929c05b0055471612c91c48ff31fe44595251898a0272927c8d10afd493616d809aa497012c85a524983524362923c2ff0759491630d87f0a4871aa42e592418c0214e4251523f89f6018417680baa47b15640bc493f910e24fa91dc1a3006a02528aac1a922a948e600d82c6a46f147c24a52358f461fb2919c601094548c6470868ca45f016c03f522ba13215649158176a45b42642ac817b2457004c43b52298ab2489e06f817aa44b00b404751ef82b247ba911c651244313e490fc60d0d4524a62ae8928a3a3012c053415b82a6056c1d651c989f2129a8e0c0c7061a140405c51a584d21fca8c9c04b015145c626882c6a2c713ec03080baa2ab03a408f51518c1e0a728a4c091000202a28a1c2f1213d44b60f28915224f003405351158c720bc434750d180c222b2158c2ab05620eb2865c4fb00c202d2846c04b20fb201440880a8a0f70f6c28091c89277010c8aa493180aa432a497c08b22e124ae0439148925300d48934537843a14da18dc5010635248632791a49233010c8a849178e42445248ac08b225920ae0cb882a92271c5c86849118e3e41ea302c71f0c09181e38f86068c071c7c3014495890a12521eec36707b914f6390853c921b1c8484647318e361cc2396c71b0e591cbe38d872e8a7f1c8429f479b8e3a1e6a3ccc71d0f31128e24384a287c70d9c1f1417d811605f20bac08b02e905ee045817a82f3022c0bc4177811605da055c0890155029e04480a6920710a483e408f810e023a049c08701250256043809491ef14048e848e589c64702456c4f922c5224e27e9192910f224c44348579126215a416c8931059222649088ac90e7248443947f991121fe2428c88910a120d6444883490432224410481b9112206a454c92b115100564958014909724ac425456191ca1582466c8e51199231647288c49077239441d48ed921a23b2453c90d114d23ae49889108c8724c432148e7926224ba46dc93111d521fe498887e907b24ec41e47f792321fda450c919114121de49488768fe724a43f948cf9252240a458c92911b51b4648b86d0915f245436848ad92261b42321c8f70c8517a647385e88ac3233c2b044c3915e130a455c8ad098522a645584c290f322c426148779152130a1c7c879071d21d643b838e90e721d41c747f590e60e3a00ac7f500291fe63fc80148fef1fdc00a47f38fe6005284fc4ef0112427a89bc723226d14462889142a1c71c9487144ad891a12b2252c48d09491eb639287ac8f6b1c943da47af8e4a1eba289c48f0a251ece39287b281e30dcc07847378e461cda842c7272109185e39386168957123425544a7891a129a2f7c4910bdd428e27c90a2a1071ca4841454b8e52152a2a9c7290aa51536394854c8aa31ca42a843198a020c6260ec71b18394876063890780c213ec85648df920e237a893c087032e037c8938094a4370094160818aa3ff13e426c49098ace47fa470c8e1121148663c9868ea42f099408051758a0245d290ac2ed0d19483602b920ca42711a4185835ea423033426e81c5241f0b6c050520981924822906c0590759482e27e85630baa1722904c4dd038a481e020809ca40b06bc86e520385da0b1a042c2b50107020c00b8084a403194418182c68633017c18c80b68407080c1d651ff8aca1bba8dbc2b7075921ee1c7889310f520c64958830a1f7194c8db48d3a1f6234a8fec6350c66)) (q (ReplayFast.packedGroup 6 0x47ee81f901f095e41423bec77d23f54fde9fa902f096a401a9fac4b10966404a023c785008d4cb609982188637045ca0b4047808e11e4a09415385be109208ac2df0145042e01c809080cf13a40544047808e15942b4856309a6133c39183d7265a03c4a0681c102b2054c84186b127ee165408a810b0056506418d925700cd0c6e26b831706364fd41b783aca833135c267860f06221a8a9fbc6b10e46135c26787d90f8623dc352869f06220c0c18a94190c1a08649fb940904a9506618883150759503e0e3940ea82b071c23c8785083d50369968565038e1e142998594a7d30db420f532d8efa1c240e38594a51722d4282512da1322044279912ca3af20cc45d42c18d5a4e2215dc74108664cb448d4047838e011a09dc5fb1211046e95d89151026001494540f186e2098c4844047823604ec2b2856909a611e43c282df04ae094c2ca80c3015a07e415d87170a56107c0788047058200aa15dc31705764fd41b7890909ae133c35886090d45161e419880b01290aee26b84cf0e4e1c94354413b862e159426b84cf058e0b24010837104c602dc84482390f0a10942ca8717121243b439187ea82374fa42b4856309a6046c8eb813b088e0b0493482188277475c08d93e902761df42c38594827715a42b184d3281a08641d5813b026e4fd415d802a8b0f161c23c8717083d475e08d93e90ad2158c26984790f0a1094210859506da1c5c2238219075604ec09b91d71211046e2b1856927d24504a0a84790f0a10942ca811b282f1c5c1bf541585b211e43c282570b2a1594a0485330e12504e35887f0a823112c2239188a81f1e142ca540d874a112c9fa540b89d202aaa04c043008a0352a03d01703ca3b52992c6f9264950163fe8936a80721f4496540189ae133c9ffc7270e4a1a7a9fec4d70992028c9fdc01b05954fe603184a8a7ef134c1cf806722d1245695d909712294fd68c490fb06e224229f9cd5d1a9335242578d2aa7e3483404053ef8c72139c43b52678096499c40253ed835a4f122d5c1d30a7216aa9f5c2d50cc94fa623c8252a7cf449c0bb53e583464ef49f1d0c50afd4f8616582c7088a0c441d653df8aae1394454459b89d247422cac5950992166a9e3c80710224f1c04753dd827604cc03e53db80724d9a98bc041262d4f663c985a8a41f073c9075167a2ce0252935c55924d54f5e17193d58c960b2a9e9c50123194f4646b8582a79f20d446c53cda21214129e5c15d06f604729e4c80d103202449e3c001014d4f1626584c927870fac9e0c18b277f009416553bd806a068c04753bb83364ee601c808ea76f121401c851f0346023c4028809101621dc44c90c324b21252928c04124a2474a9dac0e927670fac0c5531789be4c5a9d8c50123a51a063d987ad07261b5439b46798cf2132c34053af895e12c4701510180d64402149c02b22d20a4c1d653ad88721e629d5c05b11594ea626e81c50b254e9e3a587c70f1d4e9637c872ea7471d1c89953a180c213ec05b539f8dfa0eec88d4fb39f5e1d847d950e38f8a113434d90e2a73b10bc22e539b8daa1b642d9854d07461ec29ccc6950f654e5e216845ca72b45143d753938da61b84299539182564e3e07e814aa71b10b49c5c7bf077a1cb4883845ca713191433e53878e961ec29a0c08903ca15749a080a6a70b033405053838ac613f426c5381806e4dfe16b80908f6b113c3da537d8c6e4dee3ad867ca6f3144c95653778b26166c2aa875b10ee23e4332514789a2451c2e3844f0f5d4dd698d90d888f71acc23d453d8d9e14f29b9c4d70cf54dc6176909ea6df135c2c9536d8ba649b29b5c0450396028a9b4c02d26cf068404752c7838a4b1a936c4fd24d9130e26190c30af9436e0d490daa6cb1fdc40453638f0217642cb84d70ced4d862e78662a6bf206c45f526181be49829aec1d5014d21464288900a6b7442404753598cc6425684a8090a6af15644545355806a02429a9d2b90ddd4d4619680ab10bf204442f534f89e6077c055534d8c220eb29a5c4f709514d26408932ea68f007c04053458ade085a9a1c6450d494d0640d88b2a67f133c05890d8a46319449514879a46221e299ec5f126771d6c33f533585a64cd2949c4df25254cd631c933526114cde06082db266d4ce610580b4a66f0c0404f80b70996008416353138ada4c4a99ac5cf10f14cce43d8926a66300fc2fb8494a65f014c27780a6a65b21f41ef532b89fe08348c853298b4e14e4253532785e202aa498c4fb00b612a449884a6a617010498550b589ea42d2992c3b70e594c8e16985cf26111d362cb85930e1e1d34377532181be4bb298fc757263b11243d7531b888e062a98cc8e70ec94c5e06582e9013d4c5693892db10362362989c65509b14c4616d80d8a3bf477c03e530f83aa4742986c2db01454c2e06582db013d4986045848700a6075400a9260a61317dc97f53078c1247e2982c4db0cf54c0e1d6815d23e14c0609e8550a5ff18e433150ad80aa42b28dbc2af236d493e2ac92ed2132493a97ec56321814bee27888769043208446c52f98926293297bc52925594bd61ed8174a3e70c3c8f952f3841608341d650ad818a42b2978c1b501d2062a977c8870da14bb60ec855d02ed485e90b87f2840b017402f83ac8407081410152eb918a22ba973c07d25ce02028ead1d50449) (q (ReplayFast.packedGroup 6 0x192c33e53658aae169a901c6390d191b2e044836b06d21b2a8abc2cf24050e1e1c3911daa3e330285bc3eb277e06126a3c5570d0a515c88e85a8870f356c257952f2922010c1b18cd51876351c02d838719e206a40ac947703ea07c48db8080870f0e1c6c084f51aa34f349ed4ce981d242dc23a81a9276a0fac16c84d729da0b2c20d82c903e2008400d837b05251b2e3fb88152169196e28a91548c870df43774547826a151ca3a43e787ce455a1c3d52f19aa547c6608d5b095e524404483870c861214024805b26ca06846744643915a351a1c3d4911ab61a0c01c915521b614541c3804900a646ac0678643100e22dca2b88ad1aa1190e96188ad19f50e1e2748039090a02241b586cb07120e1c36683690fe61fdc4028895102a024424a80a9014e074c92485551156196c321885925860be2a48cd5b096a54bca8f952b188a5244625552b9ab61214044952b26ca068425a8c4ca923356c01c952b035203a4274848501120dac1b487f7102a029c0e99490aa5f066c9dd91252a5154b61819336aa57012c6305155808605648aa552986d60d9c939536586d60da401c93652771443e887869eaa4f03a4a48552585da4cdaa91c2b506b1547e01c836b06ca4ef428f951ea58b00e496293bcaa430da41b2803704fd547e0d191d9a3b22022a8ec1430201463e0da918ea2cb0da41b29164aa371f5c89b551985a64c22a8bc5690376166285bc1ad216d544e0fb9512aa2b0b641f282ff0589544e2b781ad030d544632583e5059146ae02191aaaa1f0bc4867550d87ae1cda884c5052212528aa85c1fd236d494602a8041013a494426294ab2321542601482c6aa0f13dc26c5505830e133c05a5503817e0b8ca0d55018d4e16a2a7fc4f110f153f6084802aa60b192c98254fb80964b6aa7cc7ff125a1d9a8d8c48f23614c860c89320a677160431b933aa9ef03048ba50c78ca21acc86354f5890e155c2758876a9e716e43d850db8ade436aa78c64b058d4ca62799328a9df0b3c163547183be13cc2ab9470a5f713cc05352e18aae4bea49fc055018a45d23ccc1df25c11a9e21a874707be24fc3cc46a18d4e134435054ed81d20612a75c7b321e6110c21054e98e821d9a380c70106f1539e32f8764a9cb04f410c482782560eec4139396a9c704b40a554e190fa439aa6fc87d10cd537603582a8a9b71bfc1bc47d98fb20f4485754d98e8244caa6bc44d0f6553563dd873b0f35534e2749267a4ce4892a68c8e7123951ce27a9472a99f4d7c95d537f80724dfc88f9330a123424413f538b8de64e2aa66c5d504a5517e2ac945f224a024aa08c5592821532e3c28596a9931d1c3cd54c783be3e3aa62c3c721dd530e8848092a97f52fc0bb54c1809e014443954bf8976029aa5ed4bd1eba066c7e254bd832606847c654bba976064c0cb8f22a9773c440ce8f5ca973200c03654b7a96e3b040ec8efca96f07940ea8fc6a96b1e3433e54b38332391aa58c899115552be246848f283d258e4b1802aa95b1f0c85751ad83e606ac8d6809d003e131405a54ab889601f403f93dd23be057414683aca9530a6418e54a78f4e08042e65471a8e2169aa52c81b11c5528e0d08092a7630c5c9d8546180820324a3054a1865a0ee4197549f85be5052a4ec1b90145526e01b92c2a93315a49d954978f161bbaa4ac193011d45ce2b481bb22e5524e15282d1066552461f58184a76b06cc9da541da83a17e2a47d24b05e2217a559c4f31565217e42f832ca91b0b7c050548b839e1374022811481bb0f6c06e50a1833e4282a44c3d30571521e3b886eea90b0e9c15c545980c222f4a2c88e109821a2aa39d4730151520e29c84aca9030c3406093a0a8ff132c16551dda3ba1602a3ec4d5005545c616d9170a8f7013c0ed80a6a8f3110c27f87b2a8ef03a4924857121ba51d695c852d023d51ce40c88e10d1d51c6471881b014d51be162946d804a062aa35c55903aa05e2a34c18d004a0b128bbc47522ed49360e1924ca8cf13740dc9206a8cb03b40f88186a8c70b7ca30c1c30135517e0cd8176a8bb13fc05a545ba79a4ef2a2cc4fb117a22d447088b10b5216940e98539017612b417686010d21515e2728504a8ab139c272902aa6e713249b9545386ce10cc43d5451850e513e2f28604a89b139c282533787d60b228ddc57307de46ea91cc93d0f3545c606083012472027c00b801b22e202da91cc301098a132c91c9336a897137c17580a0a89315640ca8176a653155c458881125b6077c02493288cd7136c26b866b0b31511e16a8090a88b12f4a21c2d70cc545f616a917ca883235c2be543f8a1a50f609e854ca8770684937c58124de2362a1cc0bf286f07fc865543588de0d62a19c7830cf150c60d09411a7c6024a9c7c4e71ea90e161da938e82a304bc486414982a20e140a452dd804a03b4a08821680c7018c96e542f80f20f4c0b0542da25a2012a15c9270e5d3e660ea8f98a85322dc2825427a0a2508480f51ff891a47faa12c1932771508e03084fb094d495e27c9256a84312d4708541f826a153aa0ec72f11b624728ddd1bb03152ace0f291d0955f2abc2498ab295bb2b5c2498adca83713740e280a0a833073409054178b72113c3d9541589ba073c051534b8a9e4d2c2a654138e360f0c09588728b0f037c01a858702f550361b7836d2829) (ReplayFast.packedGroup 6 0x21fc3fa5271833e49c2626c473189949c628f9270a94f544427d94a69a1f022c6874cd98ade3362a88c4b52a22378c25a942721a2539c709551f8bee0b4c331551189f64bc473484fb25e23a6427d92f121a253ae74d94e789ce5464a6ac5cf117a1412a64d5190b9e22f4a2b54b5a2725462a53d2f11d11060e223818304254bc602a80bd00824644a5591d29ebf15a49784f07861202e4220835c905720ac783819d03463d7a783c82b1e0e3c4aa4ac039033652548628094a673017499c54958ab2066c2c051e1840e4784844547788ea1092a35c4c909ae19f2a2fc7270e520184256466b89b619e4335867e9b9b15642ab8dcca81f139c2729078860b031c9d08309060a50dc27d8061056a12a425380830e4e420c376909a9bff139c2718dfe9aef35dc28f8cc2a79705648f8529f8c964a7a952c727095947be246805522cb45a4498511d85ce1b3285bc4db254935d60d09270870f13141c34d6389ca343e2ae88769a1315642ab8f869a0715740ec817899c7192c18082c899bb0db41b7842299a70dcc1b7818a994f18dc43b438183a61e442d4436985c20e041b48ca6998f15a49da4caf8e2614ca61bc57323812afe02a8547818646aa1b4c3690be2151c61b8d0286d3338c55f83691ac654bc6638cd286d30da46638d752a5e547c6574cc7835a07cc634c64b216d312e012818486d3151c6878cc706d254bc168949b101a201c42788b722ca515c625914b19b90da61b5836906ca00e4242808705a2526c4068805109e1fcc8b28277009231a414f80c323dd331e663952f1a11343e0df81f32a4d2afe55f8ce389b654aa55fcabf1ac633aca97951f27b606846698cbd101606cc86191871ace155c2c0875b276a33562648cb589ae19fa55fcd752a5e447466a8547196a0d9c0d9864b07d64cdca7680af05a22afa65ad51f196a338c0d993db230e201c68793c3916e515a9d2c4e52799151e1c08547194d4e8e9e6808ea72313fc0ff80b899eb13fc05d4cd981d20632662c4c509a219fa649c729027a0eb2626c41d02fe10925a8c783270d151e3258301058e008435c8547192602da2a3c3010d72031c32582c90a8e4cdc66c85f116a20d6414f836906ca00e4626827d19d6334c4278193101a023a5a8c36507f60fe41fa867d16a2136c6624c4d86d20d9401c827d109e12d44068c4d292a312a66cc3650cf619e426d8401080e2d44662ccd9198a54bc67a4cd98342064c66c538d89b61e340e3913ea433233c45a50ad89e24862649c4c51925351e0aa91f08a8f1ae4a4885470d72351c1c08ca69a8f03146494cad82660592649c64b060219f416483fb06b932462f8875b0cf1151e1c084c9098a42b4656952f2a3e324c9da8c90897b12f46a341398272151a9b5c1a928ed4d062799340a4c313bc93052e9832a4ba2417c03d105d48b6045922ca457022c9155363a21a53aa96ec6fb29cd45262749148904f088441352c38336517a960d2dd0421161e0cb8586a49f136c9b1524d876a4e4291bc6f3271948a60ca924ea2cb00c48b2520f832a51aa8ecc5d7294d475e37a872ea35b010c9e540478bb2011a2f4c48b0bd1448601e9236a1230b84a884d81817e46b26a6c42f29a933f6066924c99f710d4a644cf18bb2503a667c4dd241d33061db93a4989f10d49d14c33833248a2564c4dd26d5194e32992c086370f2418d46cb826a4482288c7290a210e1e268867c87030e04170864b070e54dc26d878d0cfe17c461b8c4f096a33f21c3c2e10c961ae4366953687030e1c170864b007254dc26d878d0cfa19fc35585f10c32360427a8ac907021b2c02d84a909ee30dc6194c3fa12e05f261bc0392a4130ce1b5836719fa343c0f2855d02fa2b368eb85048d9700e41b4836519f60b4484892c2870300e41c382e10c9654dc26d878d0cfa19fc3558d811592186431385fd0bf6121456686cb009230cc1c084a90956010c0e684cf09ee0204617859898670d8c61b8ccf121206ec9e14acd86c630cc67d8cc712124ed41c04ac9890a014c36584af19f90e1e170864b0d720e1c366c4db29690e1e17086b9056a30ec1c38ac919ea35343668acc9877033c23a83608d9b0dac1b381930d992b3602d848d070e30fc15a82e10c9633641c083eb266e010c48c80e9036653b417f808102660a4a564c2e10c960e1c01c848500a613bc56482ed266e4a3c66c80cf25b233d2564c08906d60da43fb881501512b1e2238aab8266085a366c1d5277244940ba438b89ee123497e438199820e041c3838b1ae90f9e173952287171e341c38cf1033a476428a838a87030f9c1c046c58ad206bc2cb43e7870e35d466a81af0ad2136c3c691730476165a1c0c05b19820e1ca9e818f070201fc04180191aea335426d90dd0ad21e3411b859687030e1c1c083c706fe21bc38b838b9aea335426d9516871307d48b943818436016c034849706c60d9c1b28ac707022aac03b83d302ae335461d83e687030e2c1c083890d8a1b341b2814f104620b447789270c0a1cbc5648623159954f601c836b06ca4ee48ec880d1012213c40f81010282020c14f836906ca124c13e51d980720dac1b291d9277154ee3259336aa73074c8b95537870e35d2a9ac457065d54ce21f831caa631e34a8b552b8c961e3433f5521a5860b44406884f2a41524626d878d277f)))) (q (q (ReplayFast.packedGroup 6 0xc2e35e84f90c1a1e949fc830b21014c2616b8039012220342e793091c251e9635e87a4986f30dc0c6559f9dde56762578ee4a1c305648705597a18e4fda3d2c4f90c1a22b431993f900ca1cd41d6830b86161e94350558f807254be0488809113254baa9ec6350c6617ac2ff552fa662145467850c789f21834863550580c2129a9acc19303b254aa991c7610b014b3638e871f0d154a162b481bb0b2d47a66e1851f1c35060e16690fb23d1041e0c181071ff1498e0cb808e820f060c08380391fda17dc16b84b51bc612bc7f293ab1ff6494631c93589277563c2a6493183264d6a0c1d59720a2060cacb810705aa380c8c0880d2a0a4c8c8294183ab2e060c828451b8a9614340df95428307060c8a59597020e0b548278abf1e8a146c280918d03a607cc4948f828a37413c043953d12623e0c2ab81f322e64132105c1971bfe4a120c1d597020e00e48289447101a173c0c192cd1be9060e08380392b2e4144a23880d0b9e498c02a9597020e414401c8fbb288e20342fb83172112457c328880911324cc428a880b108e213c16a8d5d1ac2146c7a280431232082c49d829f00f209ec140825906ea060c091493b80aa0c5c84481d31aba3584040952f028204cc1d6954b089e494482a420b80aa246418b9089041a082c49d952f0759146eacb9051020e00e4a23880911324cc42fb880d0b9e0b5433486fd2a3e18f431d81d31016211c6ad8d5f033a448428d952b29f1566e17690ceab2f041c01c9597288e201c45b880d0b9e17dca228504a3c315bc8f05597820e0b448fd90d120e6139c0838039279a02428c3c6a715c906d60da9186ab27068c3b09166830702bc0c182ccab23115c115558386da048a2adc6410ab621daabfc5690319510e2fb9442a4071c342ff50cda19a511a2b0c4e72405038607080df0ac155f6300868ca9ff074c2d65183878a0eb28b2c36f06e246222a3d40122f5041e24281070a8e459405f8d81230655f4a138df520a6018427d943909524e8431c860105da413ca7f8f82aafb151c7f68547020e45946c08f8320a2452c8c1953caa0b43446fa482f8ab220baa7fc08b0aba53fa6c0d5051b0154f604589310aba413a8c1c10722ca02fcabf91829263413c4989052a307041cac191658a8e3a226ffc4f11a1d24c6278933490f313fc0ff80ba8a8f041cabe80bf096a12bc2a38fe51bc6341402089308a8f12bc25a95932b22151c0209505284e372c6ff8e132a7a383a2a3c4b5095e5644ac980bf090a36048c195970a8e37dc6e58dff1c26383c03084fb274212a4045855d0c720bb430088788a8f01542a3959b091a4592acdc485207641047c08f412b3355444689588ab2f509c8fd8d7d12615656ac493cf24d5564e25784b52b2a0104ac95595a1a237daac9c0bf00aa4a4403e815f045a481c8b583191262352aac8d14b287237da83dd26b20f630caac7c50d023d563605f82df2835562e29c81d326c9541600b8019017e07cc0d59504ab13156428f81990afd561e2a785d0ab0b02fcabf9583817e518a6ffc4e709ca37fca1c8e1cab031ca439285caaaff005c8af557d820e12d42578d99190a320c7418055018655ee27d84a9219618440fe81f9236e426c041557983e645caabbc1f3240955d621282bd083d55ce8f980b2aae32d047b2556f8eb61652ab6c7130a5955ae0a18f44aad318e42768876aacf18e427688a8a14f147428b90a6a0f7074c83d556588861eca2b0c561115d558e0ec855d0b51558628f8fc4aabf072408a43818a020c5c47b8381017555668f982c6aa6f1394a9b5161959255641679160aabb132c163555181165542aadc6390cc9556626e81cb0b31555e0458d62aaab23bc48d872eaaa71e4435455518ab24fbaaa7c5cf0cd155362fb8a8caa97115c114554989c613947f4554785be027aaa2c1c90135550e021815501ce047aaa0c05523d954fe0d9818aaa6f18e468754a782660eb2a4ec15501ce04fa9a6c0b7099a134427f802b059a02cc0c1c137030548fe48c934d095135160e9923e98b7081c8b94107820e5274a2f8c5b18be12c46a24c5b896a12bc62d545f89f6517aa4ec1071ac21ca43938055095612bc6a54103832a00cc0a180df02054b368689263aa32414a6aac3db247931ee0c8926290a315644284b2f895e3a0a083c1071aba12d42578c630dd61b6c02a8b2f18f6355405e804122d217fc2fb8964965f015424691690082320a083cb2f294e041c6fad3f7275e37d2928c6b111ed453626e81cf05be4b32428c1950afd04c626e949c820f529c02a9537017a01048e6925125e201f414f84c5099a140404f82cf20a2414c7f6885104b200ac0838131229954f6045855d266954dea538e88aa5f097c8a85335890a4cd2a95c457044d549e00d9188a94f2cbc25a84af294e37daa91c08b0ab214149f788b4aa23141491588b4a99322dca2654a7a94e13fc2578b2f25e23a0aa53c4af096a2cbc6fb84af165e529c978850123f63f9482094c92079214601f85f72a32214413d54a7895e3a0c597d511294e3a247f680611f764344829942709f612a47018033054a17dc169951911fa2404401884d10ca09ec199800f00da050c1118b2f1e894f160ec855d0b4d46a6045855d24f24c825a0c2df07d606dc9e293fd2352028a597c2df03922cbc30e8b40aa43) (ReplayFast.packedGroup 6 0x5956408928aaca7320c1b8836f06da333c0e782e508360cfc1625651916a5132ae5c37106de572ab27d6431a0933760e68cdca68b204484c912699a70e6c1cf836f06e606149a28cd2a6934d24402564d86de0dcc0e981d503be332c8d38d36ac870dc41b782dd27a958f61769188ac67316462a84b31a3533763c68cdcac5f58bc6824c59896a3162b06cd7d06e25832b17cd2b018a12d4631562b8dda0e7c2a69422a74b064c9d29224aa7f0c3428086450d5e1a8a929c37106e6123492950f5891a0dc41b9804324a5240e87a8902aa231bfca74550581be4ba2a21c56919a542de2fe90b6a5db0654a8841b5836a2694b1981b5134a478a005c00b00224fba8f1c4b51ce92696b1e944c836b06d49fa902e836b06d4b1543ef81d20fbca9f41b5836a3a22184c77f1bfd06d6b1780c5036a269403084fb28be41346ae950509524da40d085490a861844305880b21864bb47c185592646415435e847d0efe37fc2da85b322c61fa418491e2a5db081c8df49a5810e18e42ee9443202e40549b481a1100a4bb497081b31349510e0438639090a56ac826936925c220126ffc7f10fda1cd43d383ac836b37fc0da8f830326404c016808f101a173c31c94429bff00b406296431f06064c04788050c72593480b8dff1ee1593631c95ab1bfe3e0a976d09925da37fc9708f849bff42646ff92ed890a004c9768f70ac9758f4a2b5649a4f61662b1fc7150ddd58beb1f9649018a36f4b179632ac9358fc25a8f372c5e39d2b23c19f1ced5916137826b25fd58feb1f8e88ac870c04b20c2d928dd58fe8098f450c72453c40685cf288558f645b8807270158ee01b8090ac7307342cc413b8bfa04eab1bc4af1bd558d62678598ac1f0114b075623840e02eab05d60b10114fd6b1184af27e94a1626d928491bb0764990855d11b94bae9758522ac6703146cc563189fe4bf2183c2d9060d530ea618504ac5f453cb16c807299158ae0628e02a7eb03149fa8deaac5307642d45627840e3362b12c0e92a7d17a62ac81952645097612e85e8ac47404c24b80c52b75588616c9336a4f349e4935546f8ad206eca37561fa75e404ab0ec3eb19c5586e483900eac3307cc05a84cf0319338e16e8ce2ac2f00dc04749319262515a105c037041558564fa826f13f9584e09a8550ac2300dc01d8e3291f723ec97f560f85ca551299cc4ff26715836180929a91bb20c446e85a8ac17226424a530389ce13947534d479a8e4c0ab04c6490f5d5766877841ca92f0b9ca4b5561aac23c8aa4bc6bb2bb14a163c692848ef31de4a4b40c586020312adec7230e4e1b4c36f95bc818b031402a90ab016e1344b03c2d9058d03ae29480eb023d58169a2818aac07105409156018a3e41a2893c1d5224e51223f9c2590fe557fe78293ab1dd151be1f5946eabfb066c8964c3b856a1ae41738c3aabf7076475c55f985ce50caafbc4d70b3157d607495f3835204729a9c26302664d4aaf8c1d5289157be17f9090abdb4dcc2b8911686c311a41b055eb8ede1bbaaeac8112ba957a63c684db0cfd1b86370852cabcf1ae4325911cabcb192c090840105960094af253d989ea15740f293d8abcb006c08f466b8f1a19aaaf1c1df265d4b96021807f25ca020aaf0c3d702c9560e1b99582abbf06cc86c55dd8db61cdaaedc7270e4618caaecc47706c1575e8c781d3265d0d5e17f846306ad575617680aa86b71acc181835aa93306eca4c5081a1020d6aae9c2d9286d142e28594f8a8db0fac99b82c509ae51b28c1c36d2305572e1819188aaef1e8c8d0c303234150de9da84d7266d46fe1809162927f11dc1ac43078d7a11dc1ae4305860e572c49f8087090a0b5cabb9437060a18e497088f9237d572e18380c72b964e84add55d1895e3d02ae7c36f06e20b32ae6c75b0839572e1808306ab933504ae3c4b118b957166748f88860b0c1c18295bb127e5712182c30521a256faa1bd4372b76452cae05437818e50dc18295aaaaef0c1c063805522960c1415a93cb00fe0064ae095772b8b414cae1c4af208155de01c84850c72570c8268f45041655dc7c155c380721214257903b1e8255dc1058f80ab83413c257903cab7f414c25a8e12ab774ebcadad3f71bed56ae82792a7896a383a88fd23b223e4482909c639254d425684a8668a2a30b64ad5486f884221bc20d4df58ec2556a47fce152756410a183d5b511fe37d406780852156055c0af86b3056a033c9098d611aba0eb4906830722a137d647f95b5218e37d2adac4b5095e23fc35990c71bee033c18182b508ea0d7a082c00d020923fe16c88feaa9f553c406551585ae494601c85f724a123fe47f82d7007217dcada95bb20a617dc16b8657007218e433188f91202203c04a818f1dde13d446784752b4a380c15a808521560d5ca8a82ed05fa1a3484d86010da61b7c39195bd8bfe18c2addc0cf012238249b0c80d0c724d82adac5f705ae00e4ada8f012b730244adbc4e9279956d616b803924a123fe16b84b520a618e447f9180ab67430c2c155b180b612aaad7c6e50f1d194e3058652ab5b018c2a484acab570bf41ab55a98e4a1a82ad3c5570af933a69da84d319d156961b6836f0835568e0ac80848fdf1c8c39287eea37307dc0d683eb2371425601c9094ab43568412b4307a4260c1aad0c13304a91e96826851f1e89)) (q (ReplayFast.packedGroup 6 0x8949d692db028a530449e53b7810e155c27993b6a79f489c9e79588ad1f00940c65403811e066ca16476d8e821d94a0191328ed31da4360876c88c310cc873445f88c20e0c22f43f387e6060ab30c6f9042a4c92605d107264930266058c092cc23032b46c2db15915a2e96d935f28ad5a2628a857cad0f01849d0887901b55a1602d8080a3ab07648ea4c0b8f22302a958c4db25610d5e16c835698d30b84634511589ea4452b40c5d52d01354e0e18d52a6eb03a49ba45b7886a16daae7c4df2b9d57e635d95f88a8f13f42a3549d80ae52729e5c0c3279554b6328952ca4f704f493d4ced80e633b28d2c03b2349485e01d9216a48713f492151af807e46baa2cc4f128b11d3626b874cad071d4c26c526da4da204aa5cc0df03322452849c2a5005a526c8498809001e52e2b2ac4e32caa450ab40c563275159fe1769222acfb13cc044881110ee004496d51d5a64206440a191d4a47f016c91f55698c7213c43464cd9890e55a2104c20907e23362b3dc317040e33d2954c2dd0c96136c9545127916e449c45a50b78bf642dab22c2e30cfd45d635d878128d64ac2840c0c1020d3c1eb22806c80bb45d402e830d0d663c1c84056798be242f289dd2ff2276450ab3bc69f221e47da9f5c63927d54c9e27a932684a3094412a83cf02cd49ee2da927aaa5b0b64a9653e38a3e068c9f1923aaceb4a7408e567387f20b2ab38cf611fba0794762566f8d3611343d7566d8032007c03f532d88964cb2b35c021003601fa946d28d293559a62ab84f301124cd2b33c2d7203d599607e8f3698173024b308c0aacc7112c18e56618f7a5982605c7b9181559863df8c30acbf3f647fa851f1e592f5e5e48bd70f762f62437c39308ca1114437560b8072582c04a489d8072227424a565da03e0b4c731485f90be02a2965c4df25954a66021936aa4c707949359097265d0fbe2b983eea24b00d494c912524c543fe0ce90ff229d596e05e9466a5631e0495848bb8aae15fc86188bb28ad4b2e0d592caaca751ac2cb564d820e0352b17c5f10cf1541e2b7848d2a0d58661759414ac2f0114964512790622044893548d839e5232abbc4fd2aed57ce0f08870abab0f6c61952358bae48d2ae7c2eb0f060b02ae5c19b244955fe2f882e10cf133d602a8cf48aa30754997451b8a361542aa3c12b28a650aaa69c379034a20ec43654c3852a00aaa24c3d10e0e1f8c39b5443870e1a92370c6d30dc14f5e18b921ea7ab22dc936c8072935448e2b1926d2246224a2dbc74707bd16be2db85af09b14f1e0de80d8811f066c04752fb80964bea9a2c7090e6d494e0398d22a463572c6c151cb80c213ec25451978086465a8d3c04521aa06f4376519786da0dcc0ac95f28ddb1b6c376836d06e614b4092517f89d2464a85dc0432175310625a8c40a2cb070ca2550f5854a433a844c1af288541f632284db270536261da92b69aef03140834d5386de0db41728d5299af0dbc1b98cd69aa711d420d4d3985da4592679c31d2b9d33861b7837303e6335e0d6818499a32d7c6be416186de0dccb0c407380e60c7c5af8161020e34aa658c2a518c531b61b8836f24610586654816105da01cc1b8836f05e246246c1416182c201cc18f8b15059e32a42749655279a45220b0c161190501de03b8071005502e628080b9211131568bf9534988f472c11340b9a32e02e2583c2cf160d2d7e1708b0786e20dbc9ea416182c201cc18f8aa90082015405e916b2a8d2aa616f8b1482c30b7c039831f162a2aa41c8839d00e60c7c15c8371073e0dcc0838ce51a72315416982a5139e12cc68d8061005601140b08cb902862c1a58ac39d07360dc41b782c50596194418e4b05962a08745af4acd854a31b2554c37106de4f5a039cd052c5e33ccb278ca909d22b3462381d503262aa40394b01a13a4ee2554c2cf06e20dbc01b808f100a575416249b7806e4b6203ac8b7278e22d2039cacd188e064c0498cb109d207544028811014e0004024800f101222649e4884f07360e7c0b6820f136e010c039807500ee33445544073936e010c1c8839f00e605940414073936e010c0398b0519a22c02582c9b700e6010c1a68b0519a3330c6958d7d0bee4cc407e827e936f0dc41b989b719a20d344e3802a99a325448b449b7936e45a2658cc4703aa2b340c994d318c5311e5668c4719ae13a4669818f2985311e6238053159a13a41b8836f059e0b5c6708cd3031e0b1401b82ed20fa023a623ccd719622b3466995b7031e453c91281b3188d32c65668cb1100a3344669818f2c2d33469c08ce0996332c46688cd706de0dccabf4cd187360e7c10781bb19a532c640884e906de0dcc6a980a725b6074c66881d31aee2b34b268039196135de1b7837319c2469c6c44d539a9235f40008acd09d232c469890f519b7516c65c4cb18bee43d46588cd3031e023c40488991aee1252658ccdb258a32c2668ccd1234e354a566cc83159a335c0db8cd298d713749854acdaca6320c1cd839f02da083c0ea84e9268a037c6358acd2891353e020925298d7596c635804124a6353c2578d30acb712d4698534583aa13a41b88373268a032c020895100560124b2cc0a7102222d4ac1c4e90a094d169a29657188d4d160ea84e9008a595c63581950ab24d1442188d1044a15fc0a085152b05595e27481d523a2) (q (ReplayFast.packedGroup 6 0x28c12484c70996361c66281689c33337c231834f06aa460ca7e862e998b34cc6624d878146132c263809b0bee361c82c84b51c3233160378cc49c7f3a842fb8e7699bf0f2466f81649c634b5471f8e30a5ab067c0ca8e2e99bf4b54205840d049a2b5c96a8add0da6102420583f51d2a026c66f80a0a9a3010404d547da9a253a28f3d1e71e7206747d751e78342068c78f4c0f84925b62572c0db1aee035a56ecadd181e0a2c20483f5079251f4089810915ca01e41a7828e95cb10241fa8ae5052e18c431a95bd2d72460c8f384670d7d2b961b6846306aa2b92a3ecadd25ab0924b594add95ba093460786d307920db465accb50bc54706b708ae495bb1024560840b081a2b5c369828b15ba0b5c8134cdf803651fa607cc0f19bd45ee2318b6499bf421c5e94c0f981e33561248bd2981f1c2c1e4873717a6059423387e10f9a01e403782950c5d2f4e385872307920db439b847908ce05940b49183055e4b925b2c29723052b866078b64852f2b8412f829705890a3e15c828f15c12cfe59f8bd30af62f2a335d6bb0cd6460a5dac2d105a63a8259dd62507de4702570c25f28fa0b2a567cbb516750a561be810902260fd4206836d0e4e460c14a8acf28fa1d648d894fc959f134c01546d388160f241b686d3049a5b94570837d2d862b3c65ac7e508ce2b9631a908b0c592b3e369824d159e158c2f04ae187925b243694acf8da609341fa83c9159e58940b24acf881a1b4c12696e5081616642638acf2c6a57dc20483f507922b942e9816502260424570917b196a01c46624ae188822b841074cb58da6093457285d3253a1034b72840b2bee32d43184cc585920a4e21f8292996b10241fa96b905912b9620686d3049a5b942058acf2c6a57dc1e481650bc21f4c3f284670fc6144c393862c8a270df4084811307ea10341e4836d04c248fcb09851295c303142404adb887e0b22130c49106da460c906826100552b3e369876d849a4b52369c40b081a0c6c2ca466bab022b6a145c40908160fd4206836d05165aec66f8cb50da65b9433546d38816102466f8ab10da61db2558c04122b11b4e1e4840d07ea102c204828b19aa58940c4844123061b4c1bf476dadce102c3b68ab1081a102414596bb2dce0db41e48cc519aa0fd42058cdf196a2b3c33c8355157210fcb69476d86da1034204828b2d760fd42058cdf196a5b9c3b64acf8882324c2e382128edb331433c865707921ae435b8481084e110421f8ab9253a1db255cc0d700de02ea3b6cab915c62b845678ae502de1bcc3dc876cadcf0db420683f50816102414596bb19be32d433c87e50bc55b961e4811702c95b8e0f29594996b33541268249046a119484d8189196a2b6a66fc28b2d7610342048cd508160fd496a824d049208d42328189196a460c56dc72915b65b8c66f428b881a1024145867907ea0d04956428b85160f24124840d081219e41d096d38d6e120202fc05f2da52b5e56b8ab0adc72ae4567816f15615b4e1d083a92da53e567e78e9f03263e52a59ce3729663a52b6ec4c709aa19fab69c293016d0a2e1e483a105160ea41b696dd2da6483403f506795b6419c55856d3881a102433c83c907421adc14596dd2dc25b4c084929d0c620a5414d8962ada70f240b34cb5998a5b4c65a85ccadbb103420483c9074219e435b8481046a044c355840b2dc20a2c18d837f0cd61b6436a870b0f5e18c4308941f0b962ac4b6e906795ae419a145c409051a0a2c1fa82c4adc309343f28480adbf265cb5156dd8b3a584c56d43e188660f82b6dc9a9005502ce02a80b2adb301e40b456d7804a0b3249cc93919f55b5626f8676ac6b1314b1a4c0f981e15ec6104bbda102036256bcad715c52ed65da857b17795b4e26284c90b995b4611a96cf8882084ab66c2352d7d5b2ea7e96baad9309340b256c7859257de26595f6ad8b05a415892e495b72b9456d85a315715b0e39b87d90fc61652b60c7230e4a1f9a9bcc67d28d64de2b5fc4412d6d5af62cc85e28a27144c3ac86eead771c942219182ad7310fc393829923055adeb02820ead6b09340b456b387920592b02d605030953f614a94fcad63135401482ccad5f15ec52e54fd853653f29a6c25f00be4d3256bc57b15ad53f608994fcad470a3cb51548587a650bc03c948490b321fc42c51258aba449298ac5572d3d4a660ac929891b349c40cf88d910920892104c549041248fa46ec19f26290516274848511ba1e4c0a25471809651c2b56d09d25b54abe01c92af25b5480600d9200acb313a40ea9658a2db0b4c8b656ab808202f404f56a983be4c9ab53c87d08c11fce3f982ccad4b0c0c8f356a3851600aa380c0f90e015a863a987acad3f147c9f2569d8d6e0a02b4dc18f259157ae146831ca17f140485f5361a6c2024a9b7c4cb26dd52dea5b8f5d298e3aea98cd31912394ab632582c885030a04956877b0bfa19e2140c67b0cfa17f42fd95ea84f300c403640078502001c13c53018b6a4c02b4cc6d50dc617fab4bc1330b72084a481c3bd0df2240ab4ac1c92c2d5a4e1d08393057146360f9918cad23064cb484931807224c2b28d3ef2ca15a468968805284955ce43e85b6927b5274ab94915a556425c55948fb817e45923a1c8fb289905160ea84e901be0644990912d2352237448a883310861d0c21c8685102e) (ReplayFast.packedGroup 6 0x4c94b30891d11ce0f8c93595108dbf1edc3ad87dd0f8a1f5433289d913ae2ecc5d788f9189e4c946b189388da7172c2f585ed0da6439c5d846d38fa216dc8738bc28cd70dbc1b687e1083d17b63db836f06da220448f93250bda1f843ea841e8bdb2ebc3f28bba8bd70db45d087e51745172e039821b06de0db422885cb173e107c21487b70faa2e941de845d111e247c39845cb88a201cc10d8cd10f6e0ec42e5842908ba223c445891f10fa44bc99285eb0eb61f143ea866513d227ac5e088f9189e358c67d45eb86de4fa22e5c45106de0db4039821b083e0ec43db87c50faa2eb45d58c0b27390a5e0848b5f0d7d0a4e3de896e846b31b458a41098d6604246ae8c6d1a0a318c65484e900960dc41b782a52c7a217a116c4e910bd042635586b3021201045548d7700aa4a4405e925322d601f4116920682d335dc63b41098d664eac668837106de462463682ed0212320c9c08807116e044cac18c9e8227138c9e6410999fe31fc6a0928d194501c640682ab0b9e1454ab7866880df170c227813d0f621b942a9405f886e04ac438405980b2421c02c83c902d2119411a805900be102420583f50792059c089810929da0a5c335405980de0f2402c815921dd0166038846708ee017c149806f0e2a10241fa840d0bd6172c010805900aa5aec3f386b1063a0b122f5c49109aa17fc35b8b6e8b97172c03783c921de0424089802b00be01c4149840907ea10342f587e7052e5aea2f5c6272cd5172e03783c921de0424089802b0bda01c438a8c0f0b961adc2ff45cb80be0a4c20687e72d9618ca155c0392252125203bc48f098e165c29a4071879201dc56e806f00e21c5415585ed2cd60d545b2848085570f241fa807708122b7416240d18eb246c203bc3c900de43bc0848113063601c41498715081210341b6807708c618ccaed91830da64834a61407789021104221843f07420e9431985eb167e17fc1c38acf23fa2ae4917407180de1c541e4807900e2034430e82b5090210fc5b284410816103402f831b0b2a5aec374934b0b96419a02fc06f0812102c1fa840d07920934b72805f16e25314089810900ee1db403c80712d7a132c56d84c7005642ac24040d187420aac240407781a201bc5b894c50212044c38a84d32d4617fc36f85ed230601dc231969281a310342058409049a5b941e4806f00be2dc43138b5b07ea0344240833925592dc65b8824d00be178a5b8c3c9049a017c5b88add2dca102420583f5081a5b1a5b8c40b049a017c206840900de1c5414996e50bc657dc366953c96df131c33e85fe96cb42442ff4b5babee1b325a2c43f067e120256ec43f06821202289c3c10e5d0a562dc85de84c306540cd81991ca63e9cb4a8f1c80bf0a5402f87d30fca1edc12696e505260fd42068add0a26246c43e912f168a15ec618826118052d1660c8bf90e8e313c67d83e102da1674b688b8c95bb30b42bd8c148a270934b72840d0fca144c3db872a8a271bdc3798c16852b102c3db87e5081a0fd414987d316b62dbc5b98b712ae6246c379872a851f10c41ef4261881a1d1c1f08c4f19f605b42ce96d11731017e130805f08ce11dc037840908160fd41e494c502260424289828f00f2534414b91831a1a0b446434261879209340b285130fa61f94233829480bf09341e4816508ce01bc38a83c90226042402f8b3f0dbe0984b5a405f80be144e3e987e508ce0934b72806f0e2a1024205840d079257dc2e981690d9a144c36f85fe8a27103420596352bee0424089806f0e2a0f241b682611212144a369d4af15b9017e233824d0da60f240848113181e102420583f506da3a546bc918300be52f4b6f46d38fa61f94233824d052b0a4c1e4836d02d235e490682950c650a4e369810902261c8c20483f505264a7259fd6950bfd2b8622187b095bb124426393790bfd2b5e22187cd09012b3e3229442955f479c72a96471c6520ae4158e311c9238e40c88e5a8fc7390c73b81991c651b4e1e48cd502c901be18d806e85170a2c7ad8f1e851706540cf8f0a81a3119c2f1406f81a201bc369840b081a0f241b6828b15c22abc3f18ae085170f240688c0f00de1b4c204840b081a0db414587e3155f09242f1429388ce2d92145cb3f04da2b3a068ccdf02261024205809b00de2b74145840d01a20a4c557824d15ad2abe72f85f71ca90a4e205806f081a0f241b68ad705261f8e23b84670fc64702149c3c9081a0fd4205840905162b7466f811300de026c068829304360db4084805f155e118cb624aaf955e390c73d8e7f1cc60654169876116892abe55781950bee3932149cc8b0bee31e2068c40d081601bc570824d0da60f241b68bd3196901be66f811315ba1b4c204840b00de026c74a405fa9da5894b668203099e134c02f406f8492361c369806f08ee0d542f18c1e80df0fd42058409173a337c0688109051635dc03780790492044c1e480d70146131c26582c92b7a0a4a068cb9d15ba1b4c14580d12102366c25a8e8a81a3092466f810902262b74369840907ea3314643917b01a133161248cdf0226102420583f50146132c06c833f05912e766c38cdf0226042456e86d30516102420583f5079239dc8138d330146131c2658cc51c3237b47ed82d3054a2e74b5182b89b0f337c089810915ba1b4c145840908160fd41e48e3f0136))))) (q (q (q (ReplayFast.packedGroup 6 0x2ebeb01811e975b159426790b685831e0c17082c0975759cc0514ba9887e0b325d3cb9d0cf92e961ff82ca97470edcb304ba18e1e14b23bdc76f0ef646c25cec7770f1246c25ccc5570ec215f25c6c25f061e53c22dec5bd28792dc6144868712212d96219913303da21064208884967f110410b4b3d835a31a259dc793215a1a4426086010b4a14e4ad848d58a3e12142bf88d111aa21dc44c863724ee448259bd1a311524df42c0435b85b60d6a480c2d525fe23e44808811101e42d400094469667141445b8807006e4d9a583c2d315cf0a94a474adb8362585a567c64b09be13623e6c7cd0f5d2b363a083e095970f3414682b895730794559855d187d2aa61f582cb04c62cea4f5d3dd042d27a626b878725ed276627982f10f261a4230ac0650c2a12a24ebc2e329e124e626f82e32d55241e2e788bd28990176280805c920752ac05a48c58c8a17742f188a589fa1ab48d9452581fe1492447c21f272d222e111938a904b0ef437b8221249a209488d4861888647da3fec4db20fa58242d747e19572036a3eac44b294d1db6384950c8dfb1c2c1e5837e8ddb04b428380fd0a7e43dc0a646eb8e12437a364c50d2695149637e837910da1ff446289370a4a1b243b346e9ad42443433e46e7856a48ba36fc2eb039e1e34b2946db839e512a333c4e909ce38b2332cd2b06df0dbcb278d7c88ff162c29643e38b1214b21c1c53928e10dc631c84f511650dbe6ae8d0500e60c1412e8c4100e6354c682425d9a0a0dc41b7825d05b60f8a12ec6eb0db63414b2185ff0dbe33443328639090a1a0c062806902120e741b18383010e0c140398c39194611fc9c084f50bee0ad4155880d100a203c31785cf10ee180430b86670a12097424b86fd0e7e23ac45284b8870731fc36f83831a091b7e66886571a0a494c06781090dd61b6c1b685ff15ce2b2c13782b51579046e0cd811a8ccb48c468246638c0215822e5c55724dd0b1684e92fa846b01cc6ae4161847a02d2084c5cb02c233fc03982c51a2a042416782d718e6070c11a95a508f21afa2e5c10905a63342162cb0702110586b218cd102120b3c35e82c502c201cc23fc2d718fd0b1635e8109059e1b9c36d837106de0db4162834106861074667878e87c751fc985416188ea11fa084c161021258341f1447f8dce1b6c1b7836d083a106c0e3878e821305841f180c5021211fc2e580c5095e571a23fd6331a8104260b0810907c611fc48345cbac66348a23fc0c1018e06d467643e388fe05841f18c7f05b605842e5847f07c631fc065804106e20dbca3f809e87c704240b08cd10c720dc41b7836d006e0b64162834107c5172e23f810902c2172c6518c5d18fe13d416c837106de0b1417685eda11a46022e5c47f021205841b8836f194631746918cd109ea012c31c85f70cc623e440882db24aa0b1223fc16108fe354c039447f82c234ac1c1ccd100e60c14641432b8f72295a084c1091b050a5e17884f510bd05860b08d5c82d319c43dc8a5482c30a5c084839d0722334432b86bf0c420ae41c18cd1053e0cac31c84e70f6e01cc2f6816102d231cc9288cf682d333441b18169007a11fc3328c7088ff334431c836326aa11fc40688050b9e1b7a0b4cc992a1e31da0b0c657020e01548a580c3239605a4b1d8d1b02c234dc40284871a1e332a1c1ccd106561edc32b80730b960e0c06491a719850e0e6688363070631cc6388c770ccb002ca8c45cb820e2afc65c438399a20d8c1c1963b101a20142e7886311c21994aad438399a201cc65b8cf70bd617dc0c79360865734ec6688657073a0e6c1b8836f020e0c7416684af09a245bc6ab4297821234141958d5d19a2195c35f87b7052e0e0c2e581071a75172e668839d07360dc41b7831d0bda323401a8091101a173c16686372a3e34ea1c1c0730706452cb158d488707334432b836307062404407800b193212bc64f8d4f26aa172a005c4e70c7223e446792cd1202219440882f1222a42d4055832f294210bc00585a129821d1491c438399a20d8caad85ed07064d5440688050dbf218c47086658cca1b4e2738639259a20441789115216a02ac19794a10e7610bc00585a10cd7530491c4665aa3232622f6cd4f1a910e0e668951918ed0a5e6828cb1052d0cae6ae8d05052e04240398cd10cae1afca068cc300e606fc19580730bd60e0c56645eb86da0dcc85d438399a201cc22f875b0706556a22fc36f06da11e420f43839202203ca4d8c82865701cc0de80450dd90a5e084836f06da0a5c3db832b1a2e33fc0398cd1281a11e46858383083e106c3ad87d52ab623e44808811101e0b7c67f807318e648ec65b845f03363324670919719ae436c64a8c5103a64bec688445f86de0db459e8b33166a240c59b438399a218e4039821b186a0d8c0c781c3035a06fc6398cc9196e156491d892b006a161c40291672aa21bec3a0848b09122764475888d08bd0cae14b81091aba0e0c19545cb98e2041c63b438380e60e0ca068d8305e232a42738073037e070c6688657020e34c466d8c7687c7573423f4383a19e01cc0e18c8286573344084837106de0cac31b8639059a0b2c17682df219e3232195c36f0b960cac5d387e517510cae2e58cd10f6e17ac2f686df0cd61b4c1c18431086610d41958861227220c433283e3175e1f445e043e38e82) (ReplayFast.packedGroup 6 0x1044056829b15ee0624127821b025620dc0b58b31228a55943d7859d0e722d92598cf1b1e123c4c04c86731e1e38bc78b8037186905ae1aa87d10812103c20881470536093c05683f703121f0441b812b02de086c07c8bf50e822d942ce816b15c125063b08e50906f05bc10d85770b2e026433986bf1282065c07c81a717ea20dc43e8acc92833c2c5e1964c8f830d5422187d1081210440a380ad0536093c5868b0317062e541da80f912811656167835508861f4420483f7081e10440a380ad053606241278b0d0f22114428a85950f822c0c5c18b9501f60ed44a0d4db10ce21f48748b2516f91f061b3816f0f822c3c58f80ff10cb15ec78947c181f63c4c7848f1b196615ec5fa87c1076a1c0c4a0837910ca219c1998b81065d2bde0c4824f06aa110c3e88b0d004e0074263811d0b2e2bdc3d786d500ee261c4e189a7150e297407d816f2d5e3c4a588c16f19b52bde26384cd233d25fe07f80fb12f90a6e16f829a8f533dcc7c084af1f0516beacf8ed6842b08544ca429b86aa1f4405680d716261a6c05c40ad881e0fdc3e8844306aa08e42408397053602b4b5b8b3f004e16fc8a2809901ad02b614d869b0d2a08e422183550fa212041e883cd075e0e5c0a38b0d0822103c1fb8409015a16bc3d885bf0b72170c8f08c1d0f5225fc04c80db2a4e02024bfc69b0d2a0d9c8a28597004e007408e88791356268c4ba89991662266c0968431198521e641582eb21020a2c79c8faf03223dd23d4c4430fa20d541fb840f047212041cb829b0b5e1ec42dc85bf07a21ea454091448f530a6c05684430fa20d541fb8b0d0472120434d809901b6549c1e680808d2752ec73a45af8d361d543d48878853708e422183550fa212041e68b0d0822103c1fb84092aca1ebca0b829b0b7e009c00e84c7031604742cb89e10d7e19bc175882b042b266c13789a8828f1f442218355028e08e42408395042a1a6c057831c842b16bc0a3823908860d543e88481075e0e5c586840f07ee10243498755042a559443cc21303161ff60129188842b0d5422187d1028e08e424085af075e2c3420783f708121ea414d897f144208544ce46938f6216e45aa8b108b5f110c1aa87d1028e08e424083d107ee16bc3d885b917fd16be22183550fa2051c11c848107a20fdc586840f14820f341cb875505361ea48a2821704260264056818b01b60064040429b8ea61d541aa87d12aca171466a41478822103c1fb835508861f4420485af0d261ff45f48b8716ba30141b283b5043a04ac07c94db10ce21b43fd814700d22bdc37187550ea62c945f089bb18021a549cc8cd7072a0a6c35f913510f20bac06a4b258fa20d5434d8b1385c21afa57bd66f0f5e2f8434a8c0113771c7c5cf47fd8d260d5422187d107ee10241e89135049e1ff44dd86f10daa1c24383966f0f5e1a0c5c28be706aa0f4489a824f081e0fdc57b8b1310ce23bc488828917b92c4e1da8379223603e45a94af7876a0d9438f8bf717be446c1448ce093771f441e887368ffb0f443e884430e6e1b543d7869517f51a4e1fb835508861f4458685af16260f4489a824f162116be1aa84430fa22c3420783f708121ff4b3787af0d2a16bc10d824f16221c6c1e18693169a2d645928ccf168d1a4e1e1869302562d5a349c3c319be2f9a2d7c4430fa20d5458687fd0f5e1a54b3787b10822103c1fb840909020ebc1e6869316aa2bdc2d78b3513752d565f3821516a92e7e144805e97030a1402f469392fe2c442d7c6930b5e026405c80d6961b092485447fd87ee10243fe83b707862c323fec7530eaa1b8c208840f07ee0d5422187d1081233241278481072a0f3466b8af7170225fc2f185e10ffa1ea435f4b81966a2d5e10a8b80966b08740958cdf173e2fac3798b35105a50aa59ac06b029d2bde5a68af716b22c9459a82870df20d9438d872f123609bc02f8b57168e19bc67bc69b0d7d33261fb840f16aa2e14588821d1991338602f88669993103c1fb840917ce2d5458880f90256332266fc0f91991336e0958b6496630a1c1448b3099af1a549cc8617091a13dc66ac4d90ce61afa667c28906ca04ac6608cc9123603e402f8b4699933304881814a998b538443342158df203e410a8cc099874ccc6604cb781f21bfca6942998d3e0a643524cb589d232c68938504993f10ac14283b925c530d63b08c3499331914355869e992b100c166464d82665b42294c5290a561932646d4d524bd322ea67945698ef0c0cb034c73975a42fa5adc039288d27a63c686cd13d22d6a61ad17d18d9300e6128c270f7e301a0cbcc03032e30d46e54c638bb2532a627d2b10d6e318a61cc24b010130d661c8197033a3d7461a8c3b018a3e4475d95b7270130d60cb8c4f186a31cc08380351f223aec2748c6c98e7065c7b94c7189ca31b69e6944698c704ec92741f983f2542a627c197033a3d746278bf898a31aac9c44c4f9ece4e347c78c4d89ca31069ea8504987f204431c8877002242d2601cc031873065c7c14c35832e3d9a618c64b05c21b32616c7290e4e129260fc75b27d53066170864b21822eb4af44c17a88e427485a4c1585e243d2605c2d12125300e0cb84b51ee52fe60cb81a31f192f4e7a8819b1e212f0e7a293ab2ba12f063c186b70cf12eee65683c9189a44c25d9c3970726085a5d8c0ff06f1)) (q (ReplayFast.packedGroup 6 0x189c3108b83180205a45268a5517ee535c37d85e5137a16742fc8a4b11d216cc8728a49093604bc2a04c01962e2ffc5fa8bf318022fec602caa50f762a8a600cbff162e0aec5fa8b6b0c4e04243928ba697ff2f9c15d8657162e124424689db13de2e1c5ee869d13ce27844f286ab0c4a505ca6b89e3136a16742d986fb0bca277c2fc849b025e23a4872854082d3294c52b816914a12fee3df87bd154e19c45504bf9962e2fac3df87bb282e2a925fbcb1714aa294c3dc8a57282e292a5fac4d5098e18ac3148676971f03545c742bb857627541708bf389aa131c33e86272db9275626a8029126b0fec20882ca91db1354263862b0c5219ea15dc2bb13ce19c433689cf13c6103413989d285772d8c58b89ef13ce1aac47689ed0f7227c44f084430f5e1ecca0b87390eae16742d989b513aa277c0978935078a274c15d8cc0926b44d410d824702922652476c9e713de195c26a84c70c3e18944f2867f13c6179437d85f911da24d41e8840f07ee26544ea87410ed615ec9a289dc97df279c1e68a5097db09144b74beb8f7e2a025f4c98d0f7e26025f3c4d500522f8617082c697bf10f41664bdd93de1eec4f84bdb8b66152a5e9c24f12d92f0e392874b23612e9e26a84c7173a0b8433f4b9f8e02090c2114b8f92e225bc3df895e941f1a645074b87970a27ba5c1cb8315312e164ed87bf13d92e0e54b87bf149d2d8e58b86b916c62d7c58f4b6389aa131c173867d0e461c945b18b8195422a743de8a5096c70fec5b14b7d869225b25bac9e716db09bc5174b6b953e2a743df8a5096cf25c41228a8696cb2a843de8a9c96c7135401482dd05952d8655087bb153d2d760ef92d696b300a400e8023004e258a5abc4d3003a009cb1281b307fa04925aac01d00464b9a542c4d315092d4e26984cd295e17424d5c9ab0936268a5a7c55919b12d3602992ae96970a4430b4407880e0b2a5a3d2f9148d2cd62c581110a5d2b2e26a8aca9663131c00e809f081e0272593c95b12ca09bc4a94b25898e007401380a3135a087411189c714a20fdc57c96be9647131c00e8114963f135426382e7174d2c7638b853296330a7c0a0807a962f41542468b0fa2ba408a584c6f70e552c0e00e848f004e0564a3a4aff89fe46f204dc043019606c404d4afd825a0f0c885872c95f30e5c8954af780b6129a57ace451c6a06647454af183a62cf2570c64b07d60b84b4782ca959700a41654a83835a2a0a542c027030e100c0c64a8383e631a24ddc3eb05c24f024a0cb37116d21b65fc91191e7121862ab883f8a3e51048904837a7a244823d2c7a520251f56b6b818a8f830b5414b82f1000243323aad6ad229d1d4e07e816a8e030f341a891348313441c0c4400b8016556a34cca1d0f7e286a1c6c6f327161cb41c691048ce73fe477f80c51c211706099844f0b72084c8798f5f0bbd04d609a81330ba116ee1e7843f0faa0eb409a85d08b2b04ac2168870867310fc19c848088b70ed407c86ff21f107b619c8aca834b538448d41898856116a0a3c6290cf102b6a6c81a51076221204cc14708860a6c23880990fa21d54056966f03da135c1aa8b0d081e0fdc20494092dae04720a3c29b01321f44430840f0822132489f856f0ce601a40648189028d130e662816a828f1f4404c87552cde0a6c127840f1696110c3e880990eaa1ebc34a829b049e103c5b381470862103c3e8809910c216ec22187550f5e1a542ca829b049e086c056836706aa2c34208840905121a643808aff15f204bc261835508861f44586840f0812170457a4701969e04ac1da89bb25691a665938aef164604b46c44673853611c404c87d10eaa02b4b3781ed06aa0b7c06a45c1876e0ecc57e862b15e1165638f872116c5130e3fa887f08c10816390838f119a15020f6c7d108861c9408481210d3251e20f5cf13032e39220d3c1a5032e069a0c4d4b3032e2f4a0a4c16f16c9048610280ba81330d5422187d10812103c2088147015a0a6c238824f161a026457d8b2916da2d3c59283b50dfe048407980fd16c22d2c9a28b6b0e3605243d7869516ce0a24aa341498dca1b54299412182d65a9c4334099853611c4127821b015a0d5422187d1161a104420784090e4a042404c80f3024206245818b83172a0ed40b5886d0ff6538c5c7850d029604a41d6854d0a9e170403284a9211605240358b7483130d5422187d1161a1024207809902421454079829b049e086c0a38411086605bc0c48b1f17ea2a14541812b0b2a20e441f8881034a07ac0f683e109e6155c3a484c28b2b0ed443583790e021be46108625185506260a3816f06aa110c3e88b0d08120264079829b049e2b34440886b03122c3ca6d83b7106e2c720c4c86b028e1d0421984430fa21024079829b08e2093c10d836702562d942ce8ae12732559436a869b02d62fbc5ed828928261cdc5f9416b876a536a04cc29b049e051c20884090b2a1f0404c816b17da304c1da80f90dfe2b34a6f83788133051c3e0816f06aa110c3e8840907ee103c20880ad05362bdc0c4824f04362c3458f8741159a221441d87530ce602640cb8f1b034a1d8478b40998132069c4a08b088ea71f442219145272a55943a9859d09b22d942e0812f162d2c2604c86731c9920de312862b163209bc584416b828e1f040b7835508861f4420483f7081e) (q (ReplayFast.packedGroup 6 0x2c5c248848f0eb61eec4d9841f203e43b43b087091e7203f44d0421597a626bca868707135a18ac10a4bd3975205844cf810f162e1efc3de89b1134e26cc9d3810d0e1e1c444c989a1133620944ba85e3134e092c4a74ba982c2267c58b8491091e2df45d489af0f7a26cc4d68725174d2ea60b0899f16fa12442478723135a2e9e084877896fb2c5c26984c7003a123c01389b10b321efc4d7876d253a1c24557c11d0a65265e54e8aa10f722a7a3fac70f0a6519ee269870900ed19d665c877887333f7c1688e7a82c319d41cc84d50052265c33d8a9b02c119ee121896c82c31fd400e8027023a135401481610cf6134c0138aaf030e08e44b649978cea0e6426980270812103c1fb84110316265c5578b31164b093c53f4aaf935a134c263816917a6165a4cbc01d004e04743fac24d14fd19d626a80290fea0b1c1cc8675067e25b23fac67507322df233ac39908a2134c00e80270cea103c20483f703161fd424083cf135a2fbc08e86931662265c00e8027023a262c51780f91e3e0a9459280bd1b6d265e7ce8f6103223ca23fac4d500522ea233ac4d5005219d4240843f058d19d600e8029078a0f3c1cc84d5098e2eac26a8029003a009c16583f907d619d21ccc4d5098e00a400e839917560b7c1cccbdf0fea2c5c269801d004e1f8c5578add079e0f141cc840f07ee10440c5811d0d2626c44d787b9136602645d343998fea2abc56e83c5079e0e640878bdf0fc6042458b886d140e265c50487b919ee282a4cbc491003a123c0138996955f1fd40878bdf0fc60424248801d091e008c266802717f602dc05d844109022c341cc83c5185621b45038c531412265e2098779132e04745574c53962e1ee44fd8a0b0b721782615c4d5005230861fb82cc97f71fd45ef87e3162e134c0138c01081e10241fb84110316035c5d34bdf8fea135401483d115ba2f7c1a582c697bf1fd41e88add09aa00a45ef84808feb2fec3158c2b0fea0b7c6104c2b803a008c03f824901011fd6610810f17f60d2c1fb84d5005218943158409059a1afc3fa831701aa254a3fac10f0d7e0c5c06a87f512c930860878bfb0c5619ec00e802308ea21b44e78957049225e4040806b1bd52fee0878bfb0cf611d443689fb049e255a600c4d52a1119ee263801d0cf52fee1a5821b021e407c58b8409081e0fdc20886bf17f6093c11e824d12de253c4b8895d12b6252c4a88761076e05bc65b4bfb87ee104426a802916222f9e34d82cc974f0074013896f12e2253c3dc869312e604741e7913496c716e4879486dacce59723f1c34b09aa00a41a082c68d2f27bc548826f146517965028a8d0cbe2a7a1d4cb1709aa00a416382cb168a1a6c1fd83d1162105a643687e282c30fec165410f821e2d8c24785e502121aac0b4816117ce10fc18e82e116ca0ea45d396dc82c305a434b85e50212043c5b18b170922123c5b283f7087a5b742fe90ed162205842408399174f0fb488b4b6589aa00a417082ca96232a0454487b9150d058601184cd049e058254dc3f50595236e4e189a714762c444c341698bca043c0b486710cda103415d46978bca04243918b9d0d2d1fd6137895a8d2f2d942f2c4d5098e1794170867c8ceb047434989ac8bcb179433a467b8146090c04f4675821e10340b48a0504d628ba2f2c411021d0cae3878534821f0b840878169162e27dc52884d500520b2c195826d14990cae248848f0c4a19b42fe8a5314aa43b419545378922123434b908485775854135826d1455043e5b18fd9057611440b4829f16c62c5c248801d091e008c22b83270a6e19d42f2867b0bfa43b41528dd1021e2daca868080821f17f400e80230cde020420e84210792043c1bf467b99ca2e9a2f2c45719ca2d8433d8c050c4a2e9a29bc169064e0aec32b8b170a6e2d8433d8c050c3e18942f285f9950e1eec54445e58bf208ec2f245f992e21eec4b945e588a6115c1dc829f003a008c2f28971154e2a644e5824b0e3a0a1c4c7808100d604ac62992b68bcb114c1dc829f003a008c3dd897315362a4c4e6824b0e3e0a1c37d85e5132202042fc806b0256236c62987f48a6f05a415d829f09aa134c2638491003a123c01180270a6e19dc4b685fd21da29fc51f82450476092c4d68187138e262c040816f00d637125f9c26f253a28ca29bc2bb02d21aac29b8b658c4a0b84b6e4537962e115c192845109221234507869d2cde535c5c187390eae1674143853717d61efc5fc85b312de29044e48a71048a04bc0a489ae8a6f2a8c4b88a43150e091411d824b1362272c29b898e91db2fac54346f584de2a4233dc7bd17f6282a33accf908ae339a15dcd2f16be2e720b4c16905761c8c857839117390aee15d816917ce123c33a90e3089a4e1c2ce8a9d077a29fc08685b3138e29bc09788c707c6298a33acb170cae0aec33a867b02d212445f3848d0d56421437a8a9702122e7424687291a3e126c53846f5877a1ef45498a9b0dea1794a0e467b89aa131c33d8bfb153919d615d8169162e19b45b281690cea17f4474c4d5092200a424790ed05950aee0b482bb13b623a44768a530cae123c2468a510cda18845268a4f0dea17942fc88db123a2fcc4c0941f14922ffe24d900697e70f0c8eb48e9857605a43388a5087c71c3c1f1416997ce0aec32b8b1717fe2fcc5fa8b6b0d56) (ReplayFast.packedGroup 6 0x424248848f00460cac32f84490eae43b45b187af2cde109416c939b23da1a641678b8f0cea2e1c1928fd71d8a398c349c0372b7119d60118027236e0abc09f949d21361a4a32fc32b02e605c40c78161083d0cae0b8818f162e05cc47685890b2605845b5810f06560df42108cb30b120cacb58837d8922123c1be90ec8b27134c013818b16c6061a2c4cc050f7e1ef4553432b831e134c263848f02d2085658e859882e705cc10a832a880b092c4af432b82e2063c0b08b17003a009c19581250e1e10142c48a4b0c0e29fc2c6c7250e9604248d8440582e2063c00e8027024a0d1e387848f0a590cae0b88161091e0d1c51183b70df21014660891d10d22ec41958a46880b05840b88a4b0b12291c07f8f36868f2c5c24787bd0fea0d1c0b8818f098e00742028171031e127e26980272765101e0c784c7003a101608a8168868f0d1c0b84401937203fc4df434789a6131c0c785930922123c013878b068e1004392810d21da1de40c381091996271c0b78a3e880329a407f8a34868f1244247834682e705c40c78491003a123c0138a8102e6162453282151462049407f8347997619d210ac401042909d61e4837e842b1354014827482e7123c5d08a9d02e22a0426a8029042a1d440b98275882e0b2a0b9ca65031e00740138a31024a03fc0b9421594ca043c0b88a81031e0074013878f22221c445478a31024a03fc0b9840504e6281a0b9cf39031e134c263801d004e062c52081691e160a2c04e816f047627220b8c171042a13540148ba482e305cc0b8821502c2043c58b8491091e09d42f8849f0b1a2dac476901f0b161c6434b8aa31462301432f90ed140e101c5ff826f170e135401483468d2f127c13a85f10b1a08540b88b1702e623b42c5871902c2124424787bf0f7a2a9c8768b6708390d1e1a38499059916360b882150b1a29fc58b8173093e08540b8858d0c0e1c94248848f174d181e54487bd1501127e24f872302e212de248848f0ef20e44857449f84ea17c424f86970c562a7a24fc275093e2db425b826f145112de087901f04ea197c10a826f13ea101c4ad449f82e62c5c246849f16c229fc4f38cb714de333c803449f84ea1bec0b98b1702e215dc10a810f203e1d7431589d313c22f741b2858b196e27744ef87210a0e148c46085f30ffd09d60b98171042a05840878b17093e09d425b8c2b13c618ac54644b796d62e1c3138a910f7e2a3a24fc4910b1a480c53b4275842a043c13a8a8d14ee259420382ba84eb05c410a8161021e2c5c26984c7092217fc615871316d6164413a8a3104d6281c4b78407848a2f7a13acb17021e05cc61582150f7e28cc5b3826b141105ce0b88161021e2c5c26984c7092205cc2f885ff18561c3438a871314a629545b58a230b221ee480f86270c32330452b89db149e246c491826b050e2ea447788a70c0e1d0c25b417382e208540b08a4d02e629542c68a4a82e7043c0b9901f042a058458b865f13ee101c52987b914ae292c24f827513b5127e0b88215021e13540148347038e100c5ef82cd17fe1266226869b2bd5101e0b0810f02e6085413a862b13b509d65fd901e82e705845284171842a28b426a816102e2101c52a4171821e05840b88c2b149a05cc4ed826f04da2faa0b9c62b14a105c658b810f198a1d6c0b08945090612345298b6b0f72407c52b8761170a18843138a4f149a126c24c849f0cbe196452489f700de10542018a85137a288c51b8f7504ea09a40b881730ff12e160b08b1714a6292c3dc8a57021e1d6c5b5901f170a2fec52686191752293a5fdc65f04de2fae4fb841514452ea60b0810f091e1234300849b0c622924b4c9112974b10545d24a2d842a2ea45fd8415145a2fec58b810f0f7e1d6c0b08b6b17d643ac1a6896e97d72c5c08787bf17d6115c5f68fb2945b2c5c0878cc50eb630ac5168b6114fe2a345178cb714de09bc4f38ccf8c46332624d8a94998b12348068761201132de247848d17b528b60878c2b162e1eec3ad848f091a407c3b090090c5632dc30f8a2704de2f744f089e509362f6c4ef4a27891e12345148a35145a126c5ed8a26996f1234804848f14ee2a4c30f8a8b09362f6c5364bfb821e32dc5fd862b18562814546865f203d2fee0878c2b203e33145fd865f0576278a662c10f1856273c94e82ba996f2c5c3df875b02c213540148b6b196e30125d4c4d517520854203c4190052101a5d4cba9042a2c5c55187bd154e05845b584d500522d9c65bccb7058d330e248826b04da28cc5488cb98e2a17fa65bc4d5005259bc3ab82ca99670cdc67b4bff8046133405a80b70d36505a5efc4d500522f7a5b3cb1702c22dac08784d500522d9c4b88bdf812e0d3406b86bf08064a8a5d7c34d12e12ea610a8ba917be10545198cb307aa1cdc00e80270e12299c5ff898f175e59925ffc48f091a507c3118a7317fe2a62659ca33021e30ac548826f13dd314e384852c985712446154bdf842a043c2488bfb17be30ae38385fe97f713540148ba497bf2ea45488a0917a709cc5194ba9842a043c26a80290e0a1e3c3a884190595085610a899b17a64a744d74215934e2f4c4d78ba902c2267c087801d091e009c1ba83b1042a25d408e8bdf13621c1429a878f274e26843a889b30e06446c4ce957310cd2f7e1ba8bd3135e2ea40b0899f021e)))) (q (q (ReplayFast.packedGroup 6 0x1c2417b8b7d0a590f4e13689dc86fb054c58b8491091e26b45b08a19138e0bdc65b842b14c629bc39082ef151a18a438389e72a1a43b41dc8285064a262c51f822106ce165479242ef8926043a0b9c0ad02a6043c014801d091e008c013817316fa1894b6d849318a626820b9c0ad02a6008c26680bb02e618ac177433792c2124c4b242ef85ee043c17782fb92c2124c312896485ef123c2c58c5285df043c00e802305ee0d3417782f9891a56ea17bc10f003a008c06b80d9012e0bbe040876d2a1a27e4383849313f90a3e50a84931421076e4e28493137d05ce1228959048a254405681530482091410d894b025618ac4a9806b050a0c944144153962e1efc2288023099a26bc5b588ed0b12054c0b98a410eae59bc05d81db140e2fb44b7834d012e035a0edc4d5005253ba0b9c153162e11443df84d500520f6c3a0817317d2076c1d88a310463105416541db962e0be447683db08a216241188b6b03b60a3c503833716250a3e26a8029059e0b2a0edc2f911da09041b389c9085a11445b58491099a1234507896f05de281c191828f1102220c43f885d111a11640ed82830512185c5c141db90e6076c17b42f991da09044e4842d0b1211445b584cd0d061a5434d8b83141e0a244b782ef140e0c8c147885905f10bbe1a680970fc105ce3a0836708a22c5c3df88ed0b1208c40a989c9085a2dac1dd8221025605cc43981ef83de1a5434d8b830512283a0f7c283162e2dac248848d0c2e2e0c1448287141e2e1c22694d7067a167418e80a503de21041ef4231962e2dac248848d0e3e1c845c18a710d2a185c2d983a10f6505ce58b87bf02a62724216888121cd054e58b858911da11445b587bf091a113c1188bf916c616e403793990d061a6c5208a7117063074507907f06ce1d04144817302a62c5c2288b6b11da16242dc844f27322e0c1448215026605b410b9133014a2ffc441942f10ba2e1c19282fa82e7113c2dc8b170f7e2d8c5208bf90d3641fc246806f2732307453882310b822c5c3df828906ce054e4c683bb025a1122056cb170f7e114400e8027031e054c079845b16d623b42c482ef023a263495c811f06fa088c5208429015a272422785b9273205ca056c48f02de02b42bb852c85df063c58b845b11da16242c9845116d603cc3df848d042a272410f874b085a045c3658a3107a629c41b283b129b62904390812f10ce21a43ab90f310e220f4446966f0b3a07bc22c82ef141d1d2e10f80f3031e0074013812514ca0df42bd8a41085205bc056445b831e0074013845b0eda4a74092445b831e0074013967482e72e0c0b9871f031e2c5c47685890b2611445b580f30f7e124424785770a5643b4520836708520f4c08b898d0776088c056816f13922fe493d869b14e2283c0968289089321cc44090e887a703cc0c7801d004e28c408e83b129b6219c43e8acd1392085622782372d2d05ce38f8b170b1223b42288b6b0f7e123c29690d30e2e4e6cb378a3114e2283c1b283b129b610ac144886710e204bc4e48161889e53ca0a9c16102a6112458b87bf0a5e05cc10a8a3082e72c5c476858908a22dac3df848f091a0d941d894db10ce116c5f486cb14e214cc39086d50e2659bc5478a0f085609bc5c3862107a62e0c0b9828910e1116e58b87bf11da162424782230a664e6c538812d08b511260c78b170f7e134c263859914ca15ec3a5415382c21d740a9427596ea2a320a9d29d031e181c2978451021e1fe413a862b0c4a11240a98e3884eb1234531857b04ea3d0a3fcc18f0c0e14bc00e80230f1e02043fa807f0496178a3fac10f14fe297431287af892629da3c7c10f0c5218ac3c5ca8d0926298a3aec161031e181c297848d0eba5abc2bd819b14c629a430f8593196e2984786849b14b11d760c786070e97043c2468f43095e3d1a13ac4b11b7d05860b0929d162e1efc228810f042a1a5c53280fb17d209d438a869989262a3a34bc48f0ceb1c5c29a4215831e134c263848f042905860c78b170f7e114408784d3098e123c24681610aee165c2cc860716d61624518836507621bfc07c8be90d9629c429987210daa1c4cb378a8f141e10ac1378b870c420f4c5c1828902e621c443d892d11ea17dc3b589110e821a0c98e8a4082e704a40978165046e27220b0cb1702e614bc0b081712a1a19d4383862b089315ec224467582e21234a8687070c56187c22480ff144e40ea224ca5f144a101e13789dc82e71efc51880ff0a5e29920b8c97f144a03e44c1416194c603fc517410f82e6043c0b8818f0cea181c2248161083e0fac20344b78bf2292a087c10f02e61c8c25b410f82e61c1433a844902e2063c0b0810f09aa131c266878f23761d4420d82df02d119d6224817302e2063c00e80270cbf04943b6811c8c0f134c263848f0b321c242994449a53a05ca195c607149505ce0b8818f02c22c5c26a84c70052008c0b98b6b0656294c52a87b914ae292c2c9865f08921d5c8798b630f5e59bc163960723da0b7c5c7895f01ae44fc58181688cbf05c40c7816106562c5c0b98a5514a6292c3dc8a570b26043c5b5901f0ec21d7426a80290cbe26f45f38bf68cbf28dc0c784d3098e123c0b783e11eea221420f85991076069c10e891313010cae0b8818f098e007408a8171031e2c5c0b988ed0b12164c392816116d6) (ReplayFast.packedGroup 6 0x29245c18437025e0a2425b814f080a26020a7c71b0786053c41190e50a7a21c225bc48d27ed116e05682391496116c11d895e88b702b411c80ff1496090e10d81ef048a257a0f7c02709a6063405689bd146e1d044cf83e102de2204442886b1076069c2bb857b148e07bc4c0837d144614bc1db80f329b507be219836700d602b452b8b1716d604ac0f7941284732c5c07f821b00d600a400e8023004e090c0c78149162229fc4b1844304722c344e18987087e28ec1b3874108662b3446d88810b3a504cab293990d3629e41448a128293090c10d823d049e09344b6895112e6252c0a4843f12b90526095844312da0d9c3a0843307c20524440859d282655949cc869b12ce0a244ac42438486091c127894e848700a400e8023004e269c121896288b315dc29a443f89aa00a43ab83f7024759bc16340ff815a294c22c8a8080d702b458b879100d62c444cb80ff0f72294c091843f08b3093c4b7443f962e1ee40a5843f087a28c424083f708b2281a21fcb170f7228c439d871d09aa134c0148027148210d40a58acb081e26bc0c5843f13da0f3456e82cc887f2be437f8365091a0ecc21f8a1b050a116c240844113920f840b788811eba21ac439821d176204bc4c68a650d9629c222dc36507260f3c4c680f929b6219c02f845b10e110fe1d98365087e14dc56e8a97079e0a1c4c680f929b6219c43e887107c2116e09689c914e216d41094459879a09ac4f6412380d602b458b80ff0f72294c3c889971622135401483c502462b741fa82cc82970d544b74123962e1ee410d823d049a091c4e4898d135e04ac09183f51481048e39d848f091a05242ce85a30a9629c207fcb1700d61e4458880ad14aa2a8c07f812314ce11644c783c308b6086c11e8247139626c409580fb02960fd44118a4310fa1d1c1f0445b815a295407f840b162e01ac3c88b110246134c26396bc88b3134c266824d00b204d42f0412380d602b452a8b170f22265c091835512e1048e3c88b1700d6265c08480ad14aa03fc38b840716220f140918480880f135426983a5087a03421bec48f1225048e127897081ff01ac55180ad14aa2c5c3c88997162228cc1db86f901fe0f341a886211532189c54891d712362474477886916e2287421f83392dc2091c4c7837901f226c207fc9ef14661bd407f8a6700d602b452a8b170f22265c58884d5003a123c2668027091a18643898a990a6614b42c5811d079e09343658add14e62874354812285df0e841ca835502a7093c24040ff821e03fc0a9806b162e1e44313899681ff28cc4f7806b15461be4289891d10d20edc1358a0906f202b452a80ff081e26c2035c06b14fe05cc1be810f28921e2a035c62506fa0f443c884d5099a12341778a77253a01ac1268add295e187c50a86a914da2a2c091c68709364102035c625145605cc52f801d0046009c4c4812301fa18ac04089e300d636f2177c37d07a20bbc203934514b9101e94e8173144a18ac203437d8f2202b40878b17096e05cc5288a470c4a4be2056c10f162e114405687910f7612dc2c48b6102e61894102ca6702a7124c54840ad815a2a9c58b815311da114455183bd040a2a445518b17091e12348eb891b124e23bc872837d282e272c98f8a4308b22f6c53944598e3604bca298415962e124424682830c2e2e0c144849b141e15042ce94d686fb2dac341869b0d2a283c5c182891221081622c8b1708a2054c0568aa716d618645c188ed15460ef41be8b87082a113434d966f0f66505c3ab859d0b66272c5218a73085a0d9c24d812f0409116658b845102a602b45538b6b0c322e0c55183bd06fa2e1c20a810f141e0c9422d8a090b820aa42fc868308b117e642b892710a623bc30186c30e5d170624684b5096225c41a68fe288b70c941de848d08b60aa425a84b119861ae47f1445b877a214c42b887d124e1cbc248848f0d821bc484790ed148511663378baf0d7d10565b58287050a2e0c29b8a0e86fb2c5c3138b6a82a702b40a98625153d054e0568153153d05ce00e848f004e1db4384934505ee0f2c5574153815a2a443158bf313dd02b658b80ad02a605cc1be89a70bf229fcb3786250daa29dc31589e10fea09bc51483cb02320dfa1bec173015a054c087841506fa116429b8449196e113434d966f282e1ecc36a87570b3a543431581db085a17044ee8a611306296422d8a388b83124c4f18a8b131229b451e845b87720a1c096849b06ce081222cc37d07a71e2c087437d962e124424786290e0e186ca86862516c2298c4f3898b152a32dc87683b90e3e0a1c5378a3f0a0e04b41b38429071e233424d853e82e702b40a98b17021e05cc1e984150f1e0df45b0862508910df608784d5099a32dc5b1941702c21b54a86837d0c361894351437d8f161a5422c8493142a278c545898914da0df451e445994222774530898314b228e41bec3250e3e01ac096837c88932a4c2498a6887a72c5c24685f914fe284c0378a6b0c5629fc4f083b9050a0c9430f862514f229dc3fa849b0eda513c4c388f510ae53720b9c0ad02a605cc53f8a13138618ac4f08325162e29fc2fc8491091e187c53c871f0fea1db4384898721da04ac0358a3b06fb0d9c64f4173815a054c1be862b015a054c20a837d02e6189408783d313c609ac94e8a2a87a7124c1e94415891e)) (q (ReplayFast.packedGroup 6 0x262c8808285050e286434e8a9480bf01bc0358aa1088603fc0568481079e0f145f7898b145e09ac6608a05123a103c43489ad01f205aa02cc06f01fe01ac269848f00461334013848d00b20f341a8870106722be42408441087a273405d818d2b0e52da02cc0d100de03fc0c380590c32052c4f689e502521bcc38d8443091e44d457c812f075e0f3c1e289d112ee274c14483650e5e246c48e805f10d226d40b5911b0b72058407980f913ba084c36a8995037614d20a5c10f003a008c0a583cf02dd052e30c81eb029613540149135025e0f14518826b1842281a0f5c01d0046020426686f3078207ac176828503de44d41e2821522021cbc190891d10d2087404c80db01b2505414a80ba843b256c4ab816b081e03e44a74215878a25f413589790536252a0f7c31f06aa44044a541eb8de607ac18f834112f6285c143910083d70f043799135078a04bc506897b0e5e09ac48e89f310d2103c0b580f9133104be89a839509aa00a4b37869b0eae54cc165829b17fd01660c380d100de03fc0358aa513e21bcc1e08059146a04bc50f8add079e2644397826b123a282c434840f02d603e44d9412f80d6061c06889f100b228d455286f300de03fc087828503d60f3c0978481069609ac505412f87821c6c2478441087a27345a98a45210629d4289812f28a6249a0f5c9f1050a007401189910102440418f832112e6282c06d866f1779016603580d1154a1bcc084806f01fe135426983c507ea1c5456e8759080e287c8d88481050a0eac18f8059220226420c3c10901a201bc07f806b021e061c5528449152627c437981eb15ba287c142826f146a1c5c1be84071322120418f910083d72a4c4f883c504de28d20c3c1eb003a008c03780ff030e0f3c040810f03de026406d96dd177907be0c383c5164d07ae3f1806e830f043c00e802302df123489a835500fe56ea068c06f01fe01ac08783d101a205cc0b78625089244d41aa833682df01bc1e880ff00d6135401487370daa2a842218ad718ee1f320a4c2bb13c6274c13989ce81a301bc1e880ff00d603445508ad702920d3c4b6414980de052403580d1154205bc51781870cf6103c502826b13cd061e068806f00d62a840a4876d0e1205bc247849121da1354014801d004e047420782ca82df123c248870921da135401484090595052606880ff00de0f440358aa115ae1c8c087831f06de2c7c61583d2827f1ebc52e40d180de0f4409f81490c4a0424391806f00d6043c26a84d3089228d438483f501a1052603780ff15ba13540149607226904fe03783d101fe1894035862b027e09bc549913504d60d2c4fe413f93e244d4094c35512a501be056806f144604fc094412b83ca3d72094c0ad0252292c07f85e0825302b45298a4b00de288c1db86ff06ca01ac52b859d0b6616e452489bd025628dc0948981015a294c1b283b7025628dc0a488cd124a33020a4c0ad14a604bc38d8b1716d601ac52b85410936293caa38695082904ae09780ad14a61c6c58b8b6b00d6295c248848f0eae43b498f966f0d061a545078b83086e0a2443a838f11e22334488890d149a1c4c5234129815a01ac52b8a53149616cc52485b9137a04bc2ce806f14460edc0948b35118e291a094c3db083e01be03580ad14ae1c94248848f06da4a745298a4b0256267c0a491b121da1ce451b806f149204a42ce85b9137a07bc1f0812f043a22044c088cb06fa24345234129815a123c248806b14ae05248768a3706ce03fc94e8a530de62c5c525812b0e4a0db48d887390b261c6c5b5810f02de26f45fb844f042a0844341869b0d2a084c4c080a5141e2e0c09483c308620a2443d85df10b624dc2bb831f0ed6195c083416f891e124403580ad14ae052487680ff253a294c525812b133e134c26381d303de08744c0837d0b32177a037c48f092201ac0568a57029243b494e8a53149604ac4cf848d0b6601bc84189bd03de08744c04149815a03fc525812b09a6131c38b96bc825702b40a4812b148d052624781190b1619d2095c0ad00d6295c08784d5092200a42478493149a1c54876823081ff02b407f812b253a288c09fca510c4a2934315826f13b504ae07f84d3098e0f440a48173048e093c2cc813f2bba04aa09fc06b12e504ae2328247004e05cc126824f047a0f443918023196e04fc1d6828302de257494e812a82df135401483f727c24c7a095c027003a047c2698187025626e44be899b144a05bc07d886482570d9c013801d023e131c04e84d3030e08e40b881eb0af6260c4df8a59076a04ac0b58433046d07ae0f5816f12a108e61b389a1132625d44d18433076a04ac3a982378e4242920a4c0ff003a009c53f8149081e102432f840f01fe19ec1fb862508ea01ac26a8029059a0b840878cf7089105260a480fe829f123c38485348293189403584d500520b2c1fa843f141628d41398a9281ff08e40a7823701fe01ac0a48b58846f0d54592414f84722c5c0568b6b029e1acc5fb414f815a03fc52582371302090c03580ad14ae2c5c5b5821b0eae43cc98f8b632cde16742d98695137a283c52484b7170604ac21b8289029d08de07f80ad149601ac52b8239043613540148237048207bc63b931e84732c5c07f821b00d602b411c8b6b14ae292c22d875721e64c7c5b1966f0b3a16cc34a89bd141e) (q (ReplayFast.packedGroup 6 0x1de037810900ee1f441aa805901ee105404c8a33078a44d41278a86813301bc3e88109082a026426a8029021a1d5c091410d86ea01bc04c87d100b228245cf826b13dd03de03b87d100b201bc04c80f714122a445e9806f013213540148a9a81ef01bc03b809909aa00a487182c680ef042403780770f9e02b48718bc3080a105408686f10e22076c19b8b47077a03dc5128a5f142209cc4fc834d0ce21afc341869514c20a24aaa891081ef0ef438886f100de124c21f872f104a24742218869049608f41bc854101e610640a48353290901de25b8109149610cc58b87c508fe046414680f715020ef44d38a2907925abc15e8077123a1cb203bc4d310d2239c1bc87650bee03cc53b871300ed0af6b5783bd02121c94248848f0e721d043778a3b0e2629dc3968ba304e6249c0cf89fb1122117415e842b14250f261de93250a4a247447383c881ef2a0425b8119051a04245258433077a1cb407b8109149610cc58b87250922123c24c871307fe1bba24cc91d149612dc08c828d021210cc4738a77145209cc4fd85f70eca1d042018a3a87931d9c3b4873d01fb4cc486b951e81ef04fc23f8a4b096e04641e4810908662c5c03780f7126621ac48f80fd273e4c944c6823f0d6e0c7c037862713da0c9c24c8a0681fb28c41de873081ef04245258433096e046423f83c901fa124c3b4865701ed03f628f8a81174628a207bc619051a189c51484c709a62c5c3e2859107622a040c7831f00de120c3988ba3123603f428f80f711de54443b387690d8e1cf439f82d32a3e24ac47c88fd2132207c913853513fe273c4a18287242e21dc25086048a6b025c57281ad1c910f26146810908662c5c3e2831f0e4a01bc00e802314ca0ef4396891d11ce0f2435b862713ba0c9c4fc809715ca593411f808087ff1adcb4c43c9851a1244247871914be1bbc2fb87390ec9046625b8109149610cc29a83c9023214f453283bd0de60ffa29ec6990dee0ef41ffc72d123621f419083ff085328e42498a3c8233123c38b811887932a0426984c70212292c2198b170f8a165c29a84b70e4a0ef4379872d123a249c4738891079210a438b853d0a8110a6248848f21da10a229ec01d004e047cb578f51130e03ec52e43c98de60ef426984c70b2e01bc248848f079214f42a0888f03b65abc09982330ece1ce432181648a83268424989a88a7b045c34b44299476261c4d38429111514d652584b715021c941a587390e2a04242198491077a1bcc396891d11ce0a143b24513810256ea25bc109149610cc58b87c5150d126604b8ae488ff11fc5254119823214ca23fc10908662c5c24686bd1fca12bc7f6445b80de007401186bd0d6e189c08380d9042e11660998080886723b45e184050e1a04fa20ac70d1785101e1b7831f09010f4e03784c7003a0d5412780db08260f4620880a285f7123c389847e85271c341e9406f886625b414982fb00dd0cde34c8a6480df0a4c219806f021d0a4e2038b5880df0cdc1e88433162e0a4c4b6806f0e1a1052221c493131110fe3868711145510de3828bc3072252b2219c06f16b21f6c4b644318f0a2c5a1e9c49107a50f461e8895e882b16344b9440780de0f8e24783e287c3044438783e0880b1c3c5e143f58962381a1f0c48f0b1e14d21e9c66d0bfd0bee17d810e87a3275403743af888204ccb5b43a99fb217dc7fc406f80de0074011807f05750e5e02c87b709aa131c24786570cee17f422c8768871f135426984c70922123c2668027031646ec1fb83410ddd0d462488cb886971244247836d2c7d0d0639187250fd10cf6248848d169501be037896c86732704555898485df134c24784cd091a152c2a7813d0b990a6e2cb852c851b1bfc3798a30816f240c05b41b58d0e4eb20d2c28d2a6501be0d2806f0fca2d620d2c2ef098e007405686b70d62069404f895709aa00a4436810725a1069605686b70f6e18ac01184cd12be06d405b82bd12e20a6c0d243218e82423a0d2c96f12ba0ef43968429034906d64af80ad0d621adc3db86270c5618841778029003a008c013897112ce25bc4b2829b077a1cb448d88ef10fa06d44ac8b7112e61f3c4b141b5851a06d418e844512e616dc4ae430f851a598a056c0ad00b22952035c05900d62a9a177c97100b21af44b642bb891a09369fb824c8537124437886fb0de617fc547429582662cfa142c6570bfd0936add8dea848f135c8a3416b873e05aa121c64b137509060e38c62847b1c0c5d84239876a446a11bc30f269908c63f282ee843b1374a46421587a22b5a0f7c50f0b7907ae27c861480b31d6c02c41b5867a12620c3c7ef1bfd03861b580e082df00d4ac9416b872e56b20b0c4cb0e99052eaed91fc825f136c8ba41298ba6448a017c02f2a3903fe10d81b481f313c42ad40d1890e559a037c97100b303e458b80d100b229fc588806f01fe1354014812907524c7c165412980b22d6207cc06f162e034402c8b1114fe03fc26984c7003a009c1a5840f0536102489a89a70b2e2cc41e783f7023a062c415405f820e036202cc0d100b22a74037806b01a201645508491091a1bcc02f80f913ce0f04397891b10fa04a450c869d0c6504a64b68349140a09ac8748a2f07ea28fa07cc06f01fe01ac55080ad0de6017c18f80f909aa00a419c960681f3124424683cf17de) (ReplayFast.packedGroup 6 0x56ec0838149010252bc12487eb0506092c04b828102660a542e98189024a05941ca8393063a0c8424682bd1fda413428f81a4864312343a195c2857b57447a2429581ee054c04c84d3004e116c98d8210850301bc04b84d3098e124426685d10bba496c2cc4249a95e01bc26984cd091a1f941248294847b03dc35e815283db03dc0a9809900ee01bc26984c7003a008c266848d03da1facadd86270d6e02046bb8283295e092ca0a80a30bba07245dd85d083db03dc0a987e508f2119c03b84d3099a0bbc2e380f702a6026424695c108b60aa20d2c9dd148e0c9450840f782a6026403b84d509a603dc3f487e7050206941fb81230eb2103c00e87b700de093c204823d07ee009c269818b08e6123c88b83ab181e04749c981ec847b0fdc01384d3081e062c24883210bfd07b611e82bc834b1fa423b84d5098e133433e861d0d3e30040d28d7703d90a06aed8123050108f611e86f30dee299a140c15300ee03dc3f487e700de093c3db809909aa134c248848f004e0a04207840907ee062c3ac86ef06431bc4389823d057b0074013812509a6131c2cc89af164620aa11ec3f7081e08f45128a331442266c584857b28f908f6207801d004e049426984c70b320fdc0c5806f17464c941db891b123a21f443488e7057a08f40b888791472299c1d78acd08010af64ce89a11362147ca74428182a601dc07b87e90fce01bc127809909aa134c2638491003a123c013828106a22dbc3898acb07f2166409280a3093e20ac4d640f782a60264248870d01ed054e04c807700de124458b806b0e1a0af45c08a7f049e0bec195834f079a054c1d28320865701dc58b82bd170229fc037824f05f6026403595db0e1a1244190cb9d0bfd0bee1c8839b080d0af604c8077052601aa141c06f003a008c5728c392c9908e617881b580724afa04cc48d2b7606d404c870f00ee01bc24782390e4e18c403c828307c60cac21883468473048c0da80990e1e01dc248848f0dde08e415e832b162e1dc41a342bd847202640da870f0922123c09186ef0ea201dc03784d3098e00742668027091a0af436583e100f209241e785c7031618d432687dd06aa2b741e887e0857b06d404c870f091e0a0e2998099003a10340138413023908e60da83e3013301dc03581b500de134c266848d01321f9c3f583550d6e041c14182390d960a562e38295055f5704154ca891386168c535428f952629b42d189c4847301dc03580990fd608e4141c47900d508e603b806b01321fac03787e706aa1adc0da84d3098e00740138ae50472165c0518409023a14ba11cc1cf04630724297409980ee01ac0da806f09aa131c014801d046202643f2828f0cee2b9416f8baa813306d403b806b046201bc248848d0fd21adc35886bd020e02641be8239029218c430b83a7072a059407982830bee2a3a141c06b0f6e2e8c2fb8a2a813301dc0da806b0fd21adc35e8231050601a4118806f15ca1edc00e848f004e052404c85d30a5e14b40e492b8813317742c585f701310a3e03b806b0fca01bc1a78634850701bc06d80d90d6e4202118c06f091a09142ec852f160656ea0dac07700de123419b878b046201ac10287b7036a086c09f87e504962d1c9fb8285077a0e320dac07708921e2c118806b0d7a1edc102833700de06d435b810715ca0a0c5a387e5027d0a0e24986f30e7601bc2698027077a10bc396891b123a249c89788e71122353496e859d13f2025c2a0888f08ba076c1118211050a2b1c0c541b5846201dc035878b0d6e0cdc03b84490f160af4118806b0d7a0814379873b0f6e01bc08380d90e56246c43e912f036a18c429b828f275a01dc118806b0f6e0cdc10286f30f16112415e86bd0e56041c03780d9123621f489781b5050605220dac73b0c420abc54581b5051e0c74a998445168e0c84214428380ee08c403587b7066e0814379872b1246215448d912f00d2251c224873b057a1e2c248801d091e008c24689e30c6202041e085370c2e050414783a705060e8421c868905521e6c99a859d0b42167c2a9833884631e2c1188b170fb604fa118c2bd0f16042403b8449066e01bc248848d0f6e1ef45a3813f06aa08c41e986bf0c2e18c415b8b9d074a054a15ec78b00ee0af4358806a857b1e2c03b8449066e135401482bd126a2d1a15ec7bd0d622c5a146c635067a18b2142c443130508e6125807901b1052e62c95c8821b1a7464a409995222934547898913520ef4111838c80ef01dc04c810d09aa131c33b954d029312348fd410d813201dc0868123891a4fca086c4050f15026604c84150e1a12441428cd081ef1e0c2ff409980ee1244247809906ea048c0a480f7021a299438990ed05f6107a086c0f700ee0264091814916d6123c5d1810d01e632bc533410d80ee0264091814916d603dc5288491264a2e8c48e80f311ce04342ff871314c50436248848f0cae17f41cb810d21da1d0451c40f780ee048c0a48a5100ee02640918149153e1c0c5b5806f07622a74992891d10d2239c1bc8239047a03cc28f898b135a53a43b4824b147e100c502826b05a6279c07b814b290909ce03c94888313123cab6414b867628620a4c7d300b22a7a091c07714fd04661ca83c70295026603b8a2f0e4a0d2c3ab8098821b1bcc1de93190e5903de37983bd03121cb204ccb6506a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21240a8822481eb123402c900700a601bc1258fad0282134c263901d0bba43243cc40f3805229fc0138059021e1edc0378a63153a29bc4c586f71612141c1e1812d123a231c461859d0a46149c2bb80fb01ee26b2014c48d00b2401c53f810f09aa00a400e848f0046152ca0f93010bae0aec8098fad0102138c14f82b51fb2271c28288bd10c6262c110833322ae0cc2056c0592041025e6648a6e804f01640918d2f01ea123c04b853301e60aec013857700b2043c3db801d004646c439c8771021a2a7c53780ad0102279c4898a2f0dfe0442056ca9f00d2016408787b700de18a403c8a9d015a262a088c3b30ece5014a6d40f5804e025c02c8d2b1a5e46c408682bb021e1dc4246900709aa4a1c0a485e50046123c07a801d14de126c54a86230102244c13a410d80b2043c24784cd091a152c2a7813d0f3e465207ac059021e1354269828d0f3a1d641fb87e8812f0aec013857700b2043c3db806f09aa120c247848d0de21c3c38987170e1214ac943828d0c6a04a403c854b0292262c79b9013203a34a48038d2d09ca00ec4a48a9f151a29bc51786590be614ec24e80f504d253e43fb873f1155009e02c84d5098e123c1a381890a5a14bc33b8709012e407c31a85e500de0d1426a8059021e1244014801d004e12343168291057209cc1e692b9021a1fa204bc48f0a5a1c240c48635091e14b438484c709aa0d1c0c486770a5e0164087806f003a009c03c92b9012e1fc420785e5203d025e0c4852f091e14b4384801d004e01bc03c92b9048a1774316806f0a5e123c296801d004e01e495c818f0e12131c26a8347031219dc28a8059021e134c19e82b50f461fa420783f9012e58942f28f79073239eca08902681ef09142ee40ad8de62bf204bc01d282a08c203bc79f222d01aeb008f5280b3016404b848d2b7601dc00e802300d602041ea87050e4602b48d887730e6d01ae035807700de134c24784cd091a546c119815701ed02b6035807700de134c24784cd091a0e7c1b7814b018602b4a8d823301ef17342a782ae815b0c7c084839d0736135400e8023099a0204311869f19e5025e03b843700b301ac03b806f003a123c0118059015a1edc17c8069012e08fc11780810e6618a429881db168e209c1424097812e016405682f900d601dc26984c70dfa0904581409780d601bc02c80ad00ee134c248848f099a123404b8233049652bc39985c92b820aa4876841e812f007401182f9010201dc013811d0c0e053c24686290a8205c415e405980d611e4035806f049e0164543406b81ee01dc04b806b003a008c088862b01020be2088c0770f160bdc53f40f7812e01dc00e8023091a18a42894097812e016403b83d70eda1cdc03b87050e0e081204cc099095e12d46fd409987ea40ca04bc0770e46124424782350e66025c474877f00ee1234add801d004608d404b848f0e46131cb4e814901320204a5784910e661bbc03584d509a61d6407b87df1856179207bc4d3099a12342e380f72b8205fc1544099891e01dc39184910c5218ac3bf85e4812f01dc391848d046a124424787330dde56ec035806f003a008c04b8099022202045aa82b517ea041a088c11700ee123439182350922123c39986ef00de01ac04b809909aa134c20187590f3e57043d087c90e6a008c26680270222063405d81152b3e3e0c0f289c6822332b4099811116ae084a08bc06f00d6025c19a82e115c904562578b2f1f0224c47dc409980de1354014877b0ea22b9419a82cc80d701dc39184d30922123c013806b0e0a02643e187d7046a1bbc3bd8751031603de26984cd091a56ec1778d77022d026658b809902120dbc17d8ced08ae294204cc0f700ee01ac38280990e4601bc248801d091e008c3778751185604540b2841b0c560d3402f80810eda546c09f416580ee29fc0b9878a822b1f6403b40f796be01dc0358723173901ae03b872300de03dc08a806b015a085417d8355163d045607b84d509a6131c24686b70cfa19dc16785f1022a166428a82ab02ca2cbc7444165898e135407b86b721650456246807709aa03dc26386b70cee186c2f8867d059e56ec00e802317ea0204a5787330e6a02643918491091e009c296812502ca0e7c37782e3091a04544d58e832076447c7a0411589aa131c26691bb105503de03784c7003a03dc08a8ae4822f171cae08211055103de03b809901ee123403795bb1aee052439987230922123c266831f01961af415a847706de2d54212841f0dde52bc19a838f21da0fa44908c2b0c5e185c1d3820f16a657042fb828e81ef01dc0378491091e016403580ad042a0d246158423040a1c248764099891a56ec04c806f01ee2b946bb80770e160f2c24787370d7a2d54489807718561e2a07bc0f700ee1c8c1b684d5098e2e7433f86250cf903de04c80770e460db4248848f0e161bbc26a84d3098e007401184cd173a46ec20483fd015a1d643e587c90b2e19dc31480811226269c54396af297a3a5204cc4c7003a028c175801d098e028c03b86fd0e460db4248848f0e161bbc26a84d3004e026408f841708120ff405687590f960a6a04cc35100ee1bf438583cb022e1cdc3c587df027d01de07b8099052601da0a9c1b7259101de07b80990c4e026411e81ed01ee19bc1a882cf02a617c403b806f003a008c013848d0d62) (ReplayFast.packedGroup 6 0x15a4068409d895e027473a42978c960b84af440d18376090a04ec09d031603442578267052e014cb45901c852f12bc14b433189ba0d2a164c56904910a5e26e8ed709660d2c6f5427189fa158c8bc84dd047a193c0e5852926dd099e26e817f8ca208f2068c09d03160b24257826702fe12cc2bb80d109ba37ac9858fd882ff12bc133818b096618e4271848704e237ac76b8f372cb63dcc8d4817f203909c619891cf1dad099e259820f1c25034631c80530112121c16982f122860a5c89d94731026206413885f30bea099c38e913901a2218c00a955b0e8a54d41b5850a8593027416484b3041e3842164c09d095e12cc6f580b78082586204ec18b066a027416480b7095e014cb2c8e4709c20914b458e78816f0b240c580b700a659640448335013a0d2474d944d116e22d406888110aaa4cbc84f81d305da0cdc72343499d365954734433785b20faca34418da65e427c0e982ed0ffa0632164c335013a0b242578e2285930cd404e82c91aee39d2164c335013a0cda05bc3351d3202761a7834905922d040c5809d0316014cb2c87a8813b02745a080b6846f032c1a840b7895e02dc25784e3090e3b1475a80cb056a548c1ad8ede816f138c24380bd018a01547b0952322be3f8204ecb4100e612bc04e83531d6a333405b409d895e0b4c2718505117e212445e8863116e20c48d18487013a067c11b855924d60a6c4288c332a52160431d863d0a32148423088811a5a222211bcf771d6a13fc1aa409d895e0b4c2718505117e212445e8863116e20c48d188b5090e01cc11b81952aa2156414d93230c6e027426283551dbe3aac77081c905be1ac45a14355808202f402a91d323220bb40e9832d1632089204ec04106da02f41aa809d03923cea1b6d55f1d550d5605e805509fe517411881d30b6216fc8c3923c846f01047bb8eb5199a3c2c05e932b267208dc8db8d4686a7121c2718505116e155c45f8849116a22c441881952aa20764681952b2a010d4617281b729a10d3e257901e86970b7cb5542f78ca213f411a82f6869312bc80d40b785be015405e80412d56131405b42c9895e0b24259818b00a6596415d42c9869212bc25982c906950d365a08dca8593138c2438da7059237c4a9182ba8593062c271834d1b6e141445b88310ca20c5c5a082df1b8a5754164434d89c650a41a691711bbd0d368d182d303922d0416f8dc5032a15649918b430d6237ca1a5c4b31c210d262598e0c866b0cd419e84af06890d1e00c9346868b4c5c73a433d895e0cc219dc5f106550cd625783351cea062c19880411fb21aac26f95cf05d64b242f1902318a2104c19cc457180d0cd625783351ce90cde2598d98866b0cc47ec90212caa24e476b4331896637aa195c4df0c9642f2190c8112bc50bee0e98ae085f30c5c16342f789fa4ffc85c823085df4bbc87342bd96823dea15dcb411b890ae63c186b70cf90abe1708bc08553036494941738c6e05ca14dc08b26ad0a6627e8234852b155c1c042938f3a1fb2148c3ed05950a3e39387230c610a360e982ed2485007600e8afe850b007460c4283803a49a2140c01d159d09de00e90be84eb00748584273803a58c2134c01d25f9092600e919a848b0074969423f803a45a211ec01d270508d600e9312846700748604231803a1362015c01d005508be45a945684430f9418982c8829f241c6fa40f1803a1aac32284db217e053c5d686d70c1203c42f74215803a41f2073c02501ce5562109c6b52aed083e020949e8317062c7dc42058a3e12148d188971152160c8908637267907b60c788d483b7147c2bf41a984b209da0d2c56b222d062e2578fac8313499491e4181803a4a4426f90bf0302481a0bfc01d09ba5aac27f856323ea474a0b9c75b2da905c639395a880bb53dc00b850101821acc02e809f09964ffa090d2f3024105962b1936c82a31d848c58504829f0074322850109b631cc8fc414b8ede4a220a4c1a929d902ce06180b2827f37ac0628ed6827b0794279819b25ad04d6168810a82672e2c5bb832516fd04b65828221043e2bea094c71323c9048e2ac892e823b177456f4117a8b612ec9f241159f063d14777904f25563a22088d3ef1009043e9af96a8821b4d6ca2640fb803a4c7c83e90f281ef466406b40f5803a47dcb4187b081e70eec2ca890e815b01849d084fb05da198c2564097900a4e02037c3eb035a312c1664059859a0ff4163402988f21fc2013c2df0595007615d8059003a043c35886bd015a0164037848d200e404c7ec84ed0a0a595445b85af100e02f4a4d8e74804706845ae401d804e01640798029091a401c00e8023057602043118096804f01640878a7f01e61f5c3e58029091a401c6958d2f004e01bc26a84d3099a0f5c15d807901ee39d406591cd20263f642d7873301ea46c42e881350eb2111cb2a83ad053202b207bc05900de092c7d68141021e1f5c3e584d3098e133407b8f372bc204d480e85dd2a2e3dcc0ec90fe81ef0164037824b1f5a050408787d70f9634ac69784d509a6133407b901b034217742e881d30e6608948d888450eb20fbc41883db247a3dca07bc4d3098e58e2079c0592026016453f806f01e6092c7d68141005212348038027021e1edc2718a63153a29bc37b8b090a0e246c48e90e51186148c29385770a0a067c2ee88bf0b3a)) (q (ReplayFast.packedGroup 6 0x9d421f809d1dde014c222926d25b509d60c0833d00ad08fe0c0821500ad060604e961e80af02747f68181003a010c22d86ab0c8a00dc168949b100a204420d909f265e0bb469c81d300ae05649b582750a8e08fc0108be084eb106c029809d089108fe408932f03a6427c176805309de227c355864509fa1a8c9a186010c1e1eac25189190a72102202bc81108364cbc0e9909f05da014c277889f011a0074355864501ae231413a9581248608fc3d58057236e4b9213ac053013a09d47dd92af209d09d67d592db202d08fe408932f03a6427c176805309de227c02184fd24861a8c3d5860f00fa246496f4181803a010c02a823f0d56191428093ff0632116ca4d8805101622c44238055013a3eec47b95410342074ca9590550f460604827401d813a413404e8fed04ea007414a8439277a2014408909f05da00d402980870c8a0274243827705a20ef47b84295813a09d400e8439277a2014404881f00a6068c962851f010e121c13b91a501be3e0a13bc275003a10e49de88051022427c1768645080109d613a809d202509d69d7801d08724ef44029099013a09d476a827720f63dc213bc09d00aa4ef440288b10d5659ec0c0901684eb007421c8275013a4ef440590c32b123e0a13ac51f277a202c861809d092e09d41ff959e84eb09d4b3d959e84eb57046ba8fba830313ac14a401d88b6007413b841708ce060404e8b4104ea405c9318f7084eb137c3558645013a13f414c93ff046215ac23f418189be1aac04e8275096237242ac8199030109d626f864504ea0de40d5845d1026427c17689d700364b2222ec4df112e59e489043798a3e014c04e84b11c0e23746e94277803a105c020843906f2027402083cd2d36014c27782771ee254147d54277813a137c13b8d09030109de26f864509fa08c42aa818185c6147c355938924ea1d6c2f88836809b06b4121401d813a00747458ef1202a24e401dc4b11c09007604e818108ba105c233801d1dde0274243803b1bd23dc47eb804d0116037c1528277100201b40a188fb1f5509de01d8645002a096417182f8803b119c04e801d096236aa00ec8fb013a12c435586450a024ffc26f82770a3e31746e48dd301be48a4703801d08c1119e04e8dbb09623cd222ec181013a117420b846727623b52233c04106f2147c26f86ab0c8a24e46518ca51d7e3ae406f92291de613f414c823108c315ac233445d9d5a4ec471a41818302117404e8eef09be1aac322809d0a0209dc9ff85710ae6118423fcd2308cf445c195446189be02742588c5d222e42f222ec09d1b2e12c47394181813a117423081811c4e0f36020815283031aac04e8055030239cc72b967b1d1a13ac2ab9271079a2342230c3ff2596389a22ecead1c6a060605e818088b702748264449a09e04f47c14447811e4d9c7ae4445813a413a221c053013a4b6c2a88f86831307540c4443f813a3fb221cc09d1e890aa61c782a8886f413c96d92971f7649247c1443383363c3a218cdc9277637a2217c1a1294620344058863108e10ae22b91c2885303a4015441b813a3bba20cc4eb2c51105e04e8e88882b176c129416582b20592206c4db2a611026a4e83ac869f19241a74407862e0f02202c1b318d1100e325840081eb443c07a869e88030b8499b42c3ac4e0b0c67a43ff83e64f4a1fece1307eb031478043e38bb24a121f0c6ad28650ebe7ef80d11ec10d7664e8ed9011e4ef475a8ce91d550276257809c82270b74089413f86064a3a04ec3af095e0272070c61d0cf1027625980e1027e406c01b8693059e0b5c04e936725b22014408909f05da407ca9d8f72813b027424b818b06ba30ec6f5435d827e599c34942b3837e094a156c4ff055a0acc0904113818e0c0423a835c81c3038424b818b006e044c16b83e125b2407c0688f7287c3027408982d707c10cd619a930487c3579c9fa8edc87ab51348104113806e044c04840e1896602740708c3b2c6d038609f809d0966014c2bb8087090e125c80f96371a5234b416b9381019e0ad4ad18085101a2014404966d1e6e05042e78811103e4cbc0e992050f52065c89680df01c2485c81086b3157904fe04e84b3027d05960b28893038203ac0fd854e813b12bc04e43d1a7be4f0a04ec09d1fb103869f792ff2ab61cfc2f985f507a203848d2409d875e0edc04e43d3898a133c12043d18a124baa04ec09d20410f3e3b787e8876f58b4a4d41fd81a2065a059c31303fa02ca04ec09d1fb10e7e0d093a2813b0e7c04e439d900a22c414a409d876e027219ec65719a203c204ec497013a0cf4959839c867b0cf471443cd91620e021e4c01b01010f1e27e80531022227c054932f05da074c351924124150ede1db8fd887870b5cadc43c18ca222921dec5590b0e037c1ed87f2876f0ebc1d9c03707630b44adc428d80a6204444f80a9051a4cba1d7c33d1ce90e7e9ea84e30a090e76259833d1b310e6e900930c867b023424b809d071a0cf21ccc55723ba515a1cbc0bf28350e560e1925c872303348b2438f83864b221c6c0c90082518a1bec04119f90de6064929284e31754138436d8f025b04627436b8356461204dc2db01350d560de925c86a7041c77f431986320adc9e54351820e36b21a7c56d04610d2e27f962281e3140432286ab27fe03c21a4c2151aed0cd609d823281a3) (q (ReplayFast.packedGroup 6 0x63ca2a804b22fe029c17681d306b20a7c13c81410829128680a8e731a4e068c0cd8f3519d23dc224fcd931bda371401b808e893b40ac76f8df115663dea135c26b1771126e17393be893300b401c8de8892349bc25d93a2891f34cc63c945b1975123625d938f281e5a7c9814483957a2b541928ac488ff133cb3b412b832a04aa08cc3cb0231116666e845887e71b941f941298e5204a20b5c4f702d50a462718290830319540c0446f89e22cea233d6c1238d118626d877488bb022461f445b8e42429a22cc1cd13d10fce36e83f2888f139ca91428596be0a12220c3b50dd90dc6044837085070a0c10c443d83163eda21bcfe31d8e10dc7cf442fa906169207bc44101ed109607d95fb1d7d108e2038edb1f6207547bb440781f63af40ec8eb488032e5c5ca87b917250fa63bb83e908390f0661283c1184d0f3e6f792251cf10f265748aed0f722baa1e2cc29184e1eec60343c18f7230a20c6c511239102e60f580b8827f1ca49524127879e4a243f440e1985230943de8c068173324c03191c8803b1914070818d017200740938d4101c2137c818969505d63cfc93a8c51027e17c43ad900510c240ca1a4c2f9072610f4877842485f3108c21083c521dd049e07084df024e02e417595cf05f2357409f40b98c8a02e4070818d8d560632156d1d51edd09d63c486ee8173195c66880b901c20bac09fc4df0c8a13f4118856b0d564ffc13a40b981c20bacb4a84df0172007409f83491bf237ec6dc855724ea31446f385f10eb620fa09fc01d069204fc1a480e105d65a5426f801d18a21d6c15684b51e660e640cc839d96823dba1a4c0e12b9e137c09382f989f21914355860d2ced0ab625a900a813f011426f9159278e027a0d8c04503624562070c0e1003a40bc0708e8927ae038405c90c701aa0ab41688fec855b1aac1708ac2844b066c9d140e181c20ab411280b905f236b41d98de281c30ab417c822501c2487c17684b51dae45fc409880729363f6217cd0c701c10ab69eb80e0853314e42d24225a3c602e46cc421587663b9209fc4b52011038605c95bb003a401a011c04b004502e69d582ad027e24e49d5813f003a02e4070834920760a6400e813f088e038407882d103160154280842f080e410a078c0c51fc9038609f844703160a6432b8cd1003a085407080f120750386a4d880b108e015432281a10d5655040e982250282038417083c905f1085609f8447031602e432b8cd101e20e7205cc13f088e0074200821520760074062818b1ce23f54a4d880b108e068418b801d01720f040e9952b2021100600e813f080239c432b8cd108b2526c40288b12a82074c35580f111ee3dbc80590090f22156427285a888b303147ea4447a56604fa200c13f0c8a0c5c200439d803a031402a8fe71fd2552422386ab0739111e7f393db1cc911168278eef2d223e0a221c5c30d5110a64228843106220449f343e1996a3dca1a3c4e903be169a188d42d27710c0e00692d685ef010c21442c1a6ce4ca44024171a92e18a43f4413fa7560ab400e8ee5027e05c426f865719a21aac171832b18a217f42fd82f700824b240c59317003a3f94803949f2b9e0f3420985dd207a08440ef8b8908ae45720b8c13f003a195c66886ab0c8a0a640b880d705c21b347f282d11582178c46285dd05821e8c1f08783062213f42648c990c3a186c3f493ff0b76020a0b8c65719a21aac322830305ba5a9415a817125360d64010801b04be10f488e893f07da0fec23788c50cf251ac1c383ad222e0d1c2a284590b9110fe62a850488730754aca443789d23f9c6588f628243147c09092c4883700dcb05827f0a2a47aa09fd295027d106689088d703b5105e17692ba827f4eac09f4409833650b49dd43ff83363d9a1f8c2ed03a6502a1bcc86324fd0d1e35782dd2d4a43cc8d0433d807256e2186c4e9225a4a2a09fc13f05590abe2f882ae827f007409f830d1d050c6608f91af053e0d1a186c01d1dca0ecc7f2413f819e04fa156c01d205d0a6600e8e82852b196c7bf429189ca13a47744277a1b63ae20c0c2e1052100ee2b995ec803b00ec00e93170301062606f8ab8824332442c2403b882e0074a96801d0c8a1abc88e82e7063e199404e84970532062402b830d0a0254fc06281712686183c090801d0c8a1abc88e809d00760a548094189803a0c7c33286af0c8a13bc0298189006e111c4028811113e4cbc84f827703a60bb427e8547118a1a8c30084a30a721724264856b04e90a6600e809d1876587a090c7ab055a50d409042958f22027401c8447100a22c42588d091b92374c20c8e0684ef4cbc07d809d08863efa0c4c09d1f7a26dc7c2403b813a00ec80a412b89de014c0c44085a136021202bd59f1da90076095801d2d2a015c20b40e18a02191418b88f705c21a8c8488b5101c109d614c911724e908fe3ad96892bc904ae02b84170d5604aa0c6c2eb0d9904ae171949081f7077c09540578302015c13b8275047e0274809809d1dde027401c86450d560c6495f8d3905da042c4029099011a0a5407d833d022903ee14a8811265e074c35581af28ca063490292b101f60fc435087270c1e46dc84d8346852b1aac267940105290cf6085880510224cbc0e98053013a10da18cc2cf0d990a5635584db0c8a0924351813b260d09de04e8fbb047e) (ReplayFast.packedGroup 6 0x1eb488694d707460e84213844f17fa1b943718c2717c62e441b3821f22c6062c2a9861708aa07740ec8c1b1846536439082892a41087e3c98c29089e2e44392808d00e60b04193840701f600e425a837f043e04321bfc3e71b490c9e37186d5072630dc07482e706fe0fa203ac075003a40847fd80c506470074adf4173896a377203ac0510f6e177c046801d00ea05cc160c0d715bd05ce01c84e5003a0b9c25782c1274606840b99046858305cc0c5407589ca3ed476f902928ae077c0d0807482e712d401c906b07fa3f2c053c1a10b960b043ad838680a330c40288a8302e60144053901720ae3e1c684905705c223ec746819b02263fc41688b4327c606fc7a440a782e6014447d8e9700a223ec0b9801d014e0c8c1db87b7003a41e47cd855903365a7c7ac81bf0bb62da2191d455205640947bb944d28b6066c45b8f3b100e06fc1e780c31569029e0288173014e139c0898fff1fba3dac01c822482e730c40b9429989f601842788793117a22d4a2c88e11162180485684ad09820a620b9c7b7003a127c2518172848714bc608417b82d230a4228910d0d02300a0b9c335014e014400e88fb09ca310474d40a780a200740898ffa80a301440b9801d20be029c7f88ef3202e05ec74691652d2a30c40648f4920ae381c9258813112e123a0bdc05102e61edc6b4801d20be029c7f88ef305e2359c80b8d6b1ada0b44a87810b054620344028c3109660b8443188112132415c7c38bc5065e42d4684819b29ae114c00694c117b205ec44085b682e7029c0b9832704861e4c3db801d0645090e193817300a2029c7649165019237841219570864f05cc028801d203230c400e969516820eea0b9c173064e1e4c02887b7003a102471382d105c22f6424fc7b329ae4242204c409064e05cc02884311902127c63f84b31c89127e0f293d911c6206c993443185e213c43c9836905a2526ca8781b5101a201415182a110c62384408832f13b21a3c99384530e3e179c30281e7250110260b9832700a239cc76a82f12936349c32b8cd1100a204495d84b31ee10c9e61880a700a2399c7648fef1a023f5c33284b308123d920b9c051014e00747f98ef71d2230c400e949b100a35c46b7905b096657f47c44051986205cc77e8327003a01440b990710862139c175969528c2127c28244a1896a385a24fc8b7116a225c408924b1c2e3704247c33b224110c62738505116a204492592951bdd0c9e0538ff702e730c40b9432389be459417583270dd230a45ec824f06463032193c4df22ca0bacb4a81c30dd230a45ec8be5049e21bc60695eb064e2efa0b9c05102e61e4c26f87b7003a0bac374849e82e701440b9801d241256fc810417380a200740b98415803a3c020b9c41509ca141445b88972346121404491652d2a032425a8dc31c3647a489083d12b4e17c40b94415a8ae22d4408916501922d0424e4051986201420b4cc292aca301a028c0a7003a05a4028841509ce10c47678c411c5510c62188e97076300fc1d84431807e139c32b8cd11a263ffc73695b9059e4e8c0cd84a11ed510568018ea707663c12028c4e5014e05a40288415188238a220ac03f1c423b3464b84e50cae33449d1819b09663aca028c169007e029c32b8cd1082a1e4c272843105e20ec404e8505116e22f445a91a3112e218c4708811116227648569327216a4aec38f85e7098207a40f380510b4a181447988f5119a123c7248c870965123e04e89170a7e569c24a86cf0eb617c443d8679059e5282218c169007e029c3db84150f26007473484e5274656e40c782cf08611056272801d082a3b446208e2c882b007474d803f07623fea0b4c0a7003a515428288b7100e05a47ee949b1cf105a600e80a70f6e1054a2a879305c205a40df8431a6c6127a0b4c65719a2584424784b302d210c49d1830d1c4512ce17084a0886305a49d18e42882b3f8473e83b31dbd029e1c880a68777416c77b8f892dc63d321aec55711a908ee25a8d98814f007411d80a6858b0b148c04335803a414a125c2dd066908ee3db878d223a071c173847528ee5a8494e8c08814f30ec23a80a7063e199400e82e70476365c7138e911d1a320412184a11c8908ee00e831f0cca029c173823b1c0a381c7048dab18be12842188dc9100a22c49ec423b86ba007405384152b5641343c982e70f6e00742ab969f04963ab40df936316e62bb4614819b047631a475c424b8f260c7c10d87b7003a57bc3d98aed18523034125823b16422e6c1dd81e903ce43c2250c1ad0075090e55994a527b100ee01d8242882b00fc82d8d711dee417c2ab804b2d3e04f4ae28f4c86bb029c80a8e731bd2405c76a85570932012c09e82e70942192c7b893ed26f649ba053c475014e0d742738415096a36346ce8d9b0a0a1e4c2ab88b511624f642d48af11b1d128e3db8793093f176c6144415807e139c25a8505274622dc45a818f100e204445884151b964eec70b93d91b5d1056173831f0cca4fb4634824328da4a7c0e985730ae20bb488b80ab18850d7600e835d096a36821aec01d096a31bc70e8db11c36155cb4f8dc319d210246e740a7803a515428288b51022029c6c98e231cf22acc97d8af11c85029e00e94550a0a22dc40388b5102222e4401803727460d740538ded093e315ca2d8ce91b6d029e3db801d05ce)))) (q (q (ReplayFast.packedGroup 6 0x24043e090b5222a450c99394a10d1a0a1ca28804f08764a020b4c4f9008e0922090c81b06e1038601c82d52a9e511a060cc09049e0f2203ac7b700a201d407080f70182405c7df8ff108ae0c9c7df85df20ae301cb4a82eb1e92067c5b481b70826342433c85f1083103063db805101ee03040c280f701c201d402887b7003a177c5a0816909be0bacb4a8a7b09ce048422b8c070c9619f420983fb27f64b22090c6571ed63f747ff826102423cba0b4c4df205641e417582232d560f347828cb51f3504862ac88d481ef30c403a80f71d1a01447df80e11fe2115c00e905f202e1edc2ef905702d2301c0d093db0f2a2da4405840f0826102c1fc88470242309c5f88bfd098608aa07bcc3100a203843db85df030a007403a81d1044a0b042738289289a2b7c45b80db100e225c14581b301d24cfc8d682991cda0ce42408b4501ed0a669ed810b05a23ffa145c28b05323a7c0cf8e3a85334f6c8a78f568517051c5b48e6d1d3e38ec19c9121081e104cb174225a0563a9c83c803903424e8c5b481b30919074602880e10f6e177c0c2801d00ea0a2c1608a7d09ce01cc14c82251cda3a7c6448e4b067251340ca809d15be2be445b8b691d0a036c14d81d1081e13ec31b8366853339e46208fdc85171edc2ef80732056400c7538d8b20f200e419c84af03420b0456f8af920924e8c27d806101b65b3c24680bb062648fa0d8c4f5261d05ee0ea8c472899051e01c810c81c330c403a80510f6e00742ef80e105d206140a3901720ae0a2c0d8817b1e910a2e98b8e071a123e1c13596951e9109ae0ca81db1042040a0a3c2e9028e06c413582e903624c5c0db8b690516067c250428b896a3702135d0251e7605ee0cf81b716d1051eb4a82e9262e137c0bd822314f612840a38195033e3c520a3c4e7090a051c25a8dcc844712d470e417ba8aa40ac8128f770516022c2ac8a7d028f2cdca6440e180a21edc2ef807502f60614070901720ae3a340d082e7024209ac7a4412183424f6c862812081c3007403a80510f6e177c0bd818520e2139c17381470512088c74f829916d23a7c0cf8e3b0f221edc2ef80e115bd0a661738bd1036638ec25a8d9d056a2ee4136944d227a4482111c07500a21edc2ef817b030a007483884e705120b9c0a387910072043456f819d03423d5c070c0e1067e50da070c7b7180e0f140708223226e2c6a144ce79204a516c0d08f3b04d706cc5b4418580a201d47e3417b803a014403a817b0f6e177c0c2901720ae3a3468481a100720a243db801d2aca0b9c5e88b690826102c33c83c117e218a41354289803a0b9c0a381a1180e1eec9374185a0e206141128e9f1c9632d471580c5096a3672112c039021a06847ca41859cf240947bb81a1196a043476d802d018a37ba0bdce5d1fa63efc7e78fb11eba00e4058c4e7044902860dc856909b62ac4050915b01b243740588280825b4d6487e942480eb30c403a817b00a21edc2ef8289003a0a640968793093e30a2096c01d20b63fcc2ab83231d2206840f6969f27b61d6c7a6880b108e4d64a9595911f12074c0a081b301d2577c096818507ee51aa191c557003a5a547a6819f0676106214cc7b71fae406422b879302d10a2602887b70bbe05ec03a801d05ce051c3c9905b20320a24748931706450a262ab8793007206845b482891dee031470493692d3e49bc4058f4d0f76211c0d9822703b23e22144c5572d225a7c7c481b31e99051e3db81691852114488694d71806051c1ac41ed807250ea0bdc0511f7601d602887b7003a0a240bd80510f6e030403a4173a8be356203ac07502e6115c0bd84df063e01443db801d0bbe29ec53e8c072d2a0bac57c81ed28ae22dc8d18b412d9e2e440ec8f9724e23c620f6c4e520523cf42ab8505033e25020b9c1730f2601440bd87b7003a17840f6421f917a22d447088b108dd07b626f87b7053105ce028817b00ea1edc00e8fb503da030400e85df15be02f40b941ed89ca1edc060801d1d86022418f87b70bbe3f4456f855701b2010426f969505d64b240f68f2682f730c40bd4135a79a04d20bdc075063e139402880730f6e00742ef82c1043e115ca2b817b15be301c45b879301b62be48d1835d18823a8c9388e3d05c229f453d83d10c6e027474384fb191e0d9e110923e86bb310473e421f83160d7410f944c86bb13946208e60864f1edc060c5e101810a263c985e102f71edc0bd4075986201d2060c4db0dbd01d603a80510f6e00742ef828901820d7419383671cdd0d763db832706b903063db80c11cc63f8426f8793053330a417586e881831edc19380c11cf90a263db828905320c9e3c9817a85330a648008e6f1da23ea4b4581df00960c9c6f2429986fe0e8498b82e909ca12d414c43a189ca141445a881114fa29ec7518e2d196a0f440ef940b05ce393c31b952486ff398498b8172851301cc3db82890f2630a439287b325061eb4a6b844f0daa1b8c5c88423186e00941f9436789be0bacb5584b51bc90d7674d80c181822b7a193d695079a3cc4aca8f6c8533368470d8db109be5a540448dc3033e0d72144c4e51dbe39f48148fb51fc2077c98b8df123a2205c42390a12d2a3cf210fc4fb00c21e4c27288b50532516445882ed0c02458c2d584ac80eb30c402887b7003a177c03a8793185205a43d992832aca) (ReplayFast.packedGroup 6 0x419203dc3c9041e01ea0b4c44b090501ee083807b037605a203dc10700f605a674484451f7501ee57281070ad201ec02d816922e6526400c91de82d3010c86c937513d501ee1698ae5020e05a428a8569030a45cc5d98cad0f0a0faca4c95f70faa006400f92c1061e01ea0c2d0d926ea550c10b41698bee4cc415588951cae0c8474040d5a0aa041c777806b01aa07440c284dd0bb2380c02595bb02d256fc31c812105e251cc2aa859f0b424ea45c8943f1835061603580d52c9a176456f40d5a0aa01ac9048e8900720b4ca97406fa4123a22035c06f203e01bca13810700de3bfc03581d101aa01bc1fc810fa7563f2483980c9821e5132035c06f284e061406a806f01920fe402d91ab0a5e01ac56c418580de07441fb80d5a0a201be06a806f203503ce65a839c80df074407980d500de0a240c29457116a096c1c083c503ce40821e2c55707ad0e0604e900684b7096ca2b88b51162204445e88630aae1394207838108110616a2b88b5013a155c0c280a5017a093c4b5896927de0f120c2d457116a155c272825b275610241f482d30309102622e8fb5196a0af2144c1d10aae03cc06a806f28ae22f445a886305121024205840f017e56149d0896b12d20bb4b28916d1be1103e6d382d3054a0cb417692231dbe061616f8184881702747698d81017e56147b7896b2aa2403a204c09d0aae03244b589692ca20ff61e283e9849e4eac76f43c5a01e4ec4769428981e6027406a806f071a0a240e89457116a155c272845d1162204481083818aae139432892210c1a13e4176869f00ce1e44024842e85134fdc6f3406380c612a206ac0f301aa0a2425a8e0c85130354079811d813a40ec9d594e720d5035606a828900be0472144c0f303a201bca2b88b7112e44e416985f7266219a42bd81c305be2d0a06ac0f303a2041c03780d504b64eaca2b88b72272225c16985f72a324cc433491210af60b7c5a08b43042207245bd8f2703be3ac212dc18b013a0b7c5a0821104b63adc16981d916f5096e0ef828883cf194418b922081e7404c82683c907020f140e8806f00be041c279855707fa00cc025812107d233ac6778fc108120b4c2fb82a50ca213e430692210d3e0bb492b8791015214e44098819102a205c425889710c6200c46f827b22420ca413c85ad04b6079c07943e983be2d041f44409896210f21fecdd305a6077c16f8b4104222ada090c4850242492a1e2c3c50793041c77743c5870201bcadd81c305be2d040838b1503a2155c04484f3266a17dc8298d611f06194430684f903ca20bc45681eb221e3d1400b815b058312949fc82c087030e0480943bb902602aa1c0c1d1020e01bc06a82df16820844212828985a62dea06ac38d00df01bc06a81d10512313414ac09d1ce10a2603781d101aa101c1e7406f80de3a22116c121228501be826901301aa0744037902f05aa041c7778053255e3eea037d01303a2155c16a810b1016430c06a8485020e021c402880f045a0ff431b880911320a2414a82d50216041c402881100723bbc0da8053265e0bb40e9806f08910a567718f3f266257f414a4289a0260354add422d8aae53d48ed88b281ab035414483c5045a38fc5da874327563a8a116c3c5045a041c06a828903a213942ab9457116a4eac1e4422d81aa0a240e884e5078a39dc2ab9457116a08b4711845d275639f21aec3eb083d08b673b9457116a22c42ab805b09ca13ec1c08e7d15ee0d748e5418594062804b2840d58512074427080d5020e59342038185096a366a06ac28903a20eec06a896912d60f1473b8e231b260b4c15283d1009608b4a47863705da488473e43c583a2313414443bb89ca313473b8d9305a60a94a2b88bd116a218c458832d05da0f120c2c18528ae22d44588969090a0f4431b84e504360eec56f855709f218348ff869f08fe1e443e987c70f9616a456a8aeb246e2ba2203c4e507f700e4636428987f60744203810727560a247138e8b2cd23a42144c107090a0b4c085880d100a173c2048557051213cc22e90528813546482d44079ce640542ab949b100a101c76a84f308ba4eac80c44079ce6526c402855709f64eac57b91cb06ba40621f3c3e708b90d76300853906b90ff60d192c50a3e49621fdc1d12026041c7448499288e2034402886311c220447018eef067213ccb3f919287f3027481f43f7989a3a621f9c51115ed008e01680228013027481d4003800600241e843e984222aea1f3d1150b424c9a1ebc5dd14f629f49f743cf813a3a0a1e4ce2908ba3a6a1e2d4232b16458a1e0d3eb0eb6119a1ddce951d360e8631c83d086ff4a0c20f40298bb21e14014429388f21dfc14943678aae50c21aec4f11162233c2d38d452ad10cfe4028811101a2384431833882cf17640e384790f0a568412b87f107ae059a19dd56b1c050ce66ad8d5f1dde013c8294289810e3bdc144949a864f3bc4a87905a86473bbca87905285d30bb40e9865100dd0a26278921283a33fdc837904f04460a240e842c18a2224ea14cc7c1053e0bc416a89010be218bc3008561120a242c403881b2291002e45e800b11690a2e73c81071c550a269d5907129ce4072143c2f10ac109865a08f76849f010405e91ee844b2014005c00b10c623843694223ab5640720e8c09d207906162ee82c0809f0b5431c82f109ea)) (q (ReplayFast.packedGroup 6 0x48ec4028811006a021c81b8ef71f12121c02981c083e33d3479f8ead04723cd20e0d371077902d60239295016a39a405a80470382195c66881c7190a313c74e41c1816a39d405a8e97016a011c0e0865719a207c40f98b2e83e300740fc865719a232147148e951d3638dc17894b903e107e632b8cd1041607cc28d80c302b247c415b8055190a07e2105c65719a232147148e9b05e2322c0f8c4b31c8d070674480b5808e02d40e081f10cae33440f980f483f307e449e41f1816a011c0e0809d0cae334462681f083e70154061945f2af507c602a80c31af655ec81e41c1808e195c66881f309b607c47fe85d90f021b141b681c104163f74b388f61224a3ca2105c65719a217641b6818f1fee176426d87810d8a4ee44028ecb225a3d9a0f9c04703e23fdc7ec80390cae33446838ff51d9612cca018f6682333fd401c93a302320ffa0f8c0b503e20ecc77e411b813a40f477e811b20e107c662680b48237543c14f968482330564021929922aa57d40fa81f10dc246dcb42811927e102d67f680b5008e41542ec87812d8235740e38c4e816b413c809811b008e415402a80c3003a4134829855703e63e0c55f8f4505a2155c24289290416074c31b80b5098a095a0f9c1f3253246347a284c509a2095c167822484af147c0d18039012a447c40585f1218649f208dc04720aa3fb408d8eef0bb21e04b608257209e0bc42ec84db0f021b1412d8f8284af176426d87810d8a007482f90191ade3e24627818f0621046e19a8eef209e0bc412b811a84b7526c84e92ba823741347c182d10235095e6b08d5d096508963c1838683a33bdc7c4905b2bfa417a0c2c2d1047104c67eb91431da901ee9a48092808f01ec0238ff880f7011c7ec81d1008e01ec0c28fed04b6041c7fa8ecb044a1214044813127563d9c7fd82418aba5942098c04102620b3c9d58ffb07521d0a0c2c04704820744023825704b615dc2ee8fed1fb23b2c2ab8089096a06147fd93ab1bc5095e02382571fb2378c25a8fec84b703d47f64257871a01ee0238e6903a2592c03d40038342139488493a3073219740014241820e3f62112c4b51bc5086637584a683cf1c9c25540f5813a3f9206bc09d1fca4eaca8a8ffa80f7011c7f6407180e2042a035d3ab2001017e9d58ffa808f017c80f805f00d6074406b81e7008e01ec5a08fad28ae22dc41880f5293e0b7c0228163042e0b4c585421782863cda07acdc52642522c6db404780d6079cac6807b00d6079c26e80d700be02740238df31dc2404416980f4808f17643c284790fda137412081c505be011c94193fc83d32b9c76b40f5854a03d4a47902c83cf017c73a81d1189a01ea0c2ca7d2ca1060e7b79537201d05b643188e11022013a09bd45f1a3d044616a935481df3b5c076c2992041035e03580d70662035c03d805f00d60744272809d01da03bc7d69457116a22c46208e711c864f1429c942281df15a404e84e5276a5264b088c6d1ce213ec1f940ed818625a44b592b32af203b473f8f7d205a526c2ae811081db071c2ec878508f200a487087ed0dfa0dfa06bc18500f6017c035857703a20b4c09b807301ae2b0c0f3816d0ad206ec90d917307d6526456880ef01da085c1d2842708960f7487d8183110e1de4378893729d22baa0f3c21108462aea09bc09d09ca059c09b81e71cfe3df4770902d2936157422e880483cf071c2ec8cf10f0a11e43f69283083e0c6c129844f29ca1ed42b38241098a2bdc803413782ce0b4c2729539026e34f473f8ee1205a526c11293c882cf02749d59006826f15a40e3878508f200a49da8136821f482473980c30bb2071c23c90e104aa3cd40e981f312523dc203dd01300bf017ca13805f06a60744035807b00be059c087807b00be0fe20b3d20900f30ecc74c405f80d601e403d816700be027426e81e703d203d425a94e71c3d03d627c860d0ca203d20f4c4b51c01079e035807909ba1764678847904821df42b2948b0a65069ea8c8f00830b0104a4f806a82cf01ac107807983a201ec03c8407047501e603d810703a201e42038e2880f301ec03c81d101d62cbc9d58e5901923a6a075c2d5067901e603c807b020e03ac099c4b51b5903ae03c807b020e38a416980390122027440685cf1dca546406ad3ab1e0102e614c907680f301ec0e8810700d601e4b2680d50172071c2ec847904aa568412b8219265a5a4c24140d5ac9a331c0b380b9896a385203cc06901aa05a41698cf108f217640e3809d09ca15dc0c284790f0a0d042ec87ed281a00a40e380eb0dfa107caba83e5250601e48a080b91d063e044948f4080f32aec1298079026503ae67880290e1211e43c283410bb21fb4a0681c70086056407582532282113ca72828327e2098c14f86230dde4d44ad8829305e241020c2c21b09ca074c0f481e504a609542828b69180e01e418d8c2f116a069c5dc8bf11836204441c832507720d9439094c10151035603480d502d3027447f8e9d2a2a41da06ac389035e15a4a3290890bb21e1423c80292d82035409bc6fd06b90356021815901d246b48a993f080bf017c10e407ba0a2035403d806b03a2041c02f81370422109455d4137820e017c8b98169026e52620b4c217167e5a4c0b4407b83a2041c03580d500f63be47e18185041e3a4a0c2c5f705a62d3448090392756) (q (ReplayFast.packedGroup 6 0x24c734804f01ae024e049804f1d32407c6bb83b31dfd024e0498e750126013c07681051dae452cb1581f281db0e049d580ec820b0274769914b006e31c48054093809e024c07740eb843e1412049cd77009e00a401c80b518e2024c9d582d5021620342e780eb034d024e04e82d5207640f40e385d5012502e62fb9094816b00e461a405783461d8491d816f10161304ad9404f9fda0e34828804f202635dc777404f9d1200a416a80b50ec2041408a90151a42349479a9355101a201443188e11022013c80c88110ca2015c7b880b92756401202bc1c72372015c2799016822b1d848268071838e0b5408588052132204440685cf014a17dca8f944500e218dc2ea80570229041608290128173204405284ef0171041616a8159037e038608588091132203442780432662145418c40578ad2015c8b940b9a65e0f1ca0340b5a02617dc07040938bee01c202bc1d307d602ac17687d480530e3401480b50126015c74e801d161e452c78184f71ffa16748b7860120ee408c17884e906d23614168949b2a1e203440282a310c62384408832f0d221a3499390b5085a1904335409784de041202bc0970052024c32b8cd1016a015c07a4097816a024c32b8cd1012e015e02d84f7027e175c02b40978052027474180290126027400e83b70261024e0498ff9012600a473480971ff654547ec409781ea1a0c02f4093805202d4049809719a241d41fc85d700b613dc09f90690ac6476457b84a90a92150c0a54097805202d48a58097005202e473a80ef879e4eaca7540b98052027405a8093017203bc803414b8c22182c0b240b985aa452c085880d0b9e02e42b1814b09ee47640b484f700b6175c8a58ca915ee4eac25485491e0218441e041698ac613dc8ec805b027e175c25384a90a92150c9d582990c22182c6c1816588da119c3be948682970b54085880510220274acf8299208213f43d188930ca20fc435240b980124eac77d829920d5024e01480b50126334483a85d708f20fe402d84f7094e052c2544093805202d48a58093012f3a7404e806911fe02e47814093816a175c049802908f2025c1e784f719062bdc8b7814b8a92150c308860b0295025e23c80b50bae00a48a5809702ca03be27b805b0bae11e43f7914b1a5645bc25380ef0c26150c3bf923482cb025c27b82d502162034402886311c2204457b93ab22de15242a186110c16052c1b18c3d1952013c6c1414b8fde0c2204bc09d200e02747a085f72589024e01480b501263ff40ac85d708f206fc129820103f61fbc682809701e902562388465075900160cd92c3000a0c0a049c09320ea00a4049902300d205a2049c029016a0254049814b0bae11e43f78159037e094c0b283ce8297052c2eb84790fde05640df825302cb08042f581fb012d052e04e914b0296567c769414b85aa05642eb81bf08f2094c0e9809d09d24f24470903b02ca1e143f68791222a04c6ae1900e812b02d40148095012705642eb81bf08f2094c10087ef0bd6024c1fc4095816a05642eb81bf08f2094c10081fb0fde17ac0148095079e025e27b923e812b02d40ac85d7037e11e412982010fde17ac04982d50052056405a85d7037e11e412981d3013a436c8a58f8103364b0c002800d1dca13a496b407ba7563aa2014c38d00523fb202bcaf7012e45ba014ce89005202d49c6807b005202d402b905d033607e202bc7830bae11e43f687a7031e117cb6080572372065c04a809389ee056412981fb247d015e8a591b9003a065c04982d100ad02562198f4680af08940cd80572029024e82d819b012901ee01480b5271a415403d80b5005204c4826914b003a175c3c196c108f21fb48dc84f70f3e195c0498f3519a2095c17081d30cf251ac2e48543222d024e3c180932afe2272098c7a52296007401b949b100a2024408889902620abc24a407b816a00a43c185d708f21fb48a58159037e094c0e985c30b8a2bdc8178eef05a201ea04bc5490a86182c308846d0296061a049cf450a3e404a02bd03104723bc2014cfed1d12415482880b522963bbc05a809700ae024c02d84f70416414c3e0829f2372065c0e08f4719e2086401441c180860564b4240959f12436c7a64093a2963bbc105819b23723e2448085f71ee1015e8a580952372015c23c82d50bae452c049818f032e07043c287ed0f2207c40ac94cd03a608b427a911511c24f22116c2d52b1e40620e0d05b045a40c2049c47905aa175c04981c1045a01ec82d81d30ac60f4c67881c7299a1b2c2e4420b85aa452c19f809283832014408880d11c2218c12d4095a296070404a81a3033609dc75641c188f2175c04a819b23723e241168f7e812b175c8a591b905aa024c23c81c1041602540e98159056504c680c81312009096e81b8d3f1a86013a0b2c04302c9025e05a93ab20a2096c04b902e84b7452c77740978f46175c2778651051a025a116c2f10c72014c8a1947310261e4489c8c1f0fd907e68dc8f8a812b08b404a93bd100a20440fc81c1901a23842e78805010e4fac3ad87ed0f2244547718b4f1d71025601a808720c640dc77b8f8905aa025424384ef0ab207046538804845b3c3c7a68f3f1d5a3d2c2ac84870459095e9de8805102242649358f89264e3ae2112cf891efe3ae411c8f70841740dc03d8ef683f33bd48a190348383) (ReplayFast.packedGroup 6 0x62a060c09d026e11ec04e80c72c3502d6916880481670b8432582b881230fac07481b329da46b4101402596be0b84325840307d60b2c012825f04c60c74a9983a50726112c5708c3709921e24aec867e80fb15640ca8418808f1edc358804680e34f44998406f80aa081c16182f6809f13dc1048af6809b13dc11a400980a20442002c04f071a01bc038800501c2002407a804c80e30024734800900de0134002801d00723fec07a84e72746063c03e965f1fea045c796406f809a002473480d71ff1013e0048fd8809b3fb4004c04d000a04240f9806f013a013c02680b3018600240028109052e0b843138b8d0106352c84d406f809e013405980c300120014084829705c2189c5c680831ac2426a027c04d018601548af8005021235dc35f81f3070200249048d7710da452c0879016809b0014004920900e20134037804f01c20014004920900e20134037804f00b6042435f85d9038e0f4c67884790f0a04fc57b916f0a1a187c31086110fd607042998717083e0f94941909b0b86094a027c09d1ce23b4c8078d191a3a347c05a804e80df01340388009000a01bc04880c1241238a435b838b2412199c74d82f11d3a03ac74b40c1801201c4026806f0122482405a809d18f9024690480c080df0024002806f01c201bc026809d00e2002405a83b1194101be02680710012001435f85d900de0f4c67884790f0a45bc28a86010c3e1fac3c882d129360aac40685f711c241cc77f84e705e21a42037c03905a20244404889919e2145499891fa809b01c40049209000a01346908d251ce63b5480c804f01c2349c05a404fa03e0144a4d404d801201bc002800900e2013402780e18f1a071c14b86270bfa18640e095b122de437cb1a404f9dde00140048071009a1adc9c680b51ae235b42188d72809b4824026804e816b4e34281828480e301c40b3901300e34eac038800924122cbc1d8959e80e34eac004801d20a248247449209016a01c4acf40b5a412007402681c702b20382026c2d305a23a3a014c09d201100261c6804d000a04240f9800900520a54014804d0012452c04e8c4d2015025e04e900a80130134002810903e600a4004804d000a04240f98029165e0134002810903e600a404e804d020e00748a588e5157e516c7a0404d809a39d40268ed7076600a2026c04d1d2a013404b8efa809b02d401480ef003a0134002810b0d6e38a43338e371d3a3a6c28282f1116e087c8d18e972b1246e4723410b816a0f3c01440ef816a00a40778e98818353ac74c40b5816a0074014804d018203b628f811681834e3c62040b5805200e404b80b527563bfc78080b989ce31b205ac09702ca00a204bc3b10051025684e9326809b00a404e804d037e001481d807d82b2010c03e404d837e05640218029000a01341e7807d80b60704310916f2b6213dc09c85110d92047a026c029013a001403e801d042a0564021804c80fb06fc0148095000a0564021807d009b0704310916f09ee013203ec07d07f102560028029013a01a49d586b111fe02d41fc407d85a20382026cc4d023500a61c69013000a00a4084804d020e030c02a914b157e025471a8c811d163a342ab80b30c960b845c6909b00fa006c16583db07d6391457a93ce812b0b84061914b0f6e176c1688ac0809b3a2405c801d007200a4026905b1de20c9c076949b08620a7c402880920ae0704408881f113246e43d28f47216a12540cb8096809b0b44777810b1016430c05c80050052042408a80c1038214bc3d282ab0be20a3c08c84f715ee45bc2a4861f0c22025400e82e1009a2f3c5e387bf0b0a52540d18f0e82331edc2ed82e11795030602d810b101a218c402829f0c420cb4ad880c10a8615249a54115803a04c2026cb3d009a100c0fa84cf295245ba060c01d05da0bc420181d081734134168802920a21d8405c40298052404a028c80d02da2012014c0050052014408340299d120b440028029009e014635b9054809f042c4028811101a2384431833920a100a63589054800b0454027802900a213dc134804f252a001473480051fb20014014804f00a203048a58d05003a3fd476584e928b6046479640c19fda001608a804f0052014427b8269009e4a540148005022a013c028801d02d2452c1db8e291cea3a5417884e70cae334402d84f7027e513445b88bd116a468c4708811264e074c57b8b3d05c245bc2a48e470c0218442ac95890d22025471b8791008605640df968504a608fc31180c082d3452c78083b31d35001608a804f0052014427b8269009e4a54014804f00a2452c7778e8902d20bc427a81150052013c00e8051229613dc8b786110c022bdc2a4805b027e1edc0028d65012a0b44a4d82e1179220345e288e129521a441c9844d0f7a2f5c8578bd4800b05a408a804f0052014402d914b00d2404c27a80510a9213dc09f849706d200746ae8d5f0646025416882a305420b842598bc91f06114c25c80052be6228a0b4c335009d045608a80f5022a3fb20b2c09d1dc9052e3bb867c822b013c94a8115013a00a40278051229600740a58e25076e3baa0a5c115013a0ecc7414115809e00a4028801d229604547778131a0a63a24a4d88051022450c8174115a52a013a082c64b05c24b42076d0152062061482d409389d21394715404f871a024c7fc80931fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x38340328117040606dc18f82a900365a5426f84b51682275c17692a728ae22dc8d188970426147c89095a70be21d6c0b842139b46322c6d941b7822e12d403288fb289a22d445888b7112e20c48d1969509ce195c668848502122d042f891211b6a31146e08c491b66214404581952aae340cab1851d0a2e03e41cc863f086a0bba08bc4b51c1a084c0328203063e085406c944b036e12d408b81f8842b195c6688065034b517c26f84f7069e06940844213896a3834032838f04060bac0e1915b2a26005ca1c969509ee0c7c25a801d0a5e36f46e58dad0a3e066417884a9169221bca54402185c60082101c20300ca5a540f882e500c6139c26f84b50bba14bc1118e0d1baa36f435c85570a3e067c52d88d4840713dc03281f1096a195c66886b918ce06e20fdd17103e107e625a8dd480cb019408fc4b5023d07d6a2f81ad89f60a12032c1ad04750086325802100ca0b2c96794f0835b0edc05341718c965912080c4db09ee158c1188647069e07142ea92b1048e45e4080416989f6517c26d864b05c619fc329846082475a547574111803a41aa084c64b05c213eca2f84df050219fc32994230e9e143c13a40c19c6e147c74a40b1803a4102053c06303e2048c01484850cca042400180b10182029c6c690c71b2236740ef821f1b42513445a8811281604361769640818302c406040d385da51ba060d0c7042902c606080d31baa00740fc821308ee06ec05840c1a8be3754a1184db05ce07e4109969d0a1a1032001c12300063662053c0a521a20302001c029024607c40318109014e000c8638110800700a409181f100c60424053810d1c1a042409194270006383a086c087090a375c6ed8dd90aae59448e5860d1bb9029e173810d047600e46ea82231c1a36b435c80a6821b17740fc91cb0d7211dc3c192452bf104260f88123005204241c590c70431042627b806303e2048c0148665021a08eca138c2d1baa383401c81a126ce04244038e15116e0c2ca2695be825f081c865410d803a08ec6ea8e0d03420432031c12300c604c2058c2e702d21e0c35d81712bf1018e0f881230052018c0e1925d168202c2088c485284e56fc1118dad1c1a18e408840b1819a583c9088391090a509cadf8dcb1c1a56646de406383e2048c01486650162018c0fd801d284d018e03182031b31018e03183e3271a07e2031c23b05ce06b423a91b902d20b9c0d6847503f2383463387830d7a57e43f481f528d651dc1c383cb0c364dd403140b183e2048c01480b10476080c0e3938d05ce04bc0fc40b183e2431c0918e13005200fc014823b024638340588dca828b36f47078c6118ca051210fcd8f1b4236746cf808b0481086611d8215a612509a109cd991c1e24c46e5420b81d64a2a104c4852b7e372ca1384471c19043601c810d2b7d07e60fc8e1484070c14a1341fb860a08ea0fcc6b901ed07d6ad593151b7907ce9dc880b21862274648858283e3048c6f141e78f461ac434f41d1818e4e420e5c4db0309070600e8e9a837f3aec8d1855926760a6a0dcc4df069e0cac0d2c1a50501048e25a8028822302241e841018a860582014cfd9005237aa060cd8d02463682014c0c1022204040e081bf00521374328839b047a06e40e2818b013a3ccc156900a837f06fc01441c1a18e04020dfc4dd03960e6a080c11122e204020d3c09d2b69040608880c10202406caf3901e8203406cb468ed724223eb410b803120423cdc080818796823dca080c04b09d2064498780df1026205489c881d10063c1c0804111813a401c86380c10cca04441c090212036061c04e813709f61ae41254187830e407c07f8fac830f48741c041858f021aec24d41118182406c08886b9030a03dc9549022830b02741c5900682233b5c73a8111203d05be35e85d308fa061a0b6c72903cd05a694193630f0610820b3c5992c6a04fc48440c181823f620a8c4e902a1056665a8f6c82a308bc09cc811116202a42d282ed2aa503ae40880ea826302746fb41239b3e03fc6c8411f803a384a08bcdad196a372a075c1df022e03aa08dc557213222c446792730b4a1a441ed85390c020b2c01084aa823307540914117897a502a056d457117a22d447088b1015a14e42729364822b00b4adc4111805a0f0a084c7610921035e00e8efe818337ac06b80c1021245c45a080cd072233f417281c32c1e005c00d9385098a132c80f863909ce0274088810f00960b1c17680671032238434686010952401a088c63909ce253476b804b058e0bb4033881305363dca087ceb503323aaa085d57d09510426060917102123eb2077c6390ab2139ca269651116e22d42458489234648b42c090e70ec603ba084c0c116820f8476b40ef8ebe4bba06bc0c122e2035c6f883951b4e374465a82ba81d7155cb3e40d7a04203041ca902101ae431c0c540d7818245c406b9657013a54b48638f6e81af02748638ed28183030473a40c385ba4ab2060cdeb0182030c06b8ed72c5a572ca2688b5102245fc17684031ee50386176840281af269480f40c3813a401c86390208183030c01680c109ce0e7a061cfad243a4fda060c09d0cca03049b481a1100a4264061801d201e58748df8ce31ef6074c6aa40c3a042407c33280c126d2201c45b809d218e0b5c0a89011042654b480593a51edd03060608fb521a2) (ReplayFast.packedGroup 6 0x141402c8e7c821f48641434109800a3962079c09d01e63b4a077c003000a3e8205cc0030172032c02086e7056a0314077818b0b5e01fc0249659046e1ea2077c00306fa02e206bccb5013a3dba05fc37d000502e673a805d090a000c18f825d1d2a0f3c02d84f7027e4eac74d944d088e22dc7238897009e0304998405d8ac6017427e8145000601749d583ce80bb02b402e405f8006027402f8fea815b083c001405d80ba3a6c73a80a3a9ce39a202ec00318d63a6c00180c500ba01cc1e7805b09ee2bdc09f916f0a86152430086110c161de40b78e75015a073491f84630bee1d0c16780a2815b18e433385f71c52396474e8e370a0a22dc45e87432272238416786610ac21a2c3dd82ed28de391c0c8817a81470f94210405d80ba000c002831f04ba033c001800500b613dc09f85d508ea45dc0e3815704aa080484d82b122a1027e1ab91510109022e65a807996823e02032c0c502c9017604e800324123a0a02cc14f0015005e91f820d0626458a001c003002e37aa014c1950051013645e88b511c220441f3402989ce18e4045952901de075c915401780ba005c001809d00b200a48058ed30522141445a881115660e72014c059002e00a426e806509f2045a014c04d000600a400b805900ca01e427285051172200c45a8811117a218c18f8657008e176c456804905a60a94084833304f25a2c559859b08a205040e98fad1ee606ac12940798006407202cc003013a401c86881a709f6016426e8079017e0e5c8ce93a128460afc0f7823080f3000c00b9455203a3eb4a2b88b5284622c429c93c5030d0166001809d200e000c00b805900f202fc051901a80f3027c5a080788147432c0e98003009a02b480e401780ba028c00b8563034e13dc26e8231009a000c01486511dae2c1c81040a3834e005ca1c804d000600a47d682d318b6073ca4f82df1ee601140b18f37042e064457940178172069c0018029009a035c08782d3054a042402584e910be0bb445690a3002e028a087c1a701ae02e40018029009a0b4c1528109009613a442f8fad05da595c851918907d63dca084c0031dad035e05c80648147070c16f955d014501960018029009a019402c40b9834e13dc03080b90c1a47243288317088647b205cc1a7287201840018029009a016416982a5013e513403c88bd06f20d2a04fc003203501e60018029054a013416984e70c72513445e8863065a0bb48b181d31f5a4bb47b94067a8ae41c202ec0030702000c014804d05a6017473a81151dad017602e800321a24082032c2d303d101760018e75000600a401880b9009b027402e804d1bed01769fb804d809a000c6f5404d8006407c02e8cd100ca000c014831f05c6027c00e802109be192c02681cf0d9a1e3414b82f90c3217f42fd83ed095604a40b3404d800600a418f82e3013e137c325804d168202cc154801b13ae0b2c17683db00ce409476c8f3903123dd2033c00300520074a2a8505116a204424e924b00060074a2a864b1d563b6c033810f1d6a3b8445a80df0f26046a026c00300520c7c171801d0042137c32584f7009a0a0409f856b222e194c13a867e80cb0174668945f09f60a04032813b02d1019602e8cd109f60a040d291cb2846143c27d828109be0b8c3258b41021215d430c814a80bb000c014805d00f239d400e8c152041017602e80031cea000c0148067116e201c032406780060f52032c2d12301017686880d680b34084001c05d013a000c27484b500ca0164033811f1bf6141445a88110ca22d048a684171b8d047e03284f900ce000c02c84dd022f09242b280a78c1a13e492b93f90a99019e001805909ba05fc032405980ba13a42828059022e12d40534003896a000c706405983e2019486395ba8007017402c8003096a375465a834c80b312d4706805900ce017411195bb0aae13e43069257115a194429c804902a1019e00184b5023e38740338b411b9d019ea2b88b5102222dc418805d011212141e886370aae0794645929705da003416f91b502f9016625a80591b7a017427484b50a0a22dc8d195892372372a02cc0652b7622b40248017003e428c306805d022e000c27484b5037a436c6e585590ca2018c70a87610a0a22dc45a91a3102215f4033851505da0164092406389fa079a001c00300ba018c08b84e9096a04c41fd8d9a8263017427484b5047635446ea4003896a000c098406380c6045c02e84e907f608ea053c8b7100e2d6c6cc4065896a047c709405d80ca12d40db811f096a07c4053809d2b7e0b94332813300ba36a2099c1f1023e029cadf94810265029e05395ba82c3007c0c6414589ba092208fc11f29ce045a08fc11f168207e40b081fb023e07c41728203159212d40a28dca83f3018c0fc4161ab76047c25a82030412158c0fd81f105ca505400b8ac9039e137408b866502da13dc6e58dbd094e12a411881d5032217dc2a1860b02c216d45968619165508260318dd483f707ec0994203823e2d0425a868300ca08220fdc1fb023f08ec08f8202812b50940ea80948407027425a8065014e37f4a8a8d94836f0c7c1a8411f89ce00e46368117a842019603284b50261019608f8065022e06dcb0c801b002e1b6c0e7969505d61e3426f801d052e0e2c61889d706920d0c18e8619074e12a425584cf2c9106de0fa8117896a)) (q (ReplayFast.packedGroup 6 0x16c000865719a213dc57b84a90a92150c305847d075a1cd431a8077024d0136026806b00f60ecc7d0407b80d601ec026807f00060ad400086b90316016c0b6865719a20b74045804312325a140aa80972bde0eb204bc25f013d024e23582ff06b1022e7e295611e4614bc5db92c504da2f3203fc06b009a000435c808d0002136c0c5838b030a03dc7e6407b809a3eb2035c06b009a01fc03d8fad1f8e000c02084e900024b240c78505116a44b47ae8adb2ac222ec7e2407b80d6013403d807f1f8e0004001804105c64b24050818f061a3d7203fc04d1cb101ee026800300024c5c72c406b8002195c668800300d6016c27b813f15ee12a42a1860b00f6396426f834f0dde000432b8cd109be0d3c88b878902e101ee27b800300b612a4308813f0002195c6688005019e0ad435c808508d20bfc1af407387160002035c04d031501960e0800080bf0d14000404d8002000c005cc3b000900060018001001635dc77f805f0766013202fc0010006002c6bb8eff00ca13a402f80010006013403580730a0a22d440893ab168241cc0648f99264d01ae001806500b601ec02f800119a213dc09f806b1ea641a40278cb51f2101ee03d8003001635dc0008efe80f7000402f806b00163a64834843916823e42039c05f009a00040018ea5019201ea035c0010006083c74c406580020fe202fc003009a0c7c00280011f9101660ea92d6809b002c0018059009a00e400080690ce613a402f839f20d1017e000800b0006017c7a9809d207e4eac8398cc71f22064c0a3405f8002002c001809d207e4eac839819d028d016600080591ff101760ef88d880b3000400191fb1d32016c15a8041019601fa026c0011f920004026800319a235fc039404d8002000c0028fa68017407c000c0030002002c0268d7700b24eaca8a8f0080b301340018d770016567a026c00307024eac0269020802f152400b404d80020edc00580031dae00a60628fd88017000434982d7000300a402e800300be0004049804d001635dc02c9457116e44e4a8c80d50052017c02e8001012601340058003013a35dc02c9457116e44e4a8c85f705a613947738eeb191a011c77640598052017c001805d0002024c026800b1aee0274a7395fe8017000c0028059013a0ff404e800b28ae22d416984e500060014341863900ca02f412782df168225540c140659db22d0421192ed1d690166001818b049e3b02026c09300020174001805f009a12146bb84af1d9a3b1c9d58ed1088e2d04759404d9d8a000c12780f48017000c76d824f2015000602e805f000601a40058093009a077cb459457013a003c00088b7116a22fc89c884b112e2044458884928160164032800b00be01740148093009a016406481df014a000c00282df168208441698b790bbe011c8148cb51ef501660269457116a5a2c00880a50006022c5a0805927560564035408b8c7203acaab8b411ed101360448003000a062c9d5808b009a3f447da94570bee0b4c45b88b52272225c5a0866926623d742bd912c809b13a4026944c8117000c0028f9d1f523e8c24283a080cb0b4c2fb951f04fe09ec99884c1064a0d1c2208228801700a402e805f0006002c04593ab00ca024c04b9079196a2d047cd4097890a13a404486390a0a594445b9139112e17dc99895190cc215e47ff4093815a017a045c02900be017400584e90006010404e8fe90bee539c1699049008e527c8258c8d2089002e2748003000a34d47ee8fb105a6027480593ab20560bc421f800b0a09019600180051f4a539c7e9405d80be017400180cb00821b9c032405d80be00a400180cb00821b9c15a805d017e062cb45804900fd017602e80030196010437395c080bb017404e80030196010437382b506b6403a02ec003018a032c02086e705221a0c04580bf03165a2c00880530a0a017445a94670305022e00180cb00821b9c04b405f8052000c73a8d7700be02740458e2105163894a2b93ab116e52d4716408b805239d402f80031aee02e404980a30112121431c83d101a6515c0ef80c9116a39ac40895570bee02ac720808b0e85034e001800529ce394a05cc09d000639b474293ab29ce3a9a02fc0031cea35dc02f8e2881170b3c069405f8116017c00180291cea35dc0ef8089012612140518639289a59441e888b50aba3a544088e47021a02aa051c003165e4eac74d409f8c220bf414e408b9cb2000c642831f04ba01ce23a82b5019e027a02fc0291d2d017600180c503163b4c804823701ad016604e8003000a2d0421b402981720174014810700b2017c03980a3011613dc001805b095218049d580ef29ce3c02077c4e9196a141445e88e1050e2d047c9408b813a3b9404e808a814702e402e802900060f3c9d580a31d3501ce02f80b900ba00a408e800280bf02e402e80291fea01cc07a80032756121402f844716823d9a039c0b91cd1016605c805d0052041c001800501de3b040c584f70006016c2548601275613a428288bd11c20a1c7e5402980060014039901b005213fc04e813725e239d2014c003000a3f6402c810f01e6016c27b93ab0952180408a83e9289a22dc41888b519362d040148eb4822b13a465a8505117a238414382bc821f000c0c58ebd00b613dc9d584e909523ed42828601021d01660018c751c460a5427493ab05a6) (q (ReplayFast.packedGroup 6 0x20406089d905c64b2432580210c02006c25484ab2bd21e340c084cf0bf604a42cc403fa412509c01d803f24222c1c00b403fa41202f49049211007e0bc424284f5011218e40e284dd05a603f4a8c851511f25a049bb88cf017e1764856804c800300043d240f580020cea079c0012ad503c60008f8281df00046ae40ed80023a4a075c0011ac103760008f4a81af000482840d5800212e2069c00120ad032e0009060819300047df40c18002413a05fc0011c0d02f60008de88173000480940b7800232fa058c0011e9102b60008f468147000471a40a180023d3a04fc0011e4102760008cbc812f0004795409380023d12048c00120a5022e0008ff0810b00047de40818002415203fc0011ab501ee0008d5e80ef0004787407380023e12035c0011f15019e0008f7e80cb0004740405f800240c202dc001205d01360008e0a80830004701403f8002378201dc0011ddd00de2ea8563035e51940fb8250805300049048e02804b0004826401780023fb2005c0011f75000e7448001807e002c000801d0006009401b93db100e22dc0338001003a002c014803b0082027400b4041807e00940058001003a00dc0768f54806f01040058036802f05cc00b4041801600ec01484fb0002007404e817305090096000801d00164082001c02500060c7c002800b00f500fe0058077005100ee005805e8053002c03940258002002c00e8ffb00160094000801d00fd002e01f84e71882000c00580c5007e010401d80290072139c1cf8ff4808300fc01480030016031400284e7026a3e82014c03f09ce31040018029001500ee005803b007e139c620809d000603c4005403b83ea0002005c03f09ce31040128ecb00021ae400182b5007e0104aed82dd0016013401d4041807e002c02684e7004a2ccc76c400b804a000c005808b0006010402d802500020ad416e80971d82000c15a80010d72016c0b6865719a2033c1b0808480170004001802500163af2026c03f09ce310402680251d96167400084db004a1ae40c280751e050136000802501260e2c77e4041804a567201fc03f00ca01340208003007e139c000865719a2020404f8505013a22dc45a806b234622c47418e951d2e13ec57b9271239614e471b8611278a0244723409f81020104001803f009a01542738505013a22dc45e806b234623847418e952396180400b80c11c6e21440cf81db1c8e130490a834a8103000c01f80c502110136001803f000224e473a4017800613ec57b80010cae334400b4041800600fc00089390082000c01f84e70002013428288b511620f3c27d8af70a723a5c11993c50ad2391a026c00104e600fa020c003007e0314002818b049e396201fc025000200fc04f80810082013477d8efd289a22dc8d1927102450106012809f007e121427380010cae3344001804d0082137c77d8cab013a513477288b709ee2bdc1a78543222e192c17192c92a0e063c0df409f8002000c05b804c812702740128ee4810300940018081011700147604081804a000400193171c5101fe1fa800280ef000400e80651d3501ce0128415000101aea2f8c7c80570b2c06e802a80cb000449c8002809b0094714403f804a3b5a01bc1110001009601f8025009a000400e8003006e0194020906b196a054c7c9403f80d600de012803f09d2310401b406b804a000400180b700c9017e04e80b1000100de000801d1ff5009601f804d09d2017c012803700720e7c1d98ff4806f009402f803f009a13a401b83b3073e3f6a012c05f007e013427480010006009428288b5102201ac064932703aa3a5c1e68f8e80d713a428288b51fea03ac7fb40258002009426f80030082013401f805f00d601cc04e84e90112192c17192c9031e01dc65a8505116e01e427b950705021554b4a82051e2101de000800300824b240c7864b09be0274274865719a240ec6bc805b09ee541c254828103723e3431085550d6e0754214808120da0504aa54025809a00fc02f807309d20294000801d0a0a22d4408932703a607547238405004901ce734800109be03d432595071fea32d47b3406b80be00fc026806b00e639d40649025196a0982039c4e91fb6082c7ee406b809a017c000864b070239d480d84df196a541c7b9405f807e013404e800100be01ac1d980731fee5a440688f6680e700041c58fe480d7000400180b700d6013401f8e6901923a5a035c0ad00020e2c597805f80be00dc01f804d09d2000432b8c412746064c1d7405f807e01341c08073015a398c0648e78807f017c035803909d201341cf803f0002007403f906a807f017c02684e900fe00fc035839f000235e435c82dd0077086c000865719a2051c0c7803b297901ae0008003262e017c03f804d09d2086c28288b7112e1ae41e782b52bb6195c66882dd00d6178c5dc8bd104da3a7474a912100ea32d471b804f1c8d01ae00182b500b6025c00082dd0d72576c98b809300d601dc2ee80c1048501feaf3800080bf017c02684e9006e0e7c80d8037009a13a405295b927460b3c0ce800109b606140c9818f0002027410d801d0c9601fc2f080d10f1a44749b1829704223df42118625080101fe000864b0cae33442b1838b1a3e3ccc7b787871551017e02f800280f7000400e8fca80ef000c02d80010cae3344021891925be5a12035c003056a) (ReplayFast.packedGroup 6 0x12c40d6805a8047024401180050082005c05c949b004a03042428087100a4b8445884b100b613ec030855709e2508c29c90f505da1a14a7f80ba8047005c05c8005008207fc25882a500b6566c8b1401f832a01da00ac0b9000f001c00e80d6800f008c01c801f002a009c1828005002e010416a9447101a20142e7884f10221834328802901e22acc060806301020a942fb8c0b26fe001c92f81410a2a0dd4a0c80248053007c3068005008213e400a90db01820b1495081d305da01e40a44027804600e40058027002e511c406880510c62044328801f2756183402094fb0182018c04084572925009e863801e8047008c013831f003e00540778003000a01140de804100961834328802904e2018c012808105a60a942fb925f11fa200c426889904f24cc40a091ae8053007c30680ef01d613e400a81eb21460b0403e831502b5008e013831f003e005405280030016011401480d921aa008c012860d0ca2018c04085e30ec2115c5718ad308225512014d3ab003d009e00f90c7002d007e00e80b901ae007c0138003060a0014add4027803e016c05c801506aa00149d7401f803a035c05c805b002a002c013801f000600e496c80f10052005c5ad8805048a2044aeb84e08053002c05c800300724b640788015014a03a200fc0270b3a002c02d805309de007406b80b9090a01fc00a801f002e2d04078855103aa204c40a9139112e2284014802502564ba407e81150e92038c31b863b01024cc422d923300c500a627e80ef01d6007406b811f09ba158c31b864f0a52458200fc02700b6002c00a8267004a00a4078801f025500a605c809b275d009e005805b00a6007406b80b90182009c00182d7255d009e00a8023801603040ef80a5291600940e48b4102220654078401f87b60b6cb524015803a02e406b8093007a007c046801500d2009c182964d01d6005c258805b0c1a02fc01480250002008c08d8080805300cc1828017288e201484c8811009601a42ea8037032e03c406f94bf03a6071c1284027807a007c019804b00d2002c07984b1229e56d4404880300da431c1528016803f009c00a803d0052000c258805b04ce0094000860d115a007c08d80810ec20dac0788559033201c2014c069014a000c0058267000214bc0844027ab2e00f2011c2d500ad005600a803d0066012c02e8029016202b42798027004604f404b809f00ee0b5416282e90bd900a602e801500520c1402f80d30116147c16a804700ae032a02fd3b70049017601e848500ba028c0588015015a155c279809d016e012c02f80470142019403b8ab303ca4d0440988170c7618f48d188df1732169c2d485170a3a1e5c4758889119222041ef8ab901c612c429f406580ba2d04051405f8d0600f402f8395013d017e2ab84f329f6077c4098817234620c446f85a9168201dc2f486a7241d01760608015007a017402584b1004a0c7c02384f30a3e194402f8b4100ca13e430690a300fa0bb4a5c80a900d6204c8d18b9880cb5b8c033405f8aae019407684f90c1a495c5cc853901f6234202ec36f002a00f400b802501d601a425895b5014e0c2c08b85db01021d8408e40298182005401e84b10052495c0128383001500a621e805f0286017200ac0150125009e0398305255e027a00ac03d002a009c01480c105aa245416281d30962016c0b0920501e100a601e8015004e0c7c0238033288e203443182d500d200a406480cb2a6a026417690a309f2183403e40298066009ca23880510220b5416292a105da00a2013c027060a005a013c04b00161d540604015807a024c25880030182137401984850096022402d84f9059203c406f8ab326822ae4409863707b6005412c802680fb1944166807981ee1aa201ec041017200f4049407385ae037201ec03d00e6035c000937e80e700f401c810100e6001406b801700b6002c16a92d9036a03c4176865100f100a6328802900f315a40924073807a00e408080d700b60c14005914f25b220140788811021a427a01ec1230006049c06b8093000a040401e80850bee448444d90c3168256247ae403d807a017c2fb807d00f100f602984ef007a194416f8b4100e65414078407380a613bc03980df032207549ae92611026096441892f5059504a6044855903aa49e2093c20f000504960dd83eb0fa9048e092800301ae024c01285f702450496635800282034eac0204029820200a2091d1211136430c11b958901e1047e26e823c823b14bc0008c128237194403141178db256ba07bc0f721e504560ca85e911a654aa088c2110bba2ca2087c15d0e6a0adc1bd847307b1042606c816301ea2ab2080c1d5298d03a616c83eb276a06cc26b8cd30596006c16c80e9276a574c1f781b307d6135c2b882ff2c0a53b416583ab26a503f614d881326b903ee27981388063590c01840f7803a011a073c55904d502fe1d1816a817b0dcc07340b5833602d4047404dac42135c19b403f890a13d4044863929624cc2018c64b05ba53c495e9246805303ec06440218042000c1078029005f2d0407840298082012c044821b03aa06c44098815100600a4418881d008200c407a809304f2037c0c8802f18f6099425f8014805343549888ac8804300940058003007e00ec904824d038a4b1c26e86830052005c925881911c203bc0758c4f0202)))) (q (q (ReplayFast.packedGroup 5 0xd4005807f00f602440ce84f5229e203440288e1102200a406b8009002e00cc176800f00624b5c07881d30099003e00a8091004e002c05c914f101a238440288110052035c01982f305ea13d4a3d884f001e012c029807b00fe00d406a88a310e20b5c2fb837704fd00ce00a80910c7213d4054909f269e012402d80c109ee042a014c027001600a4012811901e202e48a7880b218649c4060856f100a204400a809109ea00cc17d80aa8067009c0058029004a046407080f08053009c00580b9033a0054048803300b600a4af3801680670e2c0609691006500c60ce803500b1009e0138031007a005c01b93f6807b00c405c802b004e012c01a90b5182e204c06b880703fa4ee201bc0b9060a035c35c81cb071601d404040318172121401584f5004e012c01a8089004a068c9de92c524ce201440485f103a6204484c924b2326005c176830501ae1ae432582dd00624dcc57080f08063037c61991c50fed009e01380b88057005404840278082009c00240299602450a013c2b501d60c1406b80cf010659ac0af81570061007e0cf801e804700ec0488023004e00ac06b80370052002a01bd21100060c1405c402b804e008c9fa81f500b500a68b880fe804f008c8b88023004a0244001802701ae03fc00580c705ae18e40438301243a074402d80c129ea23e46fa83070101009e011802727ea016c0628041004a002c9b488052132068467191bf07b6074c91e961d01e1009e01186b90225008e0138023000600a4a81800b1272192c171827315920304049816301ea08745a081cf229a03c4057819103b22bba014c023000624e405c88fb0016009402096951682024c07380f08047008c32b8027820e02e2011c0d70046009c00b80b92936202c8618029005609cc01280b901265624078856f040e2b82015c00b09fe0b4405c949b101a218c405884704e600940d080550856020432588052132213c07780eb008601bc078855905c208840878b8d005602f412c8043021e2f041d685f102aa106a014c00b04e600940d080172936202c4238809103e201484c880d10c60b4404680ef01d6010406d84b1054a4ce402d9687219604bc17691f303a603c4194952b020615640bc84510102024c1ed82e10f060dec20e4027802e008c00580b90122030406b8027005200ce06880f08053136c09680b30101009ea4d880b2186211c04380c1090a201407c880d109e218c168803900fe01ec01292710aae06841b392e103da024c28e85170c7e22243688933105a009c113822b292607640ee8041029a03c402a82f7077e0ed40d4402788ae1d92011c0b901ae0014020802301d6) (q (ReplayFast.packedGroup 4 0xa601880f1000e01040258027005613d40078033004a4e340058029017100ce01880f1000e0104016804b004e00ac27a808f0ab2066c96b880d100a20240ea81e303c2213c40890991006464c17682f32536030c12c83db016a49cc320863f01ca0b74016807f00f61ae405c81f30a3a124c45786d10ff621ec1538279070a09f2018c0070012024c00780a521b603a2013c0d7004e00cc01584f5000e02940208017009602e4182800b006200a60c98028806700d401584f505e20b542f6831f000e37ac0198b5a806b001c7088c15005500ce015800718c231940288de2800f00ac00380b8806303a4078402980720162003c029007213d400380690012024cad1800b25b2064ca1281d501aa4b5c40288a3001a204484c887d02ee02ac0ba855f05ea0f7a014c0f10012024c00380a52b4603a2003c0090172001c049809101de03ac002801700160bc404a80f105a2526c11c880500b62044027934f0181003e02080b9004e00ac27a8029002e03040078031005a0094a0180f0806300c40758ce88063003c01584f5014a03a405294b7297a499a007c0c1005613d4007802985e20b442f6400f801e074c0f28027231e03c2013c0090125003e0048093058a003c0059691198e03c2007c2cf01d6005c18280d70d721162004c015004e) (ReplayFast.packedGroup 3 0x2c5a0802b01ae03c4006801109ea004c00640059682003cb4a80d701e2005c015855909ea18e4178800900160014013400d8ab218e427a80fd06e2003441a95f0801f00a4005800f01ae00140e18b41002e00542bb80a5071e006c0828093008214bc07882a50002066459c40298056005c0498b4101e2037c0ea95f1212e4c9a007c017005613d431c80290126002c007802e805300ac58380050081009e02081210171002600480110027004c974400f82520044a82400983aa0a6c1dd40078056001c0078009012601040168029002e492c4098807004e023c9b480f121b6002a013c007004e003c012838b0499))) (q (ReplayFast.packedGroup 2 0x2e40028009019a583c005802b0aee03040008557007d002e004800519fa0064066960f017200ac2bb836b000203c42ac803e8013002c0068b41001200ac27a801f001e00bc2ac80df03aa05dc419881723a20102007cb41001a001401584f5262e035c31c800f025203c2007c485017100360498009ad2a) (q (ReplayFast.packedGroup 1 0x2e400081070006000406280b921a256ea000c0010075000e01180018002009400a80910002001c05280208003001c0018001000a0e44004400181ae) (ReplayFast.packedGroup 0 0x3003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34360 : (runProg 6 (evenMask 217) (s34360,get4 s34360 0) p34360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h48 h56 h82 h85 h94 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34360 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z7676,(R u1 Z3 1)⟩,⟨Z760,(R Z4353 u56 56),Z760,Z760⟩,⟨(R u94 Z1533 94),Z5699,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2594,Z6855,Z2594,Z2594⟩⟩,⟨⟨(R Z191 u100 100),Z3593,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u18 Z909 18),(R Z4664 u48 48),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1657,(R Z6072 u104 104),Z1657,Z1657⟩,⟨Z2805,(R Z7001 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z480,Z3817,Z480,Z480⟩,⟨(R u85 Z1177 85),Z4922,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2000 101),(R Z6464 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2955 57),(R (R Z7156 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z648,Z4080,Z648,Z648⟩,⟨(R u27 Z1362 27),Z5235,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z6645 u44 44) u108 108),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3198,(R (R Z7363 u44 44) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,(R (R (R Z7752 u44 44) u98 98) u108 108),(R u65 Z26 65)⟩,⟨Z783,Z4424,Z783,Z783⟩,⟨(R u94 Z1550 94),(R Z5841 u48 48),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u116 Z2680 116),Z6889,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R Z297 u69 69),Z3645,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u18 Z990 18),(R Z4720 u56 56),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1784,Z6136,Z1784,Z1784⟩,⟨Z2854,Z7024,Z2854,Z2854⟩⟩,⟨⟨Z508,Z3861,Z508,Z508⟩,⟨Z1202,(R Z5053 u56 56),Z1202,Z1202⟩,⟨Z2136,(R (R Z6537 u98 98) u104 104),Z2136,Z2136⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7194 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z686,Z4156,Z686,Z686⟩,⟨(R u91 Z1387 91),Z5341,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,Z6729,Z2398,Z2398⟩,⟨Z3241,(R (R Z7427 u44 44) u108 108),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R (R Z7780 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z816,Z4504,Z816,Z816⟩,⟨(R u91 Z1585 91),Z5954,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2714 37),Z6920,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z382,Z3707,Z382,Z382⟩,⟨(R u85 Z1073 85),(R (R Z4806 u8 8) u48 48),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1885 37),(R (R Z6205 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2915 57),(R (R Z7075 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z565,Z3892,Z565,Z565⟩,⟨Z1236,Z5096,Z1236,Z1236⟩,⟨(R Z2195 u44 44),(R Z6570 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3112 57),(R (R Z7258 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z710,Z4224,Z710,Z710⟩,⟨(R u27 Z1403 27),Z5416,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2425,Z6759,Z2425,Z2425⟩,⟨(R (R Z3288 u48 48) u56 56),(R Z7466 u104 104),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,(R Z7811 u104 104),(R u65 Z127 65)⟩,⟨(R u65 Z872 65),Z4604,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1632 u30 30),(R (R Z6001 u44 44) u108 108),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6944,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3756,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R (R Z4886 u8 8) u48 48),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6282,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u121 Z2937 121),(R Z7136 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z612,(R Z4016 u8 8),Z612,Z612⟩,⟨Z1253,(R Z5158 u48 48),Z1253,Z1253⟩,⟨Z2299,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2299,Z2299⟩,⟨Z3172,(R Z7333 u98 98),Z3172,Z3172⟩⟩,⟨⟨Z735,(R Z4288 u48 48),Z735,Z735⟩,⟨(R Z1470 u30 30),Z5529,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6821 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3308,(R Z7650 u98 98),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3375,(R Z7735 u98 98),(R u1 Z7 1)⟩,⟨Z766,Z4364,Z766,Z766⟩,⟨(R u94 Z1537 94),(R Z5747 u56 56),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u116 Z2621 116),(R Z6861 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3613,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z954 27),(R Z4672 u48 48),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6084,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2826,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2826,Z2826⟩⟩,⟨⟨Z488,Z3824,Z488,Z488⟩,⟨Z1182,(R Z4945 u48 48),Z1182,Z1182⟩,⟨(R u57 Z2070 57),Z6469,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2975 121),Z7176,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4100,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1368 27),(R Z5261 u48 48),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2367,Z6678,Z2367,Z2367⟩,⟨(R u94 Z3202 94),(R Z7375 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3436,(R Z7757 u98 98),(R u65 Z33 65)⟩,⟨(R (R Z802 u8 8) u48 48),(R Z4444 u48 48),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u27 Z1554 27),(R (R Z5849 u48 48) u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2688 116),(R (R Z6894 u44 44) u108 108),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3661,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1014 u52 52),(R Z4734 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1814 u100 100),(R (R Z6142 u44 44) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2858,Z7034,Z2858,Z2858⟩⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,⟨(R Z1222 u8 8),(R Z5066 u48 48),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2150,(R (R (R Z6541 u44 44) u98 98) u108 108),Z2150,Z2150⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7228 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z698,Z4168,Z698,Z698⟩,⟨(R u91 Z1391 91),(R Z5356 u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2406 u48 48),Z6739,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3251,Z7432,Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z88,Z3475,Z7789,Z88⟩,⟨Z820,Z4524,Z820,Z820⟩,⟨(R u91 Z1592 91),Z5963,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2734 101),Z6926,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z390,Z3718,Z390,Z390⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4833 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1891 101),Z6246,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2924 57),(R Z7110 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z587 u44 44),(R Z3958 u56 56),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1241,Z5106,Z1241,Z1241⟩,⟨Z2214,(R (R Z6574 u44 44) u108 108),Z2214,Z2214⟩,⟨(R u57 Z3123 57),(R Z7267 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u94 Z714 94),Z4244,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1423 91),(R Z5460 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2430,(R Z6771 u104 104),Z2430,Z2430⟩,⟨Z3295,(R (R Z7471 u44 44) u108 108),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z141,Z3564,(R (R Z7820 u44 44) u108 108),Z141⟩,⟨(R u18 Z892 18),Z4620,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨Z1640,Z6005,Z1640,Z1640⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6975 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3775,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1137,(R (R Z4898 u8 8) u56 56),Z1137,Z1137⟩,⟨(R u37 Z1962 37),Z6313,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2942 121),Z7140,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4033 u8 8) u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5174 u48 48) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2311 101),(R Z6610 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3182 u30 30),Z7337,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z744,Z4301,Z744,Z744⟩,⟨(R u94 Z1477 94),Z5595,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2511,(R (R Z6840 u98 98) u104 104),Z2511,Z2511⟩,⟨Z3312,Z7655,Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R Z7740 u98 98),(R u1 Z11 1)⟩,⟨Z772,Z4388,Z772,Z772⟩,⟨(R u94 Z1541 94),(R (R Z5798 u48 48) u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 Z2630 116),(R (R Z6866 u44 44) u108 108),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3619,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z4688,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6101,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2831 u56 56),(R Z7014 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z498,Z3835,Z498,Z498⟩,⟨(R u85 Z1187 85),(R Z4995 u48 48),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2106 121),Z6474,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2979 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z672,Z4120,Z672,Z672⟩,⟨(R u91 Z1378 91),(R (R Z5294 u48 48) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2376,Z6716,Z2376,Z2376⟩,⟨Z3211,(R (R Z7380 u44 44) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3443,(R Z7770 u104 104),(R u18 (R u1 Z38 1) 18)⟩,⟨Z807,Z4460,Z807,Z807⟩,⟨(R u27 Z1564 27),(R Z5871 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6902,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨Z335,Z3668,Z335,Z335⟩,⟨Z1032,(R (R Z4761 u8 8) u48 48),Z1032,Z1032⟩,⟨(R u36 Z1822 36),Z6170,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 Z2890 116),Z7051,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3875,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5074,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2166 u108 108),(R Z6546 u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7236,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z702,Z4184,Z702,Z702⟩,⟨(R u27 Z1395 27),Z5371,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2412,Z6746,Z2412,Z2412⟩,⟨Z3260,(R Z7448 u98 98),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,(R (R (R Z7800 u44 44) u104 104) u108 108),(R u1 Z100 1)⟩,⟨Z825,(R Z4540 u56 56),Z825,Z825⟩,⟨Z1606,Z5982,Z1606,Z1606⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6931,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z400,Z3742,Z400,Z400⟩,⟨(R u18 Z1107 18),(R (R Z4845 u8 8) u56 56),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1896 101),Z6258,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2929 57),Z7116,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z591 u44 44),(R Z3984 u8 8),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1245,(R Z5123 u56 56),Z1245,Z1245⟩,⟨(R Z2221 u108 108),Z6581,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3138 121),(R (R Z7272 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z719,Z4260,Z719,Z719⟩,⟨(R u91 Z1427 91),(R (R Z5490 u48 48) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,(R Z6783 u98 98),Z2434,Z2434⟩,⟨Z3299,Z7477,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z175,Z3572,(R (R Z7825 u44 44) u108 108),Z175⟩,⟨(R u18 Z899 18),Z4640,(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R u94 Z1644 94),Z6030,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2794,(R Z6992 u98 98),Z2794,Z2794⟩⟩,⟨⟨Z455,Z3789,Z455,Z455⟩,⟨Z1158,Z4905,Z1158,Z1158⟩,⟨(R u37 Z1972 37),(R (R Z6321 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2946,(R Z7146 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z630,(R Z4044 u8 8),Z630,Z630⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5188 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),(R Z6624 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3187,(R (R Z7354 u98 98) u104 104),Z3187,Z3187⟩⟩,⟨⟨Z751,Z4312,Z751,Z751⟩,⟨(R u85 Z1487 85),(R (R Z5634 u48 48) u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2541,(R Z6846 u98 98),Z2541,Z2541⟩,⟨Z3316,(R Z7662 u104 104),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R (R Z7746 u98 98) u104 104),(R u65 Z21 65)⟩,⟨Z776,(R Z4408 u56 56),Z776,Z776⟩,⟨(R u94 Z1546 94),(R Z5813 u56 56),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u116 Z2674 116),Z6871,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z289,Z3635,Z289,Z289⟩,⟨(R u91 Z980 91),Z4704,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u36 Z1771 36),(R Z6130 u98 98),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2840,(R (R Z7019 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z504,Z3854,Z504,Z504⟩,⟨Z1193,(R Z5036 u48 48),Z1193,Z1193⟩,⟨Z2124,(R Z6533 u98 98),Z2124,Z2124⟩,⟨Z2998,Z7186,Z2998,Z2998⟩⟩,⟨⟨Z678,Z4136,Z678,Z678⟩,⟨(R u91 Z1382 91),(R Z5308 u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2380,(R (R Z6724 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3233,Z7389,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R Z7775 u104 104),(R u1 Z42 1)⟩,⟨Z811,Z4480,Z811,Z811⟩,⟨(R u27 Z1571 27),(R Z5923 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u37 Z2703 37),Z6911,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z350 u69 69),Z3691,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1036 u82 82),(R (R Z4777 u8 8) u48 48),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z6194 u98 98),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u116 Z2898 116),(R Z7060 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3880,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1232,Z5079,Z1232,Z1232⟩,⟨Z2170,(R Z6558 u98 98),Z2170,Z2170⟩,⟨Z3105,(R Z7251 u98 98),Z3105,Z3105⟩⟩,⟨⟨Z706,Z4204,Z706,Z706⟩,⟨(R u27 Z1399 27),(R (R Z5399 u48 48) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,Z6755,Z2418,Z2418⟩,⟨Z3265,(R (R Z7454 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3538,(R Z7805 u104 104),(R u65 Z117 65)⟩,⟨Z830,Z4592,Z830,Z830⟩,⟨(R Z1627 u30 30),Z5994,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2758,(R (R Z6939 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R Z404 u104 104),Z3749,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R (R Z4872 u8 8) u56 56),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6269,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2933 121),(R Z7131 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z602,(R Z3996 u8 8),Z602,Z602⟩,⟨Z1249,Z5133,Z1249,Z1249⟩,⟨(R u37 Z2285 37),Z6596,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3155,Z7285,Z3155,Z3155⟩⟩,⟨⟨Z728,Z4271,Z728,Z728⟩,⟨Z1446,(R Z5505 u56 56),Z1446,Z1446⟩,⟨Z2477,Z6788,Z2477,Z2477⟩,⟨Z3303,(R (R (R Z7645 u44 44) u98 98) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z184,Z3578,Z7835,Z184⟩,⟨(R u18 Z905 18),(R Z4656 u48 48),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u94 Z1648 94),(R Z6064 u98 98),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2801,(R Z6996 u98 98),Z2801,Z2801⟩⟩,⟨⟨Z471,Z3810,Z471,Z471⟩,⟨(R Z1170 u21 21),Z4913,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1996 101),(R Z6456 u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2950 57),(R Z7151 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z642,Z4064,Z642,Z642⟩,⟨(R Z1330 u30 30),(R Z5215 u48 48),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2335,(R (R Z6632 u44 44) u108 108),Z2335,Z2335⟩,⟨(R u94 Z3194 94),(R Z7359 u98 98),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z755,Z4336,Z755,Z755⟩,⟨(R u94 Z1529 94),(R Z5676 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2562 u52 52),Z6850,(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3327,(R (R Z7670 u44 44) u108 108),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z7680,(R u1 Z4 1)⟩,⟨Z761,(R Z4355 u56 56),Z761,Z761⟩,⟨(R u94 Z1534 94),(R Z5703 u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2616 u52 52),(R (R (R Z6856 u44 44) u104 104) u108 108),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z192 u100 100),Z3594,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z936,(R Z4665 u48 48),Z936,Z936⟩,⟨Z1659,(R (R Z6074 u44 44) u108 108),Z1659,Z1659⟩,⟨Z2806,(R (R Z7002 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z481,Z3818,Z481,Z481⟩,⟨(R u85 Z1178 85),(R Z4930 u48 48),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2009 u104 104),(R (R Z6465 u44 44) u108 108),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2956 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z656,Z4088,Z656,Z656⟩,⟨(R u27 Z1363 27),(R Z5240 u48 48),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2354 u38 38),(R (R Z6646 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u94 Z3199 94),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,(R (R (R Z7753 u44 44) u98 98) u108 108),(R u65 Z27 65)⟩,⟨Z789,Z4428,Z789,Z789⟩,⟨(R u94 Z1551 94),(R (R Z5843 u48 48) u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u116 Z2682 116),(R Z6891 u98 98),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R Z298 u69 69),Z3652,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u18 Z1000 18),Z4724,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1791,(R Z6138 u104 104),Z1791,Z1791⟩,⟨Z2855,Z7025,Z2855,Z2855⟩⟩,⟨⟨Z509,Z3862,Z509,Z509⟩,⟨Z1203,Z5060,Z1203,Z1203⟩,⟨(R Z2138 u44 44),(R (R Z6538 u98 98) u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7195 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z689,Z4160,Z689,Z689⟩,⟨(R u91 Z1388 91),(R Z5345 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,Z6731,Z2401,Z2401⟩,⟨Z3245,Z7428,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3469,(R (R Z7781 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z817,Z4508,Z817,Z817⟩,⟨(R u91 Z1586 91),Z5960,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2722 u21 21),(R Z6922 u98 98),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z384,Z3708,Z384,Z384⟩,⟨(R u85 Z1079 85),(R (R Z4809 u8 8) u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6206 u44 44) u108 108),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2916 57),Z7080,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z576,Z3914,Z576,Z576⟩,⟨Z1237,(R Z5098 u56 56),Z1237,Z1237⟩,⟨Z2207,(R Z6571 u104 104),Z2207,Z2207⟩,⟨(R u57 Z3116 57),Z7259,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4228 u48 48),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1404 27),Z5417,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2427,Z6762,Z2427,Z2427⟩,⟨Z3291,(R Z7467 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3550,(R Z7815 u104 104),(R u65 Z129 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4608 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1634 94),(R (R Z6002 u44 44) u108 108),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6972 u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3757,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1131 85),(R (R Z4887 u8 8) u48 48),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1959 37),Z6301,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2939 121),(R Z7137 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4024 u8 8) u48 48),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1254,Z5167,Z1254,Z1254⟩,⟨(R u101 Z2304 101),(R Z6605 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3175,Z7334,Z3175,Z3175⟩⟩,⟨⟨Z738,Z4292,Z738,Z738⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R Z5568 u48 48) u56 56),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6822 u44 44) u108 108),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3309,(R Z7652 u104 104),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3376,(R Z7736 u98 98),(R u1 Z8 1)⟩,⟨Z768,Z4368,Z768,Z768⟩,⟨(R u94 Z1538 94),(R Z5748 u56 56),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2623 116),(R Z6862 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3614,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z964 91),Z4676,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6092,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2827 u56 56),(R Z7010 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z489,Z3825,Z489,Z489⟩,⟨Z1183,(R Z4962 u56 56),Z1183,Z1183⟩,⟨(R u57 Z2083 57),Z6470,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u121 Z2976 121),(R Z7178 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4108 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1369 27),(R Z5264 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2368,Z6684,Z2368,Z2368⟩,⟨(R u94 Z3203 94),(R Z7376 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3437,(R Z7761 u98 98),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z803 u8 8) u48 48),Z4448,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u27 Z1558 27),(R Z5850 u48 48),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2691 116),Z6896,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3663,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1021,(R Z4738 u8 8),Z1021,Z1021⟩,⟨(R Z1815 u100 100),(R (R Z6144 u44 44) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2886 116),(R Z7043 u98 98),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3868,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1223 u56 56),Z5067,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2162,(R (R (R Z6542 u44 44) u98 98) u108 108),Z2162,Z2162⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7230 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z699,Z4172,Z699,Z699⟩,⟨(R u91 Z1392 91),Z5360,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2407 u48 48),(R Z6740 u104 104),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3257,(R (R Z7445 u98 98) u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,Z7790,(R u1 Z89 1)⟩,⟨Z821,(R Z4528 u48 48),Z821,Z821⟩,⟨(R u91 Z1596 91),Z5965,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6927,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z391,Z3719,Z391,Z391⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4834 u8 8) u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1892 101),(R Z6254 u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2925 57),(R (R Z7111 u44 44) u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z588 u44 44),(R Z3976 u8 8),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1242,(R Z5108 u48 48),Z1242,Z1242⟩,⟨(R Z2217 u108 108),(R (R Z6576 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z3132 121),(R Z7269 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z715,Z4248,Z715,Z715⟩,⟨(R u91 Z1424 91),(R Z5474 u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2431,(R (R Z6772 u44 44) u108 108),Z2431,Z2431⟩,⟨Z3296,(R (R Z7472 u44 44) u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3566,(R (R Z7821 u44 44) u108 108),(R u36 Z161 36)⟩,⟨(R u18 Z894 18),(R Z4624 u48 48),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1641,Z6006,Z1641,Z1641⟩,⟨Z2781,Z6976,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),Z3776,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1141 94),(R (R Z4899 u8 8) u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u37 Z1969 37),(R Z6317 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2943 121),Z7143,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4035 u8 8) u56 56),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5175 u48 48),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),(R Z6611 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3183 u30 30),Z7338,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z745,Z4303,Z745,Z745⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5596,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u121 Z2516 121),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3313,Z7658,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u1 Z16 1)⟩,⟨Z773,(R Z4396 u48 48),Z773,Z773⟩,⟨(R u94 Z1542 94),(R Z5800 u48 48),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2632,(R (R Z6867 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3620,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z973 91),Z4692,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1726 36),Z6105,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2834,(R Z7015 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z499,Z3837,Z499,Z499⟩,⟨(R u85 Z1188 85),Z4999,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2112,Z6476,Z2112,Z2112⟩,⟨(R u121 Z2980 121),Z7182,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z673,Z4124,Z673,Z673⟩,⟨(R u91 Z1379 91),(R Z5295 u48 48),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2377,(R Z6721 u98 98),Z2377,Z2377⟩,⟨Z3219,(R (R Z7381 u44 44) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3446,(R Z7771 u104 104),(R u1 Z39 1)⟩,⟨Z808,Z4464,Z808,Z808⟩,⟨(R u27 Z1565 27),Z5906,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z6907 u98 98),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3670,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u116 Z1033 116),(R Z4762 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u36 Z1825 36),Z6171,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 Z2892 116),Z7056,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5075,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6548 u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u116 Z3089 116),(R Z7248 u98 98),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R u94 Z703 94),Z4188,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u27 Z1396 27),Z5372,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2414,Z6748,Z2414,Z2414⟩,⟨Z3262,(R Z7450 u98 98),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3508,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u1 Z101 1)⟩,⟨Z826,Z4544,Z826,Z826⟩,⟨Z1615,(R Z5989 u98 98),Z1615,Z1615⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6934,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z401 u104 104),Z3743,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u18 Z1108 18),(R (R Z4852 u8 8) u48 48),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1898 101),(R Z6261 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),(R Z7128 u98 98),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z592,(R Z3988 u8 8),Z592,Z592⟩,⟨Z1246,Z5129,Z1246,Z1246⟩,⟨Z2222,Z6582,Z2222,Z2222⟩,⟨(R u121 Z3142 121),(R (R Z7275 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z724,Z4264,Z724,Z724⟩,⟨(R u91 Z1428 91),(R Z5492 u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2464,(R Z6785 u104 104),Z2464,Z2464⟩,⟨Z3300,Z7481,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z178,Z3574,(R (R Z7830 u44 44) u108 108),Z178⟩,⟨(R u18 Z901 18),Z4644,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u94 Z1645 94),Z6054,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2795,(R (R Z6993 u98 98) u104 104),Z2795,Z2795⟩⟩,⟨⟨Z459,Z3791,Z459,Z459⟩,⟨Z1167,Z4906,Z1167,Z1167⟩,⟨(R u37 Z1973 37),(R (R Z6322 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2947 57),(R Z7147 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z634,(R Z4048 u8 8),Z634,Z634⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5189 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),(R Z6628 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u94 Z3188 94),(R (R (R Z7355 u44 44) u98 98) u108 108),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z752,Z4316,Z752,Z752⟩,⟨(R u85 Z1493 85),(R Z5635 u48 48),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u18 Z2548 18),(R Z6847 u98 98),(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3317,(R Z7665 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R (R (R Z7748 u44 44) u98 98) u108 108),(R u65 Z22 65)⟩,⟨Z777,Z4412,Z777,Z777⟩,⟨(R u94 Z1547 94),(R (R Z5819 u48 48) u56 56),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u116 Z2675 116),Z6872,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z294 u69 69),Z3637,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z982 91),Z4708,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u36 Z1773 36),(R Z6131 u98 98),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2841,(R (R Z7020 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z505,Z3858,Z505,Z505⟩,⟨Z1194,(R (R Z5038 u48 48) u56 56),Z1194,Z1194⟩,⟨Z2126,(R Z6534 u98 98),Z2126,Z2126⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7187,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z680,Z4140,Z680,Z680⟩,⟨(R u91 Z1383 91),(R Z5309 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2381,Z6725,Z2381,Z2381⟩,⟨Z3234,Z7390,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3456,(R (R Z7776 u44 44) u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨Z812,(R Z4488 u48 48),Z812,Z812⟩,⟨(R u27 Z1572 27),(R (R Z5926 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2706 37),Z6912,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3692,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1069 85),(R (R Z4780 u8 8) u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1879 37),(R Z6196 u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2900,(R (R Z7061 u44 44) u108 108),Z2900,Z2900⟩⟩,⟨⟨(R u91 Z555 91),Z3881,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1233,(R Z5081 u48 48),Z1233,Z1233⟩,⟨Z2181,(R Z6562 u98 98),Z2181,Z2181⟩,⟨(R u57 Z3106 57),(R Z7252 u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u94 Z707 94),Z4208,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1400 27),(R Z5400 u48 48),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2420,(R Z6756 u104 104),Z2420,Z2420⟩,⟨Z3268,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3539,(R Z7806 u104 104),(R u65 Z118 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z4593 u48 48),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1628 u30 30),Z5996,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2760,Z6940,Z2760,Z2760⟩⟩,⟨⟨(R Z405 u104 104),Z3750,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1124 85),(R (R Z4876 u8 8) u48 48),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1939 101),Z6270,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2934 121),(R Z7132 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z603,(R Z4000 u8 8),Z603,Z603⟩,⟨Z1250,(R Z5134 u56 56),Z1250,Z1250⟩,⟨(R u37 Z2290 37),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3158,(R Z7297 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z729,Z4272,Z729,Z729⟩,⟨Z1447,(R Z5514 u48 48),Z1447,Z1447⟩,⟨(R (R Z2482 u104 104) u108 108),Z6790,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3304,(R Z7646 u98 98),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z188,Z3579,Z188,Z188⟩,⟨(R u18 Z906 18),(R (R Z4657 u48 48) u56 56),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1649,Z6066,Z1649,Z1649⟩,⟨Z2802,(R Z6998 u98 98),Z2802,Z2802⟩⟩,⟨⟨Z472,Z3811,Z472,Z472⟩,⟨Z1173,(R Z4914 u48 48),Z1173,Z1173⟩,⟨(R u101 Z1997 101),Z6457,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2951 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z643,Z4068,Z643,Z643⟩,⟨(R u94 Z1345 94),(R Z5218 u56 56),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2348,(R (R Z6636 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3195,(R Z7360 u98 98),Z3195,Z3195⟩⟩,⟨⟨Z757,(R Z4344 u48 48),Z757,Z757⟩,⟨(R u94 Z1530 94),(R Z5688 u48 48),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u116 Z2568 116),Z6851,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3337,(R (R Z7671 u44 44) u108 108),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R (R Z7733 u98 98) u104 104),(R u1 Z5 1)⟩,⟨Z764,(R Z4356 u56 56),Z764,Z764⟩,⟨(R u94 Z1535 94),Z5705,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2618 u52 52),(R Z6857 u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R Z193 u100 100),Z3595,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u27 Z941 27),(R Z4667 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6076 u44 44) u108 108),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2821,Z7004,Z2821,Z2821⟩⟩,⟨⟨Z484,Z3820,Z484,Z484⟩,⟨Z1180,(R Z4933 u56 56),Z1180,Z1180⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R Z6466 u44 44) u108 108),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u121 Z2973 121),Z7165,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4092,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1365 27),(R Z5251 u48 48),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z6651 u44 44) u108 108),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R u94 Z3200 94),(R Z7371 u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R Z7754 u98 98),(R u65 Z31 65)⟩,⟨(R (R Z799 u8 8) u48 48),Z4436,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u94 Z1552 94),(R (R Z5847 u48 48) u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u116 Z2684 116),Z6892,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z300,Z3653,Z300,Z300⟩,⟨(R u18 Z1001 18),Z4728,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R Z1812 u100 100),(R Z6140 u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2856,Z7028,Z2856,Z2856⟩⟩,⟨⟨Z510,Z3863,Z510,Z510⟩,⟨Z1206,Z5061,Z1206,Z1206⟩,⟨(R Z2140 u44 44),(R (R Z6539 u98 98) u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7196,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4163 u48 48),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u91 Z1389 91),Z5349,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2403 u48 48),Z6733,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3246,Z7429,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3470,Z7782,(R u65 Z66 65)⟩,⟨Z818,Z4512,Z818,Z818⟩,⟨(R u91 Z1590 91),Z5961,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2729 101),(R Z6924 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z385,Z3713,Z385,Z385⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4822 u8 8) u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1889 101),Z6233,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2918 57),(R Z7108 u98 98),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z577,Z3930,Z577,Z577⟩,⟨Z1239,Z5100,Z1239,Z1239⟩,⟨Z2209,(R Z6572 u104 104),Z2209,Z2209⟩,⟨(R u57 Z3117 57),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z712,Z4232,Z712,Z712⟩,⟨(R u91 Z1421 91),(R Z5427 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2428,(R Z6769 u98 98),Z2428,Z2428⟩,⟨Z3292,(R (R Z7468 u44 44) u108 108),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3551,(R Z7817 u104 104),(R u65 Z130 65)⟩,⟨(R u18 Z885 18),Z4612,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u94 Z1635 94),(R (R Z6003 u44 44) u108 108),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6973,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3763,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1135 94),(R (R Z4888 u8 8) u48 48),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1960 37),(R Z6310 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2940 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4028 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5172 u48 48),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),(R Z6606 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3180 u30 30),(R Z7335 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z739,Z4296,Z739,Z739⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5583 u56 56),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u57 Z2490 57),Z6827,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3310,(R (R Z7653 u44 44) u108 108),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3378,(R Z7738 u98 98),(R u1 Z9 1)⟩,⟨Z770,Z4372,Z770,Z770⟩,⟨(R u94 Z1539 94),(R Z5749 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2626 116),(R (R Z6863 u44 44) u108 108),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z247,Z3615,Z247,Z247⟩,⟨(R u91 Z967 91),(R Z4680 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6094,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2829 u56 56),(R Z7011 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z496,Z3830,Z496,Z496⟩,⟨Z1184,Z4979,Z1184,Z1184⟩,⟨(R u121 Z2093 121),Z6472,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2977 121),Z7179,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4112,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1372 27),(R Z5281 u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2371,Z6713,Z2371,Z2371⟩,⟨(R u94 Z3204 94),(R (R Z7377 u44 44) u108 108),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R Z7768 u98 98),(R u1 Z36 1)⟩,⟨Z804,Z4452,Z804,Z804⟩,⟨(R u27 Z1559 27),(R Z5869 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6899,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z331,Z3665,Z331,Z331⟩,⟨(R u116 Z1022 116),(R Z4742 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1817,Z6145,Z1817,Z1817⟩,⟨Z2887,(R Z7045 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u27 Z522 27),Z3873,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5069 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z6543 u44 44) u98 98) u108 108),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z3074 u52 52),(R (R Z7231 u44 44) u108 108),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u94 Z700 94),(R Z4176 u56 56),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1393 91),Z5362,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2408,(R (R Z6741 u44 44) u108 108),Z2408,Z2408⟩,⟨Z3258,(R (R (R Z7446 u44 44) u98 98) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R (R (R Z7797 u44 44) u104 104) u108 108),(R u1 Z92 1)⟩,⟨Z822,Z4532,Z822,Z822⟩,⟨(R u91 Z1597 91),Z5969,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2738 101),Z6929,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z393,Z3722,Z393,Z393⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4835 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1894 101),(R Z6256 u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2927 57),Z7112,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z589 u44 44),(R Z3979 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1243,Z5115,Z1243,Z1243⟩,⟨(R Z2219 u108 108),Z6577,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z3136 121),(R Z7270 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u94 Z716 94),Z4252,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1425 91),(R Z5477 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2432,Z6774,Z2432,Z2432⟩,⟨Z3297,(R (R Z7473 u44 44) u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3569,(R (R Z7822 u44 44) u108 108),(R Z162 u8 8)⟩,⟨(R u18 Z896 18),Z4628,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1642,Z6022,Z1642,Z1642⟩,⟨Z2790,Z6977,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z443 65),Z3780,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,(R (R Z4900 u8 8) u56 56),Z1148,Z1148⟩,⟨(R u37 Z1970 37),(R Z6318 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2944 121),Z7144,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,(R (R Z4036 u8 8) u56 56),Z618,Z618⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5176 u48 48),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),(R Z6612 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3184 u30 30),Z7341,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z747,Z4304,Z747,Z747⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5618 u48 48),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u121 Z2523 121),(R Z6842 u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3314,(R (R (R Z7660 u44 44) u104 104) u108 108),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R (R Z7742 u98 98) u104 104),(R u1 Z18 1)⟩,⟨Z774,Z4400,Z774,Z774⟩,⟨(R u94 Z1543 94),(R Z5811 u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2639,(R (R Z6868 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨(R Z272 u38 38),Z3632,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z977 91),(R Z4696 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),Z6122,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2837,(R (R Z7016 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z500,Z3840,Z500,Z500⟩,⟨(R u85 Z1189 85),(R Z5005 u48 48),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2117,Z6482,Z2117,Z2117⟩,⟨(R u121 Z2981 121),Z7183,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z675,Z4128,Z675,Z675⟩,⟨(R u91 Z1380 91),(R Z5296 u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2378,Z6722,Z2378,Z2378⟩,⟨Z3220,Z7383,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3449,(R Z7773 u104 104),(R u1 Z40 1)⟩,⟨Z809,Z4468,Z809,Z809⟩,⟨(R u27 Z1566 27),Z5907,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z6909 u104 104),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3689,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u116 Z1034 116),(R (R Z4764 u8 8) u56 56),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u36 Z1831 36),Z6185,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2894,(R Z7058 u98 98),Z2894,Z2894⟩⟩,⟨⟨(R u91 Z548 91),Z3877,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1230,Z5076,Z1230,Z1230⟩,⟨(R Z2168 u98 98),(R Z6549 u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u116 Z3096 116),(R (R Z7249 u98 98) u104 104),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z704,Z4192,Z704,Z704⟩,⟨(R u27 Z1397 27),(R Z5383 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2415,Z6749,Z2415,Z2415⟩,⟨Z3263,(R Z7451 u98 98),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u65 Z115 65)⟩,⟨Z827,Z4548,Z827,Z827⟩,⟨Z1625,(R Z5990 u98 98),Z1625,Z1625⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6936 u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z402 u104 104),Z3745,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1111,(R (R Z4855 u8 8) u56 56),Z1111,Z1111⟩,⟨(R u101 Z1899 101),(R (R Z6265 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),(R (R Z7129 u98 98) u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z593,(R Z3991 u8 8),Z593,Z593⟩,⟨Z1247,(R Z5131 u48 48),Z1247,Z1247⟩,⟨Z2276,Z6590,Z2276,Z2276⟩,⟨(R u121 Z3143 121),(R (R Z7276 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z726,Z4268,Z726,Z726⟩,⟨(R u91 Z1429 91),(R Z5503 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2465,(R (R Z6786 u44 44) u108 108),Z2465,Z2465⟩,⟨Z3301,(R Z7643 u98 98),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z179,Z3575,(R (R Z7831 u44 44) u108 108),Z179⟩,⟨(R u18 Z903 18),Z4648,(R u18 Z903 18),(R u18 Z903 18)⟩,⟨(R u94 Z1646 94),(R Z6061 u98 98),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2797,(R (R (R Z6994 u44 44) u98 98) u108 108),Z2797,Z2797⟩⟩,⟨⟨Z462,Z3792,Z462,Z462⟩,⟨Z1168,Z4908,Z1168,Z1168⟩,⟨(R u37 Z1974 37),Z6325,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2948 57),(R Z7149 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z639,Z4052,Z639,Z639⟩,⟨Z1307,(R Z5201 u48 48),Z1307,Z1307⟩,⟨Z2325,(R (R Z6629 u44 44) u108 108),Z2325,Z2325⟩,⟨Z3192,(R Z7356 u98 98),Z3192,Z3192⟩⟩,⟨⟨Z753,Z4320,Z753,Z753⟩,⟨(R u94 Z1527 94),(R Z5636 u48 48),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u18 Z2559 18),(R Z6848 u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3319,(R (R Z7667 u44 44) u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R (R (R Z7749 u44 44) u98 98) u108 108),(R u65 Z23 65)⟩,⟨Z778,Z4416,Z778,Z778⟩,⟨(R u94 Z1548 94),Z5829,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u116 Z2677 116),Z6876,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z295 u69 69),Z3641,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z985,(R Z4712 u56 56),Z985,Z985⟩,⟨(R u36 Z1774 36),(R Z6132 u98 98),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2850,(R (R Z7021 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨Z506,Z3859,Z506,Z506⟩,⟨Z1199,(R Z5039 u48 48),Z1199,Z1199⟩,⟨Z2134,(R Z6535 u98 98),Z2134,Z2134⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7190,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z682,Z4144,Z682,Z682⟩,⟨(R u91 Z1384 91),Z5321,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z6726,Z2382,Z2382⟩,⟨Z3239,(R Z7424 u98 98),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R (R Z7777 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z813,Z4492,Z813,Z813⟩,⟨(R u91 Z1580 91),(R (R Z5927 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2708 37),Z6915,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z380,Z3694,Z380,Z380⟩,⟨(R u85 Z1070 85),(R (R Z4795 u8 8) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1880 37),(R Z6201 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u116 Z2903 116),(R Z7072 u98 98),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3883,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1234,Z5085,Z1234,Z1234⟩,⟨(R Z2193 u44 44),(R Z6565 u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3110 57),(R Z7255 u98 98),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z708,Z4212,Z708,Z708⟩,⟨(R u27 Z1401 27),(R Z5401 u48 48),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2421,(R (R Z6757 u44 44) u108 108),Z2421,Z2421⟩,⟨Z3271,(R Z7462 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3540,(R Z7807 u104 104),(R u65 Z125 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z4596 u48 48),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1629 u30 30),(R Z5998 u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2762,Z6941,Z2762,Z2762⟩⟩,⟨⟨Z406,Z3752,Z406,Z406⟩,⟨(R u85 Z1125 85),(R (R Z4883 u8 8) u48 48),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1940 101),Z6273,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2935 121),(R Z7134 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z605,(R Z4004 u8 8),Z605,Z605⟩,⟨Z1251,Z5135,Z1251,Z1251⟩,⟨(R u37 Z2291 37),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3160,(R (R Z7300 u44 44) u108 108),Z3160,Z3160⟩⟩,⟨⟨Z731,Z4280,Z731,Z731⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5525 u48 48),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6791,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3305,(R Z7647 u98 98),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3589,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u18 Z907 18),(R (R Z4659 u48 48) u56 56),(R u18 Z907 18),(R u18 Z907 18)⟩,⟨Z1650,Z6068,Z1650,Z1650⟩,⟨Z2803,(R Z6999 u98 98),Z2803,Z2803⟩⟩,⟨⟨Z475,Z3813,Z475,Z475⟩,⟨(R u85 Z1175 85),Z4918,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1998 101),(R Z6461 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2952 57),(R (R Z7153 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z644,Z4072,Z644,Z644⟩,⟨(R u94 Z1352 94),(R Z5228 u48 48),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z6642 u44 44) u108 108),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3196,(R Z7361 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z758,Z4348,Z758,Z758⟩,⟨(R u94 Z1531 94),(R (R Z5689 u48 48) u56 56),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u116 Z2578 116),Z6853,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3339,(R (R Z7672 u44 44) u108 108),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,(R (R (R Z7734 u44 44) u98 98) u108 108),(R u1 Z6 1)⟩,⟨Z765,Z4360,Z765,Z765⟩,⟨(R u94 Z1536 94),(R (R Z5734 u48 48) u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2619 u52 52),(R Z6858 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3596,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z945 27),(R Z4668 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6080,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2824,Z7007,Z2824,Z2824⟩⟩,⟨⟨Z486,Z3823,Z486,Z486⟩,⟨Z1181,Z4937,Z1181,Z1181⟩,⟨(R u57 Z2067 57),(R (R Z6468 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2974 121),Z7173,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4096 u48 48),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1367 27),Z5255,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2361,Z6664,Z2361,Z2361⟩,⟨Z3201,(R Z7372 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R Z7756 u98 98),(R u65 Z32 65)⟩,⟨(R (R Z801 u8 8) u48 48),Z4440,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨Z1553,(R (R Z5848 u48 48) u56 56),Z1553,Z1553⟩,⟨(R u116 Z2686 116),(R Z6893 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3656,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u18 Z1003 18),Z4732,(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R Z1813 u100 100),(R (R Z6141 u44 44) u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2857,Z7029,Z2857,Z2857⟩⟩,⟨⟨Z511,Z3864,Z511,Z511⟩,⟨Z1212,Z5065,Z1212,Z1212⟩,⟨(R Z2141 u44 44),(R (R Z6540 u98 98) u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7200,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4164 u48 48),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1390 91),Z5352,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2404 u48 48),(R Z6738 u98 98),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3247,Z7431,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3472,Z7785,(R (R Z87 u82 82) u98 98)⟩,⟨Z819,Z4520,Z819,Z819⟩,⟨(R u91 Z1591 91),Z5962,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 Z2732 101),(R (R Z6925 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z387,Z3716,Z387,Z387⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4826 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z6245,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2923 57),Z7109,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z586,Z3950,Z586,Z586⟩,⟨Z1240,Z5103,Z1240,Z1240⟩,⟨Z2211,(R (R Z6573 u44 44) u108 108),Z2211,Z2211⟩,⟨(R u57 Z3118 57),(R Z7266 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4240 u56 56),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1422 91),Z5455,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2429,Z6770,Z2429,Z2429⟩,⟨Z3293,(R (R Z7469 u44 44) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z139,Z3563,(R (R Z7818 u44 44) u108 108),Z139⟩,⟨(R u18 Z887 18),Z4616,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u94 Z1636 94),(R (R Z6004 u44 44) u108 108),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2778 u38 38),(R Z6974 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1136 94),(R (R Z4890 u8 8) u56 56),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1961 37),(R Z6312 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2941 121),Z7139,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4032 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5173 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),(R Z6609 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3181 u30 30),(R (R Z7336 u44 44) u108 108),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z742,(R Z4300 u56 56),Z742,Z742⟩,⟨(R u94 Z1476 94),(R Z5591 u48 48),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2499 57),(R Z6839 u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3311,Z7654,Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3380,(R Z7739 u98 98),(R u1 Z10 1)⟩,⟨Z771,Z4380,Z771,Z771⟩,⟨(R u94 Z1540 94),(R Z5796 u48 48),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2627 116),(R (R Z6864 u44 44) u108 108),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3616,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z970 91),Z4684,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6096,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2830 u56 56),(R Z7013 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z497,Z3833,Z497,Z497⟩,⟨(R u85 Z1186 85),(R Z4984 u48 48),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2102 121),Z6473,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2978 121),(R Z7180 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z671,Z4116,Z671,Z671⟩,⟨(R u27 Z1377 27),(R Z5285 u48 48),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2374,Z6715,Z2374,Z2374⟩,⟨Z3205,(R (R Z7378 u44 44) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3441,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u1 Z37 1)⟩,⟨Z805,(R Z4456 u56 56),Z805,Z805⟩,⟨(R u27 Z1560 27),(R Z5870 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6901,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z334,Z3666,Z334,Z334⟩,⟨(R u116 Z1025 116),(R Z4759 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u36 Z1819 36),Z6169,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2889,(R (R Z7046 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R u27 Z531 27),Z3874,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5073,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R (R Z6544 u44 44) u98 98) u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7233,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z701,Z4180,Z701,Z701⟩,⟨Z1394,Z5370,Z1394,Z1394⟩,⟨Z2411,Z6742,Z2411,Z2411⟩,⟨Z3259,(R Z7447 u98 98),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3495,(R (R (R Z7798 u44 44) u104 104) u108 108),(R u1 Z99 1)⟩,⟨Z823,Z4536,Z823,Z823⟩,⟨(R u91 Z1598 91),Z5981,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2740 101),Z6930,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z396,Z3739,Z396,Z396⟩,⟨Z1095,(R (R Z4842 u8 8) u48 48),Z1095,Z1095⟩,⟨(R u101 Z1895 101),Z6257,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2928 57),Z7113,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z590 u44 44),(R Z3980 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1244,(R Z5120 u48 48),Z1244,Z1244⟩,⟨(R Z2220 u108 108),Z6578,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z3137 121),(R Z7271 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u94 Z717 94),Z4256,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1426 91),Z5478,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2433,Z6777,Z2433,Z2433⟩,⟨Z3298,Z7474,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z172,Z3570,(R (R Z7824 u44 44) u108 108),Z172⟩,⟨(R u18 Z898 18),(R Z4636 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u94 Z1643 94),Z6024,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2792,Z6980,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z450 65),Z3784,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1154,Z4904,Z1154,Z1154⟩,⟨(R u37 Z1971 37),(R Z6319 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2945 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z621,(R Z4040 u8 8),Z621,Z621⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5187 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6622 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3186,(R Z7353 u98 98),Z3186,Z3186⟩⟩,⟨⟨Z749,Z4308,Z749,Z749⟩,⟨(R u94 Z1483 94),(R Z5633 u48 48),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2537,(R Z6843 u98 98),Z2537,Z2537⟩,⟨Z3315,(R Z7661 u104 104),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R (R Z7743 u98 98) u104 104),(R u65 Z19 65)⟩,⟨Z775,Z4404,Z775,Z775⟩,⟨(R u94 Z1544 94),(R Z5812 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2646,Z6869,Z2646,Z2646⟩⟩,⟨⟨Z287,Z3633,Z287,Z287⟩,⟨(R u91 Z979 91),Z4700,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,Z6124,Z1765,Z1765⟩,⟨Z2839,(R (R Z7017 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z501,Z3841,Z501,Z501⟩,⟨(R u85 Z1190 85),(R Z5029 u48 48),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2122,Z6486,Z2122,Z2122⟩,⟨(R u121 Z2982 121),Z7185,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z676,Z4132,Z676,Z676⟩,⟨(R u91 Z1381 91),(R Z5297 u48 48),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2379,(R Z6723 u104 104),Z2379,Z2379⟩,⟨Z3221,Z7386,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3451,(R Z7774 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨Z810,Z4472,Z810,Z810⟩,⟨(R u27 Z1570 27),Z5918,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2700,(R (R Z6910 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R Z349 u69 69),Z3690,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u116 Z1035 116),(R Z4769 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6186,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u116 Z2896 116),Z7059,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3879,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1231,Z5077,Z1231,Z1231⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6550 u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R Z3101 u108 108),(R (R (R Z7250 u44 44) u98 98) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u94 Z705 94),Z4196,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1398 27),(R Z5386 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2416,(R Z6754 u98 98),Z2416,Z2416⟩,⟨Z3264,(R Z7453 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3515,(R Z7803 u104 104),(R u65 Z116 65)⟩,⟨Z829,Z4552,Z829,Z829⟩,⟨Z1626,(R Z5992 u98 98),Z1626,Z1626⟩,⟨Z2753,(R Z6938 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z403 u104 104),Z3746,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u18 Z1114 18),(R (R Z4869 u8 8) u48 48),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1901 101),(R (R Z6266 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z596,(R Z3992 u8 8),Z596,Z596⟩,⟨Z1248,Z5132,Z1248,Z1248⟩,⟨(R u37 Z2278 37),Z6594,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3144 121),Z7278,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z727,Z4269,Z727,Z727⟩,⟨(R u91 Z1430 91),(R Z5504 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2471,Z6787,Z2471,Z2471⟩,⟨Z3302,(R (R Z7644 u98 98) u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z181,Z3577,(R (R Z7832 u44 44) u108 108),Z181⟩,⟨(R u18 Z904 18),(R Z4652 u48 48),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u94 Z1647 94),(R Z6062 u98 98),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2800,(R Z6995 u98 98),Z2800,Z2800⟩⟩,⟨⟨Z469,Z3803,Z469,Z469⟩,⟨(R Z1169 u21 21),Z4909,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1995 101),(R Z6454 u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2949 57),(R Z7150 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z640,Z4060,Z640,Z640⟩,⟨(R u18 Z1321 18),(R Z5204 u56 56),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2329,(R (R Z6630 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u94 Z3193 94),(R Z7357 u98 98),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z754,Z4328,Z754,Z754⟩,⟨(R u94 Z1528 94),Z5674,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u18 Z2560 18),(R (R Z6849 u44 44) u108 108),(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3321,(R (R Z7668 u44 44) u108 108),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,(R (R (R Z7751 u44 44) u98 98) u108 108),(R u65 Z25 65)⟩,⟨Z780,Z4420,Z780,Z780⟩,⟨(R u94 Z1549 94),(R (R Z5839 u48 48) u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u116 Z2678 116),Z6883,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3642,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z989,(R Z4716 u56 56),Z989,Z989⟩,⟨(R u36 Z1775 36),Z6134,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2853,Z7022,Z2853,Z2853⟩⟩,⟨⟨Z507,Z3860,Z507,Z507⟩,⟨Z1201,(R Z5040 u48 48),Z1201,Z1201⟩,⟨Z2135,(R Z6536 u98 98),Z2135,Z2135⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7192 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z684,Z4148,Z684,Z684⟩,⟨(R u91 Z1385 91),Z5340,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2394,Z6728,Z2394,Z2394⟩,⟨Z3240,Z7425,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3463,(R (R Z7779 u44 44) u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨Z814,(R Z4500 u56 56),Z814,Z814⟩,⟨(R u91 Z1584 91),Z5930,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u37 Z2712 37),Z6917,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z381,Z3696,Z381,Z381⟩,⟨(R u85 Z1072 85),(R Z4801 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1882 37),(R Z6203 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2909 u104 104),(R Z7074 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z560,Z3886,Z560,Z560⟩,⟨Z1235,(R Z5095 u48 48),Z1235,Z1235⟩,⟨(R Z2194 u44 44),(R Z6569 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3111 57),(R Z7257 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u94 Z709 94),Z4220,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u27 Z1402 27),(R Z5414 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2424,Z6758,Z2424,Z2424⟩,⟨Z3277,(R Z7463 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R Z7810 u104 104),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4600,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1630 u30 30),(R Z6000 u104 104),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2771,Z6943,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z411 1),Z3754,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R (R (R Z4885 u8 8) u48 48) u56 56),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1941 101),Z6276,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2936 121),(R Z7135 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z608,(R Z4008 u8 8),Z608,Z608⟩,⟨Z1252,(R Z5141 u48 48),Z1252,Z1252⟩,⟨(R u37 Z2296 37),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3166,Z7301,Z3166,Z3166⟩⟩,⟨⟨Z733,Z4284,Z733,Z733⟩,⟨(R (R Z1469 u21 21) u30 30),Z5526,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R Z2485 u104 104),(R Z6819 u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3307,(R Z7649 u98 98),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3591,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u18 Z908 18),(R (R Z4660 u48 48) u56 56),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1651,(R Z6070 u104 104),Z1651,Z1651⟩,⟨Z2804,(R Z7000 u98 98),Z2804,Z2804⟩⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,⟨(R u85 Z1176 85),Z4919,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1999 101),(R Z6462 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2953 57),(R (R Z7155 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z647,Z4076,Z647,Z647⟩,⟨(R Z1357 u82 82),(R Z5231 u56 56),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R Z6644 u44 44) u108 108),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R u94 Z3197 94),(R Z7362 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z759,Z4352,Z759,Z759⟩,⟨(R u94 Z1532 94),(R Z5690 u48 48),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R (R Z2592 u82 82) u98 98),Z6854,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3341,Z7673,Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34360 ok34360)
