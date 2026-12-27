import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s40162 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 8117450188125295378468) (lf 57349)) (node (lf 12953313437) (lf 107214464712756) (lf 12953313437) (lf 12953313437)) (node (lf 17114325167) (lf 1116998268757999680) (lf 17114325167) (lf 17114325167)) (node (lf 64328208785445) (lf 8781587002582412951560) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 13355901063) (lf 3440955) (lf 107764756545596) (lf 13355901063)) (node (lf 2751782921) (lf 954870336271843392) (lf 2751782921) (lf 2751782921)) (node (lf 13490495625) (lf 1112503467102568468) (lf 13490495625) (lf 13490495625)) (node (lf 7449927727) (lf 114358605185036) (lf 7449927727) (lf 7449927727))) (node (node (lf 46731190509587) (lf 3441003) (lf 9445723872015111913552) (lf 46731190509587)) (node (lf 103916265447589) (lf 1117018065000661092) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327672045589) (lf 990900781685899334) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443547861) (lf 9445669792535699652622) (lf 16443547861) (lf 16443547861))) (node (node (lf 85232590957988797898440714) (lf 783712106397941788) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 94905178124558541550665770) (lf 774711505487986718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698569883) (lf 8117206978352254140424) (lf 14698569883) (lf 14698569883)) (node (lf 9445872513900345131196) (lf 129752305074196) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1138823) (lf 3293455) (lf 9445669804630327558180) (lf 1138823)) (node (lf 15235080355) (lf 878307492130979886) (lf 15235080355) (lf 15235080355)) (node (lf 581699) (lf 98415417835528) (lf 581699) (lf 581699)) (node (lf 1099004218327990436) (lf 7305550241306580729868) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 122891) (lf 3342661) (lf 140750105870396) (lf 122891)) (node (lf 10994736881380117200906) (lf 954873085252239432) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1925339) (lf 1112503467505221658) (lf 1925339) (lf 1925339)) (node (lf 8657952849) (lf 8191020979543525720078) (lf 8657952849) (lf 8657952849))) (node (node (lf 117110136348821) (lf 3408249) (lf 8781713149551467921500) (lf 117110136348821)) (node (lf 516147) (lf 900814493675225112) (lf 516147) (lf 516147)) (node (lf 134705007206597) (lf 1062963869255565392) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693423836756623416) (lf 84672327663636) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 33537050976269) (lf 1116999920441557020) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 6862972514117985091624) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297944788) (lf 8781316786604770230280) (lf 138553297944788) (lf 138553297944788)) (node (lf 140204578824415) (lf 1071941381091835930) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1409392645) (lf 3293467) (lf 12616957994) (lf 1409392645)) (node (lf 125906229436579) (lf 954870335466537012) (lf 125906229436579) (lf 125906229436579)) (node (lf 954873085387358340) (lf 1112518859460280328) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925227) (lf 7674539165976971395084) (lf 1925227) (lf 1925227))) (node (node (lf 9961448981879698046982) (lf 3162451) (lf 8707863109667572662340) (lf 9961448981879698046982)) (node (lf 7449468943) (lf 116557561462868) (lf 7449468943) (lf 7449468943)) (node (lf 14966989007) (lf 16577232932) (lf 14966989007) (lf 14966989007)) (node (lf 111830139851395718072385586) (lf 90169483231246) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 8412471988117571960860) (lf 2023591) (lf 2023591)) (node (lf 9076798001593970114710) (lf 16577708126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114816731) (lf 999880487445282836) (lf 17114816731) (lf 17114816731))) (node (node (lf 12684861589) (lf 107212987695134) (lf 12684861589) (lf 12684861589)) (node (lf 106115557138589) (lf 1144006672785342504) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202699612375) (lf 8781388844198808289288) (lf 140202699612375) (lf 140202699612375)) (node (lf 8658067577) (lf 8707755000186771390490) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 13959299114) (lf 7231862348606289805445)) (node (lf 1368103) (lf 900827140340645946) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 12013633548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 9445579719443640451084) (lf 1941613) (lf 1941613))) (node (node (lf 114358739894408) (lf 3342687) (lf 8781641079862801956934) (lf 114358739894408)) (node (lf 434227) (lf 1135024763170685014) (lf 434227) (lf 434227)) (node (lf 5839167571) (lf 12617932860) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 7674728318260832927758) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893321) (lf 954846693215076376) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 7379535384781250838556) (lf 12416622745) (lf 12416622745)) (node (lf 136353670561944) (lf 5682227753418909384712) (lf 136353670561944) (lf 136353670561944)) (node (lf 141304224768237) (lf 108861583835156) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10551960965571011592206) (lf 878307491728326696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 117659287683158) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 8117450172732132589576) (lf 7181475939) (lf 7181475939)) (node (lf 1157564759124410560) (lf 8781650062872800903194) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 155655) (lf 3227913) (lf 8781532974780047196196) (lf 155655)) (node (lf 1286297) (lf 107215270019136) (lf 1286297) (lf 1286297)) (node (lf 8657575997) (lf 1026937269984690260) (lf 8657575997) (lf 8657575997)) (node (lf 13134604253569890156580) (lf 8781641045777941495816) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 40134926082057) (lf 3309885) (lf 8707755018878469062716) (lf 40134926082057)) (node (lf 3825541129) (lf 107215269396544) (lf 3825541129) (lf 3825541129)) (node (lf 876623) (lf 12013699092) (lf 876623) (lf 876623)) (node (lf 140203773485231) (lf 8191345237617185357836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801155093) (lf 3285391) (lf 9445732879214366670928) (lf 46732801155093)) (node (lf 103915996881045) (lf 1144039662764933220) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509764628) (lf 1153030368271532102) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 991351) (lf 122055320911886) (lf 991351) (lf 991351))) (node (node (lf 6862900449933387776138) (lf 864776899690758172) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610971) (lf 864785697058848798) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332555817045) (lf 9445372551661757775880) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445872510601273245884) (lf 9445795896623801139220) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1204363) (lf 3195157) (lf 8781641061171104284708) (lf 1204363)) (node (lf 55528088969251) (lf 963865987097739310) (lf 55528088969251) (lf 55528088969251)) (node (lf 1728707) (lf 891811141637423112) (lf 1728707) (lf 1728707)) (node (lf 61029808365639) (lf 5682263784414951669772) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1171595) (lf 3342663) (lf 9445624786226239815748) (lf 1171595)) (node (lf 130304812884109) (lf 1026930675532202056) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 16577151002) (lf 1695823) (lf 1695823)) (node (lf 1056877) (lf 9445399576558056931342) (lf 1056877) (lf 1056877))) (node (node (lf 7822230218758660702340) (lf 3506553) (lf 130857722298476) (lf 7822230218758660702340)) (node (lf 1515699) (lf 774706007795548188) (lf 1515699) (lf 1515699)) (node (lf 9003002017000365523092) (lf 1071971068510322768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284664) (lf 6936714443421567451156) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10478164998020038606868) (lf 783713205909569566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11658630518499585720348) (lf 7379535391378320605224) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 138553297895580) (lf 7305604282303086018568) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445881521099734106302) (lf 103364428267546) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 990899676335603754) (lf 4630683653)) (node (lf 125906229469349) (lf 1026919680415924276) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 806222408020246540) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 9445426597056309575692) (lf 7315742763) (lf 7315742763))) (node (node (lf 81605370723245044522893318) (lf 3359063) (lf 130855037943876) (lf 81605370723245044522893318)) (node (lf 104465350049934) (lf 1035944475614822484) (lf 104465350049934) (lf 104465350049934)) (node (lf 16040714439) (lf 120952453488682) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 846754799298101262) (lf 2007219) (lf 2007219))) (node (node (lf 7895918115861830975622) (lf 878287699444989976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 864785696924631068) (lf 4362543157) (lf 4362543157)) (node (lf 16711868617) (lf 15839158380) (lf 16711868617) (lf 16711868617)) (node (lf 9372081034554964132026) (lf 1153002877057581076) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14832607389) (lf 1035935127282958366) (lf 14832607389) (lf 14832607389)) (node (lf 103915996946589) (lf 1135006073687605300) (lf 103915996946589) (lf 103915996946589)) (node (lf 1144036915530088606) (lf 990866690986557448) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 8658067521) (lf 8191291202118238208026) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3375413) (lf 14764703786) (lf 2617319431)) (node (lf 6912598055) (lf 102263910301754) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 9529876494) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517284) (lf 107761535320076) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1812127763) (lf 3490145) (lf 8781650087062056714310) (lf 1812127763)) (node (lf 1482931) (lf 125353654517856) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 999906881429028932) (lf 14698586323) (lf 14698586323)) (node (lf 8389566549) (lf 8781532962685419290638) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253525) (lf 107212585041944) (lf 1253525) (lf 1253525)) (node (lf 16711688377) (lf 9150485866255372320796) (lf 16711688377) (lf 16711688377)) (node (lf 8255152219) (lf 7231754255613330292744) (lf 8255152219) (lf 8255152219)) (node (lf 139105067180221) (lf 8191291198819703324692) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671579279) (lf 92368305651752) (lf 10671579279) (lf 10671579279)) (node (lf 8523341883) (lf 1144050656337707128) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 8781532959386884407304) (lf 15504023779) (lf 15504023779)) (node (lf 3162371) (lf 8781713113267584204826) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3244301) (lf 108862657576996) (lf 548883)) (node (lf 1335331) (lf 13087637600) (lf 1335331) (lf 1335331)) (node (lf 17248559295) (lf 1466487) (lf 17248559295) (lf 17248559295)) (node (lf 125909316706469) (lf 8781650052977196253192) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9740205152083657170950) (lf 3440961) (lf 120958896275516) (lf 9740205152083657170950)) (node (lf 101166412513444) (lf 1035935129564659776) (lf 101166412513444) (lf 101166412513444)) (node (lf 876635) (lf 1153002877057654804) (lf 876635) (lf 876635)) (node (lf 1144045712696983758) (lf 122055186694156) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980840614172431630340) (lf 3359091) (lf 8781713142954398154832) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 1135043454868357240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330785941) (lf 999913478498795600) (lf 121510330785941) (lf 121510330785941)) (node (lf 2040055) (lf 130851414065166) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539877081226) (lf 954870333855924252) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1126003273486450842) (lf 9298023791147809767454) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718556701) (lf 6936642379230459625480) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138711704186634616894) (lf 8191093043734633545754) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3408153) (lf 9445732855025110859812) (lf 1597587)) (node (lf 10773348921001831055364) (lf 1135014320159031342) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11953940565910847266882) (lf 1112503466297262088) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 131407143526567) (lf 7674512144379207122956) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 147335430619140) (lf 3260747) (lf 8707800059272789360708) (lf 147335430619140)) (node (lf 129754989961356) (lf 1117002668079775816) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465167) (lf 90163376373796) (lf 5436465167) (lf 5436465167)) (node (lf 1007733) (lf 8117261024846317568014) (lf 1007733) (lf 1007733))) (node (node (lf 2080579607) (lf 3375485) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 9371657643955939688476) (lf 2023609) (lf 2023609)) (node (lf 12618104422856248672278) (lf 14765416540) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 8117306064141126238228) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345243) (lf 837756401438113822) (lf 14832345243) (lf 14832345243)) (node (lf 11658900736126696718364) (lf 7822320299542938452008) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 53332690001951) (lf 84671522357256) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658083965) (lf 7674728324857902694426) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11074084997) (lf 3391779) (lf 1071964470836232234) (lf 11074084997)) (node (lf 125905692565637) (lf 1116999922052169780) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 98415686270988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181459499) (lf 936825693676060684) (lf 7181459499) (lf 7181459499))) (node (node (lf 9597722761) (lf 3539287) (lf 8117504250012521594950) (lf 9597722761)) (node (lf 1071961176664227982) (lf 1135023667417153620) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714383) (lf 2023466) (lf 16040714383) (lf 16040714383)) (node (lf 2056419) (lf 1062927584633110542) (lf 2056419) (lf 2056419))) (node (node (lf 1261021641035644936) (lf 878297595049787416) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362543145) (lf 1144008873822109724) (lf 4362543145) (lf 4362543145)) (node (lf 14295834777) (lf 15973376110) (lf 14295834777) (lf 14295834777)) (node (lf 70926889361469) (lf 9445579723841686962196) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730829) (lf 1144001176099864606) (lf 121508719730829) (lf 121508719730829)) (node (lf 7084401006900703232156) (lf 1116994973712973882) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329693) (lf 1071931485487185928) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926620958785) (lf 9445669799132769419290) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 79187223900077411688054791) (lf 3522869) (lf 1153043558988234794) (lf 79187223900077411688054791)) (node (lf 11745419427) (lf 1035935129162006586) (lf 11745419427) (lf 11745419427)) (node (lf 44535120437257) (lf 1112518859862933518) (lf 44535120437257) (lf 44535120437257)) (node (lf 138554371817700) (lf 8117459182130410602508) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14161191059) (lf 3391845) (lf 140750776959046) (lf 14161191059)) (node (lf 1482805) (lf 136348770959456) (lf 1482805) (lf 1482805)) (node (lf 14698569875) (lf 16577495108) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 8191246159524894654478) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393353) (lf 1116976279800709144) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405299277976) (lf 963856088607408156) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8255135771) (lf 8190984947447971807240) (lf 8255135771) (lf 8255135771)) (node (lf 141304224719037) (lf 9445669795834234535956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12819095695) (lf 1116985075893731368) (lf 12819095695) (lf 12819095695)) (node (lf 12953575611) (lf 9298023803242437673012) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 108860778528776) (lf 15504007331) (lf 15504007331)) (node (lf 3260675) (lf 990882084149346340) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3162383) (lf 8191291207615796346916) (lf 1138821)) (node (lf 2886000675) (lf 136352529481848) (lf 2886000675) (lf 2886000675)) (node (lf 17248559289) (lf 693629112828510216) (lf 17248559289) (lf 17248559289)) (node (lf 134705543946405) (lf 8781713103371979554824) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13490135177) (lf 3195205) (lf 122058407919676) (lf 13490135177)) (node (lf 58827831861283) (lf 1135014321366990912) (lf 58827831861283) (lf 58827831861283)) (node (lf 1925327) (lf 84665818234906) (lf 1925327) (lf 1925327)) (node (lf 1144045712428351662) (lf 140746884644876) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117108525670547) (lf 3506547) (lf 8707863122861712195676) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 1144052856904466556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832803989) (lf 13959618640) (lf 14832803989) (lf 14832803989)) (node (lf 2039929) (lf 6936669407425293664276) (lf 2039929) (lf 2039929))) (node (node (lf 51129237069845) (lf 1026906486276390940) (lf 51129237069845) (lf 51129237069845)) (node (lf 35738222026781) (lf 94569275064360) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 8117233999950018412552) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358985919) (lf 891797393312661530) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 872488965) (lf 3162395) (lf 8781713118765142343716) (lf 872488965)) (node (lf 99517145063587) (lf 878307492533633076) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940565910645915652) (lf 12013600776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720846502) (lf 9445399575458545303564) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11611119757) (lf 3211601) (lf 120959433146436) (lf 11611119757)) (node (lf 3154468879) (lf 1144024265844047944) (lf 3154468879) (lf 3154468879)) (node (lf 7449862223) (lf 990882084149420068) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 9445426598155821203470) (lf 1007715) (lf 1007715))) (node (node (lf 5838725143) (lf 3539325) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 7379454319987958022172) (lf 1564839) (lf 1564839)) (node (lf 14967038103) (lf 1153042459476590643) (lf 14967038103) (lf 14967038103)) (node (lf 16980599019) (lf 8781388850795878055956) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186381) (lf 900827138461597726) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399665325) (lf 954855486422417448) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364418591) (lf 7231862342004387381256) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808609) (lf 9445615755937240875034) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 1062958370958917674) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 1144021519816441908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 1112497969007476748) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726115) (lf 7231970430594467725324) (lf 15906726115) (lf 15906726115))) (node (node (lf 1712271) (lf 3342685) (lf 8781587036667273412678) (lf 1712271)) (node (lf 532527) (lf 1026938375871692886) (lf 532527) (lf 532527)) (node (lf 6510223433) (lf 882808893070671932) (lf 6510223433) (lf 6510223433)) (node (lf 1859763) (lf 8117414147233648443406) (lf 1859763) (lf 1859763))) (node (node (lf 1261038683667202056) (lf 864774700667502616) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8120639529) (lf 810733701276532764) (lf 8120639529) (lf 8120639529)) (node (lf 117661972889752) (lf 17181335680) (lf 117661972889752) (lf 117661972889752)) (node (lf 114852675792889672658419772) (lf 8707745989688981749780) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 34636696870927) (lf 810740296400142376) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298010295745849426076) (lf 1135012670757371968) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1585337444088922192) (lf 103363220307976) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304358969537) (lf 8781641055673546145818) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 1153051255569743914) (lf 13355786375)) (node (lf 15503515783) (lf 1144021520219095098) (lf 15503515783) (lf 15503515783)) (node (lf 14027399367) (lf 846758097833058324) (lf 14027399367) (lf 14027399367)) (node (lf 138554371768492) (lf 8781541968785162420236) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 7748434236364146507923) (lf 3408231) (lf 8191345275000580702288) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 139647305891936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995624981) (lf 1153029268759904324) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114357) (lf 8191291195521168441358) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437673631771) (lf 756690503801831452) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624059232283) (lf 1134992876326617116) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832853147) (lf 5682236760618164142088) (lf 14832853147) (lf 14832853147)) (node (lf 139104664527069) (lf 9445723839029763080212) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606218043535) (lf 1144021519011135528) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 9298059835337991585850) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520133) (lf 8117504215927661133832) (lf 59930162520133) (lf 59930162520133)) (node (lf 3416479) (lf 1071946878649974820) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3424519) (lf 8191237164420267802660) (lf 155653)) (node (lf 1302681) (lf 102266125246522) (lf 1302681) (lf 1302681)) (node (lf 17114325151) (lf 1135012667535917120) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382426180) (lf 9445669789237164769288) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 13356032135) (lf 3522875) (lf 8781532987974186729532) (lf 13356032135)) (node (lf 3825541157) (lf 963875882702389312) (lf 3825541157) (lf 3825541157)) (node (lf 14027399305) (lf 990873288056397844) (lf 14027399305) (lf 14027399305)) (node (lf 8523735087) (lf 8707800028486463782924) (lf 8523735087) (lf 8523735087))) (node (node (lf 46732801122323) (lf 3539307) (lf 122059750096976) (lf 46732801122323)) (node (lf 103916265447573) (lf 1135032459752079460) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 13289021510) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 120955809267726) (lf 16443547829) (lf 16443547829))) (node (node (lf 85232590957989897410068490) (lf 878300893853155356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 94905178124558541550665754) (lf 6862945487022662680606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846119067) (lf 78074452492296) (lf 16846119067) (lf 16846119067)) (node (lf 9445872513900345000124) (lf 130851816718356) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1204359) (lf 3326223) (lf 8191345250811324891172) (lf 1204359)) (node (lf 1017911383462019235) (lf 900815592314437678) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 680003) (lf 846775145363636232) (lf 680003) (lf 680003)) (node (lf 9003074083391570215076) (lf 7674485122781442850828) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 221195) (lf 3162439) (lf 7674737355146901635140) (lf 221195)) (node (lf 103915460010125) (lf 963880284506996808) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794187) (lf 990876586591281178) (lf 1794187) (lf 1794187)) (node (lf 1056879) (lf 81373390077966) (lf 1056879) (lf 1056879))) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 129757271130206) (lf 6641530511650192507012)) (node (lf 417831) (lf 1144008873553674264) (lf 417831) (lf 417831)) (node (lf 121510330671253) (lf 1112518864292118608) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249018101) (lf 8707556838504631844884) (lf 17249018101) (lf 17249018101))) (node (node (lf 51129237020685) (lf 1135014318951071772) (lf 51129237020685) (lf 51129237020685)) (node (lf 35738221977629) (lf 7379481348182792060968) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510666338460) (lf 9445399573259522048008) (lf 121510666338460) (lf 121510666338460)) (node (lf 140204578824383) (lf 1153006175592464410) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 2483134469) (lf 3326235) (lf 1071960072789655594) (lf 2483134469)) (node (lf 99517413531813) (lf 963869285632622644) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 1071955126732570632) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 8117261023746805940236) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593097067773902854) (lf 3391829) (lf 8781650085962545086532) (lf 9961593097067773902854)) (node (lf 61026049810447) (lf 116561319559252) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040730831) (lf 103358119960618) (lf 16040730831) (lf 16040730831)) (node (lf 2056437) (lf 8707601871202370748430) (lf 2056437) (lf 2056437))) (node (node (lf 10671546503) (lf 3506559) (lf 10671546503) (lf 10671546503)) (node (lf 2023575) (lf 9297915703657241051164) (lf 2023575) (lf 2023575)) (node (lf 14430150857) (lf 1112519964743286878) (lf 14430150857) (lf 14430150857)) (node (lf 17114816699) (lf 9932455956) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832345237) (lf 1026907585788018718) (lf 14832345237) (lf 14832345237)) (node (lf 139101174472885) (lf 837768498280611892) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699579551) (lf 9445471630853560107016) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590881) (lf 8781541976481743814682) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1105927) (lf 3326251) (lf 1062963868517138474) (lf 1105927)) (node (lf 3154452519) (lf 954870335869190202) (lf 3154452519) (lf 3154452519)) (node (lf 8486430125394151096454) (lf 9396215820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 7305793435686459179020) (lf 7315742821) (lf 7315742821))) (node (node (lf 1204243) (lf 3375457) (lf 9445723866517553774662) (lf 1204243)) (node (lf 483379) (lf 1135024766928781398) (lf 483379) (lf 483379)) (node (lf 6107619411) (lf 1112519962461585468) (lf 6107619411) (lf 6107619411)) (node (lf 8121131093) (lf 8117450176030667472910) (lf 8121131093) (lf 8121131093))) (node (node (lf 1253527) (lf 954870333587488792) (lf 1253527) (lf 1253527)) (node (lf 16711622837) (lf 9297996768450533867548) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 6051162634893771505672) (lf 1794139) (lf 1794139)) (node (lf 141304224768221) (lf 8781541973183208931348) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10551960982613777399830) (lf 900827139132686376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 1144031964640034902) (lf 4362592287) (lf 4362592287)) (node (lf 6778806307) (lf 8191237149027105013768) (lf 6778806307) (lf 6778806307)) (node (lf 141304291885248) (lf 129752707727386) (lf 141304291885248) (lf 141304291885248))))) (node (node (node (node (lf 286727) (lf 3326217) (lf 9445615761434799013924) (lf 286727)) (node (lf 1581213) (lf 109964250415176) (lf 1581213) (lf 1581213)) (node (lf 11806492703664705601592) (lf 9298185950421209350228) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13134604257418382180388) (lf 9445723832432693313544) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 9740061028098481635332) (lf 3350935) (lf 8781541995173441486908) (lf 9740061028098481635332)) (node (lf 92919941079177) (lf 1026926277485690944) (lf 92919941079177) (lf 92919941079177)) (node (lf 647179) (lf 9933086740) (lf 647179) (lf 647179)) (node (lf 140203773452495) (lf 120955675049996) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190509573) (lf 3309935) (lf 129756331606096) (lf 46731190509573)) (node (lf 134702859460773) (lf 1117019164512288870) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804051) (lf 1153057307581481030) (lf 14832804051) (lf 14832804051)) (node (lf 1040503) (lf 8781650056275731136526) (lf 1040503) (lf 1040503))) (node (node (lf 8043492070650799079562) (lf 878307490923020316) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 963864888861179934) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057749) (lf 5682263782215928414216) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 738675004102967322) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3227925) (lf 9445723847825856102436) (lf 1335435)) (node (lf 55528894308389) (lf 1026916381881040942) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 936823494652878856) (lf 1859779) (lf 1859779)) (node (lf 61029808136231) (lf 6936642381429482881036) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269899) (lf 3375433) (lf 8117504248913009967172) (lf 1269899)) (node (lf 103365704188044) (lf 1026930679290298440) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436465223) (lf 1071941381696372762) (lf 5436465223) (lf 5436465223)) (node (lf 893009) (lf 693632410759413774) (lf 893009) (lf 893009))) (node (node (lf 7822230220957683957892) (lf 3539321) (lf 140753327095916) (lf 7822230220957683957892)) (node (lf 1564857) (lf 6420178592157042720796) (lf 1564857) (lf 1564857)) (node (lf 1761367) (lf 1112519963803762768) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 7231862348601457147924) (lf 2056315) (lf 2056315))) (node (node (lf 10537361557) (lf 878297595452440606) (lf 10537361557) (lf 10537361557)) (node (lf 11658900736126696767540) (lf 837761896110571560) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1826911) (lf 7674539163777948139528) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 8707709964190497603610) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 999906875724562474) (lf 4630814725)) (node (lf 125905424130181) (lf 1026927929504596020) (lf 125905424130181) (lf 125905424130181)) (node (lf 56630687899719) (lf 806225706555179020) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960547) (lf 7231862344203410636812) (lf 7449960547) (lf 7449960547))) (node (node (lf 11745353871) (lf 3408215) (lf 140750642741316) (lf 11745353871)) (node (lf 130854635823270) (lf 1117009265149542484) (lf 130854635823270) (lf 130854635823270)) (node (lf 13893165199) (lf 122052099334186) (lf 13893165199) (lf 13893165199)) (node (lf 2056439) (lf 936826793187688462) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 878294296514854936) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 900814493943660572) (lf 3825639465) (lf 3825639465)) (node (lf 14430052505) (lf 15838666860) (lf 14430052505) (lf 14430052505)) (node (lf 2072701) (lf 7231970434992514236436) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 1116979578335592478) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905971885) (lf 1144013272942362676) (lf 139100905971885) (lf 139100905971885)) (node (lf 1144036915530023070) (lf 999873890375516168) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 70926889394241) (lf 114359544709146) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 1062970465587003434) (lf 4764803079)) (node (lf 11342766243) (lf 107214866743354) (lf 11342766243) (lf 11342766243)) (node (lf 44535120453701) (lf 12013649934) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639781) (lf 8707745985290935238668) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 9445732873716808532038) (lf 82814444134824463330082835)) (node (lf 1532083) (lf 125357412614240) (lf 1532083) (lf 1532083)) (node (lf 14295916691) (lf 1112511166905303108) (lf 14295916691) (lf 14295916691)) (node (lf 8389566517) (lf 9445615749340171108366) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094446217) (lf 1026904287253135384) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416524441) (lf 9298059818845317169180) (lf 12416524441) (lf 12416524441)) (node (lf 6241869851) (lf 7305541231908302716936) (lf 6241869851) (lf 6241869851)) (node (lf 139105067049149) (lf 114359142055956) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12819095707) (lf 107213658783784) (lf 12819095707) (lf 12819095707)) (node (lf 4228243487) (lf 7379535397975390371892) (lf 4228243487) (lf 4228243487)) (node (lf 15772459235) (lf 7674737322161552801800) (lf 15772459235) (lf 15772459235)) (node (lf 3195139) (lf 9445795899922336022554) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548899) (lf 3260685) (lf 8707755005684329529380) (lf 548899)) (node (lf 2617548835) (lf 125355869429860) (lf 2617548835) (lf 2617548835)) (node (lf 12953559225) (lf 806221308240166920) (lf 12953559225) (lf 12953559225)) (node (lf 134706081079493) (lf 129751499767816) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 9740205152083657170948) (lf 3522881) (lf 8707854098070271393852) (lf 9740205152083657170948)) (node (lf 92919873962120) (lf 1116998270033264704) (lf 92919873962120) (lf 92919873962120)) (node (lf 12175328519692063621130) (lf 1153019920830693396) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1144045712696983726) (lf 9445732841830971326476) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840616371454885892) (lf 3391859) (lf 9445795929609149972560) (lf 83418980840616371454885892)) (node (lf 9002857885867424759972) (lf 1135043458626453624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1112511167710609488) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089207) (lf 140747018862606) (lf 2089207) (lf 2089207))) (node (node (lf 1286173) (lf 963877533110681628) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078618) (lf 783720904437121064) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861204) (lf 7231790284410349322248) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138711701987074490430) (lf 90170288537626) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1597603) (lf 3424537) (lf 129753378816036) (lf 1597603)) (node (lf 10773348927598900822020) (lf 1144021519413788718) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953868501719538221060) (lf 990866690986631176) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 127008828350631) (lf 8117234002149041668108) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 147336437276682) (lf 3293515) (lf 8781587035567761784900) (lf 147336437276682)) (node (lf 1062952877763625100) (lf 1117002671837872200) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6375989319) (lf 891811143516471332) (lf 6375989319) (lf 6375989319)) (node (lf 958563) (lf 84671925010446) (lf 958563) (lf 958563))) (node (node (lf 1677910023) (lf 3391869) (lf 1677910023) (lf 1677910023)) (node (lf 1564851) (lf 774711505353768988) (lf 1564851) (lf 1564851)) (node (lf 14967038163) (lf 14764925020) (lf 14967038163) (lf 14967038163)) (node (lf 8523833403) (lf 8191093040436098662420) (lf 8523833403) (lf 8523833403))) (node (node (lf 86322065875085) (lf 878304192522305566) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557187765) (lf 900812290893873192) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332689936415) (lf 8707556831907562078216) (lf 53332689936415) (lf 53332689936415)) (node (lf 70927023841377) (lf 107762474844186) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221568645) (lf 3457315) (lf 1153029265336860714) (lf 13221568645)) (node (lf 125906229436549) (lf 1135006071473012788) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 135799081615372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255266859) (lf 990868890009813004) (lf 8255266859) (lf 8255266859))) (node (node (lf 1171597) (lf 3178845) (lf 8191291226307494019142) (lf 1171597)) (node (lf 1071961176664227982) (lf 117657073090646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125265038) (lf 135805524607018) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056403) (lf 1071934784022069262) (lf 2056403) (lf 2056403))) (node (node (lf 1261038683667218452) (lf 810731505138958360) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543129) (lf 6862999529118679597084) (lf 4362543129) (lf 4362543129)) (node (lf 16711852185) (lf 15972884590) (lf 16711852185) (lf 16711852185)) (node (lf 68727329235005) (lf 7674728321559367811092) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414155484147122316) (lf 1144021518340046878) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9298023808194401697964) (lf 1135009372222488634) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 70925010329681) (lf 1152996279987814408) (lf 70925010329681) (lf 70925010329681)) (node (lf 8657838145) (lf 8191345245313766752282) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 15838576682) (lf 9597689991)) (node (lf 15503515811) (lf 1116994971498381370) (lf 15503515811) (lf 15503515811)) (node (lf 1477224663142154248) (lf 1153057303823384590) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 130307833233580) (lf 8191246158425383026700) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10403111059) (lf 3457381) (lf 8781713137456840015942) (lf 10403111059)) (node (lf 31339638464533) (lf 136352529055840) (lf 31339638464533) (lf 31339638464533)) (node (lf 8043744303020015894674) (lf 1062957276212330564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 108861181181966) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253513) (lf 1134990678310223896) (lf 1253513) (lf 1253513)) (node (lf 1531963) (lf 9371909845535072895004) (lf 1531963) (lf 1531963)) (node (lf 14967087323) (lf 76974940848136) (lf 14967087323) (lf 14967087323)) (node (lf 141304224653533) (lf 8191345242015231868948) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14966579343) (lf 1116999921246863400) (lf 14966579343) (lf 14966579343)) (node (lf 12953575599) (lf 9298059832039456702516) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 8707754990291166740488) (lf 15772442787) (lf 15772442787)) (node (lf 3293443) (lf 999889283538305060) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 114360215797796) (lf 1204357)) (node (lf 87650737709102135901454371) (lf 138550008963196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1153027620231151800) (lf 806229004821676040) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008066820260036) (lf 9445795890026731372552) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 13490266249) (lf 3227973) (lf 9445732868219250393148) (lf 13490266249)) (node (lf 10994520702000933650442) (lf 1144019867797536832) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695883) (lf 846761396367941658) (lf 1695883) (lf 1695883)) (node (lf 9372022478413690945710) (lf 7305577264003856629774) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136283283) (lf 3539315) (lf 129757136912476) (lf 117110136283283)) (node (lf 466995) (lf 774704908015468568) (lf 466995) (lf 466995)) (node (lf 16443416773) (lf 16577593424) (lf 16443416773) (lf 16443416773)) (node (lf 1693423836756623476) (lf 7231817312605183361044) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 33537051025421) (lf 1026927927893983260) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 1026915284315570216) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 8191020976244990836744) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358887647) (lf 936833390257455130) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1409359877) (lf 3195163) (lf 9445795905419894161444) (lf 1409359877)) (node (lf 125905424130211) (lf 900818890849321012) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377215173) (lf 16577003528) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108012517094375590) (lf 6936669403027247153164) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 774704907278172292) (lf 3244369) (lf 8707854102468317904964) (lf 774704907278172292)) (node (lf 7449468971) (lf 1144024269602144328) (lf 7449468971) (lf 7449468971)) (node (lf 6375989263) (lf 11006271524) (lf 6375989263) (lf 6375989263)) (node (lf 1007699) (lf 738668407033200654) (lf 1007699) (lf 1007699))) (node (node (lf 10671562903) (lf 3359103) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 7822176177757792567324) (lf 1564823) (lf 1564823)) (node (lf 14430036119) (lf 14898937907) (lf 14430036119) (lf 14430036119)) (node (lf 16980599003) (lf 9445471637450629873684) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 954870333990141982) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916399599773) (lf 9298113868637915480104) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664186958) (lf 7674584199774221926408) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8658083937) (lf 7674737332057157451802) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 1153030364848504874) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 864793392365174842) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007083520135) (lf 936847138179645452) (lf 127007083520135) (lf 127007083520135)) (node (lf 16846266603) (lf 7305757406889440149516) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155209) (lf 3162463) (lf 9445669823322025230406) (lf 1155209)) (node (lf 532521) (lf 1035945571368353878) (lf 532521) (lf 532521)) (node (lf 1513262256791076936) (lf 1112496872717058108) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9224480056518695862450) (lf 103363622961166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 878307490654584856) (lf 10268893333) (lf 10268893333)) (node (lf 8120639513) (lf 9150395794262824747036) (lf 8120639513) (lf 8120639513)) (node (lf 136353804877976) (lf 17180917879) (lf 136353804877976) (lf 136353804877976)) (node (lf 114852675792889672658288700) (lf 8781532965983954173972) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882915343) (lf 878300894658461736) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808193998979228) (lf 954873083708735560) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1585337444088905808) (lf 8781496930589865377800) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 141304224751809) (lf 9445723842328297963546) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10134610055) (lf 3522871) (lf 1153052355081388074) (lf 10134610055)) (node (lf 8486285992611741450374) (lf 900825487919087680) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512009) (lf 891811142442729492) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 9445624755439914237964) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3424615) (lf 120960238452816) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 139651063988320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 46734814781461) (lf 1153057307447263300) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 114358739402766) (lf 16980549861) (lf 16980549861))) (node (node (lf 85231410240267290920763402) (lf 878294296783290396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 1144000075715575836) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070931) (lf 6936615357632695353352) (lf 14967070931) (lf 14967070931)) (node (lf 139104664527037) (lf 122055723565076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 122608365592719) (lf 95669055479854) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 1135009369001033786) (lf 12819325087) (lf 12819325087)) (node (lf 55531981545509) (lf 8191291192222633558024) (lf 55531981545509) (lf 55531981545509)) (node (lf 3514795) (lf 7231970443788607258660) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 107763145932836) (lf 286725)) (node (lf 12953313433) (lf 107214867365946) (lf 12953313433) (lf 12953313433)) (node (lf 1581121) (lf 1144019866924875840) (lf 1581121) (lf 1581121)) (node (lf 13134604257418382426148) (lf 120955406614536) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7305658333200028598407) (lf 3178813) (lf 8117459208518689669180) (lf 7305658333200028598407)) (node (lf 2751766537) (lf 963877535526600768) (lf 2751766537) (lf 2751766537)) (node (lf 936859236700815496) (lf 999897533499818004) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438291503) (lf 8781587004781436207116) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004497941) (lf 3244397) (lf 8707863116264642429008) (lf 29139004497941)) (node (lf 101716973625493) (lf 1135032463510175844) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308438262509879316) (lf 13288529990) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443416757) (lf 8707854072781503954958) (lf 16443416757) (lf 16443416757))) (node (node (lf 120407060603027) (lf 837755301926486044) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559963) (lf 7379454321087469649950) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224371956933029675162) (lf 8707502788712033533960) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 140747421515796) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335431) (lf 3391763) (lf 120957285662756) (lf 1335431)) (node (lf 1351717) (lf 900827139535339566) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 882803942382665736) (lf 1614019) (lf 1614019)) (node (lf 1099008066820014244) (lf 78074720927756) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 352267) (lf 3211591) (lf 108864805060676) (lf 352267)) (node (lf 130304812884133) (lf 109960491696200) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925259) (lf 10335182874) (lf 1925259) (lf 1925259)) (node (lf 909393) (lf 8707529813608332689422) (lf 909393) (lf 909393))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 130856782774366) (lf 7822122132367603810436)) (node (lf 417815) (lf 9298023787849274884120) (lf 417815) (lf 417815)) (node (lf 134705007206549) (lf 1071971067906097203) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114361) (lf 9445426601454356086804) (lf 16712114361) (lf 16712114361))) (node (node (lf 51131384569877) (lf 1144021518205829148) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311925) (lf 783718700582027304) (lf 68723839311925) (lf 68723839311925)) (node (lf 138553297944732) (lf 693629112224530440) (lf 138553297944732) (lf 138553297944732)) (node (lf 140203773386943) (lf 7231970438291049119770) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630618117) (lf 3440925) (lf 891820483057057834) (lf 4630618117)) (node (lf 95119098552453) (lf 98965375418420) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 1153019920025387016) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742819) (lf 8191048000041778364428) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961593105863866925062) (lf 3473749) (lf 9445732872617296904260) (lf 9961593105863866925062)) (node (lf 131403384938639) (lf 1026937272601968724) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448463) (lf 114354578415658) (lf 14027448463) (lf 14027448463)) (node (lf 2007267) (lf 8781388847497343172622) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 3539327) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 810742501396086812) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868629) (lf 1153057309192093790) (lf 16711868629) (lf 16711868629)) (node (lf 16846250171) (lf 1062930883167993876) (lf 16846250171) (lf 16846250171))) (node (node (lf 12684861581) (lf 1026927928028200990) (lf 12684861581) (lf 12684861581)) (node (lf 106115557073053) (lf 864790096044884020) (lf 106115557073053) (lf 106115557073053)) (node (lf 1144036915530088654) (lf 882780298319052808) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70926889590849) (lf 9445624763136495632410) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1071971067906097194) (lf 1006706695)) (node (lf 6912548903) (lf 963872584167505978) (lf 6912548903) (lf 6912548903)) (node (lf 8486466154191170060422) (lf 16577036300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478821) (lf 7674728317161321299980) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1812111379) (lf 3440993) (lf 122059079008326) (lf 1812111379)) (node (lf 417827) (lf 1144031962425442390) (lf 417827) (lf 417827)) (node (lf 102157552558725185994768402) (lf 1112497972765573188) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131061) (lf 107761669537806) (lf 8121131061) (lf 8121131061))) (node (node (lf 10268876937) (lf 963853892469833752) (lf 10268876937) (lf 10268876937)) (node (lf 12953526441) (lf 7379562406379015110684) (lf 12953526441) (lf 12953526441)) (node (lf 6376104027) (lf 630578717441228808) (lf 6376104027) (lf 6376104027)) (node (lf 141304224768189) (lf 9445624759837960749076) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10551960982613777367054) (lf 954870334661230632) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523358271) (lf 136350985551968) (lf 8523358271) (lf 8523358271)) (node (lf 7181492323) (lf 107761266884616) (lf 7181492323) (lf 7181492323)) (node (lf 141304291852480) (lf 130852219371546) (lf 141304291852480) (lf 141304291852480))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 7674737337554715590692) (lf 548871)) (node (lf 1581209) (lf 116561320181844) (lf 1581209) (lf 1581209)) (node (lf 12953575613) (lf 1135032458745249888) (lf 12953575613) (lf 12953575613)) (node (lf 130307497681093) (lf 122054918258696) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 9740205143286557491204) (lf 3375425) (lf 9445624781828193304636) (lf 9740205143286557491204)) (node (lf 101716168319113) (lf 1026927930309902400) (lf 101716168319113) (lf 101716168319113)) (node (lf 745539) (lf 16577101844) (lf 745539) (lf 745539)) (node (lf 140203773452463) (lf 8781641047976964751372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 3457393) (lf 130855843250256) (lf 46732801187861)) (node (lf 134702859460757) (lf 1135033563021803622) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295916741) (lf 990906273405468723) (lf 14295916741) (lf 14295916741)) (node (lf 974951) (lf 9445732842930482954254) (lf 974951) (lf 974951))) (node (node (lf 8043618172539944263818) (lf 900805696709787676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126004373065261234) (lf 94568603975710) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555767837) (lf 6051198663690790535176) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023726687) (lf 7231862351899992031258) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1597579) (lf 3277077) (lf 122056797306916) (lf 1597579)) (node (lf 10773132748219717271556) (lf 1026927929101942830) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1613893) (lf 936847137911209992) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 7231790286609372577804) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155085) (lf 3162443) (lf 8191291225207982391364) (lf 1155085)) (node (lf 129754989961380) (lf 1035937874786959432) (lf 129754989961380) (lf 129754989961380)) (node (lf 6376005711) (lf 1153006175592538138) (lf 6376005711) (lf 6376005711)) (node (lf 1056849) (lf 6936669404126758780942) (lf 1056849) (lf 1056849))) (node (node (lf 7822230220957885309060) (lf 3187075) (lf 140753461313646) (lf 7822230220957885309060)) (node (lf 1515687) (lf 7895918118056491204636) (lf 1515687) (lf 1515687)) (node (lf 52232641470535) (lf 1153035865829670992) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523849851) (lf 7305649324896429572116) (lf 8523849851) (lf 8523849851))) (node (node (lf 10537361549) (lf 810734803673841694) (lf 10537361549) (lf 10537361549)) (node (lf 11658900736126696767516) (lf 7379562412976084877352) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 53332690034775) (lf 8117261021547782684680) (lf 53332690034775) (lf 53332690034775)) (node (lf 9408965512754617893054) (lf 8781496940485470027802) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 13153894442) (lf 9463472261)) (node (lf 99517413499013) (lf 1035935128759353396) (lf 99517413499013) (lf 99517413499013)) (node (lf 47833655336967) (lf 806229005090111500) (lf 47833655336967) (lf 47833655336967)) (node (lf 8255299691) (lf 7674584201973245181964) (lf 8255299691) (lf 8255299691))) (node (node (lf 13892837519) (lf 3424599) (lf 8781713136357328388164) (lf 13892837519)) (node (lf 130853629116558) (lf 1117009268907638868) (lf 130853629116558) (lf 130853629116558)) (node (lf 16040845519) (lf 417834) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 990869989521440782) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 94568201674776) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639449) (lf 94568469757980) (lf 3825639449) (lf 3825639449)) (node (lf 16711868569) (lf 16577822828) (lf 16711868569) (lf 16711868569)) (node (lf 68727731888189) (lf 8117414150532183326740) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 121506572181645) (lf 1116999920575774750) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100905971869) (lf 864793394579767354) (lf 139100905971869) (lf 139100905971869)) (node (lf 1144036915261587614) (lf 9127149576) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 8658034785) (lf 8707800036183045177370) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617368583) (lf 3424565) (lf 1071977664975962154) (lf 2617368583)) (node (lf 11745435815) (lf 1026922978950807610) (lf 11745435815) (lf 11745435815)) (node (lf 40136939708425) (lf 9530433550) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 9445615748240659480588) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10134659219) (lf 3539297) (lf 129755660517446) (lf 10134659219)) (node (lf 1466531) (lf 126453166162016) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 13153894451) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 7674737325460087685134) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268876937) (lf 1026927927625547800) (lf 10268876937) (lf 10268876937)) (node (lf 16711622825) (lf 954848889352650780) (lf 16711622825) (lf 16711622825)) (node (lf 8255168603) (lf 7674476113383164837896) (lf 8255168603) (lf 8255168603)) (node (lf 141304224719085) (lf 8707800032884510294036) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14966579355) (lf 1026913083346157608) (lf 14966579355) (lf 14966579355)) (node (lf 8523341871) (lf 837768493180338228) (lf 8523341871) (lf 8523341871)) (node (lf 15369789603) (lf 8117459179931387346952) (lf 15369789603) (lf 15369789603)) (node (lf 3227907) (lf 882795691481841700) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 9445624768634053771300) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 125357413204068) (lf 2885984291) (lf 2885984291)) (node (lf 141300197728441) (lf 806225706286743560) (lf 141300197728441) (lf 141300197728441)) (node (lf 134706081079461) (lf 130851011411976) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 13490004103) (lf 3547567) (lf 8781641074365243818044) (lf 13490004103)) (node (lf 101166412513416) (lf 1116999922857476160) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695939) (lf 1153057304226037780) (lf 1695939) (lf 1695939)) (node (lf 1076488969238724782) (lf 129751768203276) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 99516071190675) (lf 3424627) (lf 9445804936808404729936) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 1144050654123114616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832804037) (lf 13959299123) (lf 14832804037) (lf 14832804037)) (node (lf 2023655) (lf 9445804900524521013262) (lf 2023655) (lf 2023655))) (node (node (lf 15944730714125) (lf 85771235885084) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 837764099965665320) (lf 1548349) (lf 1548349)) (node (lf 12839366271999406669852) (lf 7305577260705321746440) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304358985967) (lf 9445471640749164757018) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 130852890460196) (lf 7158066364012550996100)) (node (lf 10773348927599102173188) (lf 878304193998700596) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11953940559313576148996) (lf 990890333439754248) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206980094170578948) (lf 3342667) (lf 9445669822222513602628) (lf 1206980094170578948)) (node (lf 1062952877763625100) (lf 1135017066589290568) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 936838887815667748) (lf 7449731143) (lf 7449731143)) (node (lf 958547) (lf 8707556835206096961550) (lf 958547) (lf 958547))) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 6862945485923151052828) (lf 1466535) (lf 1466535)) (node (lf 14430134471) (lf 16577691740) (lf 14430134471) (lf 14430134471)) (node (lf 8255266875) (lf 90169885884436) (lf 8255266875) (lf 8255266875))) (node (node (lf 103914386186389) (lf 878307491057238046) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187757) (lf 9150485872852442087464) (lf 106115557187757) (lf 106115557187757)) (node (lf 69825498701855) (lf 8781343808202534502408) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841345) (lf 8707745992987516633114) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 936857579513495594) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 1135014320561684532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 846775145632071692) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133265261609002) (lf 9395585036) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14026924173) (lf 3195229) (lf 114362497499206) (lf 14026924173)) (node (lf 4362461225) (lf 117660831187030) (lf 4362461225) (lf 4362461225)) (node (lf 1712209) (lf 130849870561322) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 1152999578522697742) (lf 2056371) (lf 2056371))) (node (node (lf 10330428896601853558792) (lf 878300893584719896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120705081) (lf 7084360458003596869660) (lf 8120705081) (lf 8120705081)) (node (lf 16711753881) (lf 16577839214) (lf 16711753881) (lf 16711753881)) (node (lf 68726792364093) (lf 8117450179329202356244) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1302559) (lf 107213927809064) (lf 1302559) (lf 1302559)) (node (lf 9298023808194401697948) (lf 900825490133680192) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010313297) (lf 7231970428395444469768) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002361) (lf 120956614574106) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 15972810794) (lf 10134560903)) (node (lf 11745419399) (lf 1135014320964337722) (lf 11745419399) (lf 11745419399)) (node (lf 13490512069) (lf 81367283351572) (lf 13490512069) (lf 13490512069)) (node (lf 138554371817644) (lf 108861046964236) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 14161207443) (lf 3506533) (lf 9445795924111591833670) (lf 14161207443)) (node (lf 33538661720085) (lf 138547794247776) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 1071964475467087940) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 9445624756539425865742) (lf 16712114405) (lf 16712114405))) (node (node (lf 1515673) (lf 1135014318682636312) (lf 1515673) (lf 1515673)) (node (lf 34638710399003) (lf 1026906483659112476) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832853203) (lf 9445363544462503018504) (lf 14832853203) (lf 14832853203)) (node (lf 141304224653501) (lf 120956211920916) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14966841503) (lf 1134999474403246120) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 1135006070466150452) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 8781541966586139164680) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3318163) (lf 11006197796) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 8707800041680603316260) (lf 1335429)) (node (lf 11208532131) (lf 138551552737404) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 738665109102297096) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260004) (lf 9445804897225986129928) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7379454317793297612932) (lf 3260741) (lf 129754989428796) (lf 7379454317793297612932)) (node (lf 10994736874783047434250) (lf 1144021520621748288) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794243) (lf 936833390257528858) (lf 1794243) (lf 1794243)) (node (lf 7449976913) (lf 7674512145478718750734) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516339658901) (lf 3252619) (lf 130856648556636) (lf 99516339658901)) (node (lf 516153) (lf 774711505085333528) (lf 516153) (lf 516153)) (node (lf 14295802005) (lf 1062963868517138483) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710259515448) (lf 7674539170375017906196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51129237069837) (lf 1035935127148740636) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 1144008874627416104) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053766869) (lf 81372987424776) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304358887615) (lf 990876586591207450) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 9445804912619148918820) (lf 2483101701)) (node (lf 99517413499043) (lf 900827139937992756) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182341) (lf 1062924286098300936) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720617126) (lf 7231817308207136849932) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1171471) (lf 3260753) (lf 9445723865418042146884) (lf 1171471)) (node (lf 3154436111) (lf 963886877818667092) (lf 3154436111) (lf 3154436111)) (node (lf 7449731087) (lf 12013830180) (lf 7449731087) (lf 7449731087)) (node (lf 1007667) (lf 7674584203072756809742) (lf 1007667) (lf 1007667))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 7895963154052764991516) (lf 2023615) (lf 2023615)) (node (lf 122609976631495) (lf 14899634270) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980598971) (lf 882786895388819476) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730843) (lf 963877533244899358) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021037) (lf 1026913080728879144) (lf 139100906021037) (lf 139100906021037)) (node (lf 105784551419033653416149022) (lf 90169080578056) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8658083905) (lf 8117459189826991996954) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 990906273405468714) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 878307492936286266) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023109831) (lf 999897532962947084) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943843) (lf 8117414146134136815628) (lf 16040943843) (lf 16040943843))) (node (node (lf 1712269) (lf 3277151) (lf 8191345269503022563398) (lf 1712269)) (node (lf 167130062766120) (lf 1035945575126450262) (lf 167130062766120) (lf 167130062766120)) (node (lf 14027448521) (lf 990895278289027123) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 8781496933888400261134) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 900803497686532120) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 9297969746852769595420) (lf 12953526453) (lf 12953526453)) (node (lf 1117010369560772760) (lf 17181892736) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 114852675792889672121417788) (lf 9445615752638705991700) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882882575) (lf 878304193193394216) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564735) (lf 109962706288712) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7305793433487435923464) (lf 1859683) (lf 1859683)) (node (lf 141304291885304) (lf 122056126218266) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 7305793462074738245692) (lf 11208351879)) (node (lf 1384489) (lf 900827140743299136) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 936830091722645524) (lf 14027399365) (lf 14027399365)) (node (lf 7449960551) (lf 8117504218126684389388) (lf 7449960551) (lf 7449960551))) (node (node (lf 29138736029715) (lf 3457383) (lf 8707854109065387671632) (lf 29138736029715)) (node (lf 93091568007182266614972436) (lf 1035953271707844708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 64327672045637) (lf 936857586157355078) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549845) (lf 8707800029585975410702) (lf 16980549845) (lf 16980549845))) (node (node (lf 85232590831888008332066826) (lf 94568470110236) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 67624193450027) (lf 9298185919634883772444) (lf 67624193450027) (lf 67624193450027)) (node (lf 16846151899) (lf 7231763262812585050120) (lf 16846151899) (lf 16846151899)) (node (lf 139104664395965) (lf 8707863083279293595668) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140077751713934) (lf 107214062059566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 900825485033406528) (lf 17114325179) (lf 17114325179)) (node (lf 64328745918533) (lf 114358336749576) (lf 64328745918533) (lf 64328745918533)) (node (lf 3547567) (lf 103365099356196) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3211529) (lf 8707745998485074772004) (lf 90119)) (node (lf 1581215) (lf 105564660129856) (lf 1581215) (lf 1581215)) (node (lf 4362592317) (lf 9372062987713613070400) (lf 4362592317) (lf 4362592317)) (node (lf 13134568224772871192612) (lf 8707854069482969071624) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1122313) (lf 3277117) (lf 108864268189756) (lf 1122313)) (node (lf 31338833158153) (lf 105562445185088) (lf 31338833158153) (lf 31338833158153)) (node (lf 745551) (lf 9932529684) (lf 745551) (lf 745551)) (node (lf 110621361574202983892762670) (lf 9445669791436188024844) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46731190542357) (lf 3309933) (lf 8781650092559614853200) (lf 46731190542357)) (node (lf 134702591025301) (lf 1144039659006836836) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 16577511494) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9298276040562678857908) (lf 9445723835731228196878) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120409073901723) (lf 878304192388087836) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 783720903766032414) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 8781289765007005958152) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 8781713109969049321492) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597575) (lf 3490067) (lf 8707854084876131860516) (lf 1597575)) (node (lf 29139809902627) (lf 954870335063883822) (lf 29139809902627) (lf 29139809902627)) (node (lf 1630403) (lf 1112496869227397128) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 9445372553860781031436) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3227975) (lf 8707755023276515573828) (lf 1155211)) (node (lf 130303739076749) (lf 109964249792584) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173398139018) (lf 12013748250) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 8657936465) (lf 8781316789903305113614) (lf 8657936465) (lf 8657936465))) (node (node (lf 7822230220957885309074) (lf 3473785) (lf 140752387571806) (lf 7822230220957885309074)) (node (lf 93696104730989123072213014) (lf 6198817663272125448220) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 134704470204565) (lf 1071971072536854608) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249018041) (lf 738671705568083988) (lf 17249018041) (lf 17249018041))) (node (node (lf 51131384569869) (lf 878294296917508126) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 7379508369780556333096) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135028616763703452) (lf 7231817306008113594376) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445881521099734106334) (lf 7305757414586021543962) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483200005) (lf 3359007) (lf 936856480001851434) (lf 2483200005)) (node (lf 125905692598437) (lf 107214464090164) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 1153057303420731400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8255283307) (lf 84671790792716) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105864873598986) (lf 3490133) (lf 129755526299716) (lf 9961593105864873598986)) (node (lf 131404458745999) (lf 1026937276360065108) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972615) (lf 114361222430762) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 9445471634152094990350) (lf 2007251) (lf 2007251))) (node (node (lf 14429642887) (lf 702645114081869848) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 837764099160358940) (lf 1515577) (lf 1515577)) (node (lf 14430150809) (lf 15838576691) (lf 14430150809) (lf 14430150809)) (node (lf 16846119099) (lf 1071938082556952596) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832345229) (lf 1035914785042776094) (lf 14832345229) (lf 14832345229)) (node (lf 139101174472877) (lf 900818893063913524) (lf 139101174472877) (lf 139101174472877)) (node (lf 1004422578034032798) (lf 936823494652805128) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 8658067553) (lf 8117504225823265783834) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1543577607) (lf 3309873) (lf 1153035862406725674) (lf 1543577607)) (node (lf 6912532515) (lf 963877535123947578) (lf 6912532515) (lf 6912532515)) (node (lf 8486466157489704943750) (lf 936847138313863182) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 8117450174931155845132) (lf 8389501029) (lf 8389501029))) (node (node (lf 5570207763) (lf 3473761) (lf 8707863110767084290118) (lf 5570207763)) (node (lf 417811) (lf 1144031966183538774) (lf 417811) (lf 417811)) (node (lf 14430150867) (lf 936856486645727300) (lf 14430150867) (lf 14430150867)) (node (lf 8389566565) (lf 8707745986390446866446) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393365) (lf 83572212629528) (lf 12416393365) (lf 12416393365)) (node (lf 12953526425) (lf 9298023790048298139676) (lf 12953526425) (lf 12953526425)) (node (lf 6241869907) (lf 6936606350433440595976) (lf 6241869907) (lf 6241869907)) (node (lf 139105067180253) (lf 8117504222524730900500) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10671579287) (lf 963877533915988008) (lf 10671579287) (lf 10671579287)) (node (lf 4228341791) (lf 139649520484448) (lf 4228341791) (lf 4228341791)) (node (lf 7181459491) (lf 8707745983091911983112) (lf 7181459491) (lf 7181459491)) (node (lf 141304157634752) (lf 140747824168986) (lf 141304157634752) (lf 141304157634752))))) (node (node (node (node (lf 286739) (lf 3195149) (lf 8191246171619522560036) (lf 286739)) (node (lf 105563720745112) (lf 11543863392) (lf 105563720745112) (lf 105563720745112)) (node (lf 141300197744829) (lf 1144050653250650208) (lf 141300197744829) (lf 141300197744829)) (node (lf 130307497681061) (lf 8707863076682223829000) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 9740205152082650513412) (lf 3408193) (lf 114361826410556) (lf 9740205152082650513412)) (node (lf 828755251310133384) (lf 1035933476740448320) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876611) (lf 1071938082557026324) (lf 876611) (lf 876611)) (node (lf 140203773255855) (lf 9445723834631716569100) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 140751448047696) (lf 83418980732527781374738436)) (node (lf 134702322458773) (lf 1144040762276560998) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916693) (lf 990906279244038224) (lf 14295916693) (lf 14295916693)) (node (lf 974935) (lf 129751902421006) (lf 974935) (lf 974935))) (node (node (lf 8043618171440365453450) (lf 900827138327379996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 1144008873956327454) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 666607514460258312) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138711704186634747966) (lf 7674584209669826576410) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335443) (lf 3375385) (lf 8707863092075386617892) (lf 1335443)) (node (lf 10773348927599102173218) (lf 1035935128356700206) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 55531042054213) (lf 936823497270362120) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 7305577262904345001996) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206980094170578948) (lf 3195211) (lf 114362363281476) (lf 1206980094170578948)) (node (lf 129753983254668) (lf 1035937878545055816) (lf 129753983254668) (lf 129753983254668)) (node (lf 7449747535) (lf 1153006175593095194) (lf 7449747535) (lf 7449747535)) (node (lf 1657395038999380048) (lf 7674539167076483022862) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 1677910035) (lf 3219847) (lf 9445804952201567518828) (lf 1677910035)) (node (lf 1515671) (lf 711654509474201628) (lf 1515671) (lf 1515671)) (node (lf 52232641372183) (lf 1153057308252569680) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389615723) (lf 7674584206371291693076) (lf 8389615723) (lf 8389615723))) (node (node (lf 12684861595) (lf 878300893987373086) (lf 12684861595) (lf 12684861595)) (node (lf 11658900734477227950108) (lf 864783493874843688) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 69825498701911) (lf 8191047997842755108872) (lf 69825498701911) (lf 69825498701911)) (node (lf 2105473) (lf 9445579727140221845530) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10000343173) (lf 3359011) (lf 1062957271447273514) (lf 10000343173)) (node (lf 125906229502117) (lf 1116991672963498036) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848834) (lf 806234502648332300) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960491) (lf 90169349013516) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600842271574514024582) (lf 3473751) (lf 9445795923012080205892) (lf 7600842271574514024582)) (node (lf 130854635823246) (lf 1135023663659057236) (lf 130854635823246) (lf 130854635823246)) (node (lf 14966972559) (lf 1466410) (lf 14966972559) (lf 14966972559)) (node (lf 2023603) (lf 9529802766) (lf 2023603) (lf 2023603))) (node (node (lf 31337759285257) (lf 107213927677976) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639541) (lf 1135001674567352348) (lf 8120639541) (lf 8120639541)) (node (lf 16711852233) (lf 15972810803) (lf 16711852233) (lf 16711852233)) (node (lf 70926889492573) (lf 103364025614356) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730837) (lf 1135014319085289502) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100905906333) (lf 102266124894266) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051153) (lf 1062924286098227208) (lf 53332690051153) (lf 53332690051153)) (node (lf 8658034753) (lf 8781587012478017601562) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764852231) (lf 3506485) (lf 14898937898) (lf 4764852231)) (node (lf 15503532199) (lf 1026927929907249210) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453641) (lf 16577052686) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 7674737324360576057356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403094675) (lf 3375461) (lf 130855172161606) (lf 10403094675)) (node (lf 1466515) (lf 126456924258400) (lf 1466515) (lf 1466515)) (node (lf 14430134419) (lf 13154803780) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 8117459183229922230286) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1035911486507892760) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 8412670146501176623132) (lf 16711622809) (lf 16711622809)) (node (lf 6376087579) (lf 8117197971152999383048) (lf 6376087579) (lf 6376087579)) (node (lf 141304224719069) (lf 8781587009179482718228) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10671546511) (lf 1026927928699289640) (lf 10671546511) (lf 10671546511)) (node (lf 8523341855) (lf 864790090944610356) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 8191246156226359771144) (lf 15772475619) (lf 15772475619)) (node (lf 3252619) (lf 936838887815594020) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 8117504231320823922724) (lf 1106053)) (node (lf 6644080675) (lf 136350985707640) (lf 6644080675) (lf 6644080675)) (node (lf 17248559293) (lf 666607519627640840) (lf 17248559293) (lf 17248559293)) (node (lf 130307497435301) (lf 140746616209416) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11342651529) (lf 3178821) (lf 9445723861019995635772) (lf 11342651529)) (node (lf 101166412497032) (lf 1135012668542779456) (lf 101166412497032) (lf 101166412497032)) (node (lf 1794255) (lf 738675004706947098) (lf 1794255) (lf 1794255)) (node (lf 1144045712696787118) (lf 130851279847436) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 99516339626131) (lf 3473779) (lf 122060555403356) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 1144050657881211000) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443482325) (lf 13960110160) (lf 16443482325) (lf 16443482325)) (node (lf 2023639) (lf 693635709294297108) (lf 2023639) (lf 2023639))) (node (node (lf 33537051025429) (lf 107212853477404) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738222026805) (lf 900814494748966952) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861148) (lf 7674512142180183867400) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358985951) (lf 882790193923702810) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1089541) (lf 3522841) (lf 140748495257636) (lf 1089541)) (node (lf 95119098552483) (lf 864790093830291508) (lf 95119098552483) (lf 95119098552483)) (node (lf 97926681115941660810297348) (lf 9127223304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846534) (lf 81373255860236) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11610988677) (lf 3178833) (lf 8191345268403510935620) (lf 11610988677)) (node (lf 1433647) (lf 1135017070347386952) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 936847139790258212) (lf 5302181903) (lf 5302181903)) (node (lf 958515) (lf 8781343811501069385742) (lf 958515) (lf 958515))) (node (node (lf 5838659603) (lf 3441021) (lf 5838659603) (lf 5838659603)) (node (lf 1466519) (lf 7084306414808068325404) (lf 1466519) (lf 1466519)) (node (lf 14967038151) (lf 1071977664975962163) (lf 14967038151) (lf 14967038151)) (node (lf 17114833147) (lf 8707601874500905631764) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572230805) (lf 900806796221415454) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472891) (lf 9298059825442386935848) (lf 139101174472891) (lf 139101174472891)) (node (lf 52232909938719) (lf 9445426594857286320136) (lf 52232909938719) (lf 52232909938719)) (node (lf 8658083961) (lf 8781532969282489057306) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 13288128554) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 1144013270727770164) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 891811141905858572) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 1071933684510441484) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171593) (lf 3277149) (lf 8707800060372300988486) (lf 1171593)) (node (lf 385065) (lf 1026938372113596502) (lf 385065) (lf 385065)) (node (lf 6510223439) (lf 140746078707754) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 7231970431693979353102) (lf 1859795) (lf 1859795))) (node (node (lf 1261038683667218440) (lf 837753102903230488) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825541145) (lf 7379508363183486566428) (lf 3825541145) (lf 3825541145)) (node (lf 136353804878024) (lf 17180917811) (lf 136353804878024) (lf 136353804878024)) (node (lf 114852675792889672658419804) (lf 107762072190996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 17044242358287) (lf 783718698635870248) (lf 17044242358287) (lf 17044242358287)) (node (lf 9298023808194401632412) (lf 105564659777600) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1585337444088922204) (lf 8117414143935113560072) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304359002305) (lf 8707854079378573721626) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 17180917802) (lf 11208302727)) (node (lf 15503581351) (lf 1144016569262653498) (lf 15503581351) (lf 15503581351)) (node (lf 110514274869385) (lf 98416223141908) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930598572) (lf 8707754992490189996044) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14161240211) (lf 3359079) (lf 9445804931310846591046) (lf 14161240211)) (node (lf 93089501971846011145191444) (lf 138551552344160) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 51132995625029) (lf 1112519962998456388) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114389) (lf 8117504219226196017166) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 878288799225069596) (lf 1269787) (lf 1269787)) (node (lf 33539064422427) (lf 1116978477548699676) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846135515) (lf 5460875831733246869512) (lf 16846135515) (lf 16846135515)) (node (lf 141304224522429) (lf 8707854076080038838292) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606218076303) (lf 1135014319756378152) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114341567) (lf 864793389479493690) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 9445624753240890982408) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 1062939679261016100) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 8781587017975575740452) (lf 1597573)) (node (lf 15235063971) (lf 139651064365182) (lf 15235063971) (lf 15235063971)) (node (lf 565315) (lf 74770213584904) (lf 565315) (lf 565315)) (node (lf 1062975421309026468) (lf 5460875833932270125068) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 106507) (lf 3293509) (lf 130854501072956) (lf 106507)) (node (lf 10994736881380318601226) (lf 954873081494143048) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1925315) (lf 936847139119169562) (lf 1925315) (lf 1925315)) (node (lf 909421) (lf 8117234003248553295886) (lf 909421) (lf 909421))) (node (node (lf 99516071190661) (lf 3375481) (lf 140752253354076) (lf 99516071190661)) (node (lf 466967) (lf 7379454317788934766616) (lf 466967) (lf 466967)) (node (lf 16443416725) (lf 1062963873282097232) (lf 16443416725) (lf 16443416725)) (node (lf 1693419988264583224) (lf 8117261028144852451348) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 51131384569883) (lf 1116978478823964700) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 6641611585233067819048) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053717661) (lf 8707529810309797806088) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358756543) (lf 10335109146) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 4630585349) (lf 3277083) (lf 990895278289027114) (lf 4630585349)) (node (lf 125905692565667) (lf 954862086377865268) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276696404162) (lf 1062924286836965384) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870067985174806694) (lf 7305604284502109274124) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 25840603750407) (lf 3342673) (lf 122058944790596) (lf 25840603750407)) (node (lf 4228243471) (lf 963886881576763476) (lf 4228243471) (lf 4228243471)) (node (lf 14027448519) (lf 11006828580) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 8117306060842591354894) (lf 811091) (lf 811091))) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 756690505747988508) (lf 1368215) (lf 1368215)) (node (lf 118211661586583) (lf 14899142750) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114816747) (lf 936830091722571796) (lf 17114816747) (lf 17114816747))) (node (node (lf 10537312397) (lf 86870747512862) (lf 10537312397) (lf 10537312397)) (node (lf 106115557138605) (lf 1134999473396383784) (lf 106115557138605) (lf 106115557138605)) (node (lf 105785658228184424664121374) (lf 8707601867903835865096) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023611969) (lf 108861986488346) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221798021) (lf 3195179) (lf 999913472794427434) (lf 13221798021)) (node (lf 8412526040113757855876) (lf 900822189384204346) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489772093634) (lf 9395658764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846282987) (lf 103363488743436) (lf 16846282987) (lf 16846282987))) (node (node (lf 1712265) (lf 3318163) (lf 120959567364166) (lf 1712265)) (node (lf 1466419) (lf 1117010364661170262) (lf 1466419) (lf 1466419)) (node (lf 14027440328) (lf 12616958003) (lf 14027440328) (lf 14027440328)) (node (lf 8389599349) (lf 9445579720543152078862) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893333) (lf 900827138058944536) (lf 10268893333) (lf 10268893333)) (node (lf 12416622761) (lf 7084387479601361141788) (lf 12416622761) (lf 12416622761)) (node (lf 136353804779672) (lf 5460866824533992112136) (lf 136353804779672) (lf 136353804779672)) (node (lf 114852675792886373586534460) (lf 7674737328758622568468) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52231030431759) (lf 864783496760524840) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592315) (lf 963886880033259604) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 7674728314962298044424) (lf 6913040483) (lf 6913040483)) (node (lf 1157564759124410560) (lf 8707863086577828479002) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 8117450201319434911804) (lf 13355835527)) (node (lf 22542605918217) (lf 954868683447631936) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 936847138716516372) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735143) (lf 8191291194421656813580) (lf 8523735143) (lf 8523735143))) (node (node (lf 46730922074131) (lf 3539303) (lf 8781641085360360095824) (lf 46730922074131)) (node (lf 93091568025196665124454420) (lf 1117018061242564708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51132995510293) (lf 936857582130823238) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549813) (lf 8781587005880947834894) (lf 16980549813) (lf 16980549813))) (node (node (lf 85232590957989897477251082) (lf 107213927710748) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 67623924883483) (lf 9298275991627431346204) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967070875) (lf 7674485120582419595272) (lf 14967070875) (lf 14967070875)) (node (lf 139104127525053) (lf 9445732846229017837588) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1302685) (lf 98967590363188) (lf 1302685) (lf 1302685)) (node (lf 12819226783) (lf 9298113881832055013440) (lf 12819226783) (lf 12819226783)) (node (lf 59930162274341) (lf 8707800026287440527368) (lf 59930162274341) (lf 59930162274341)) (node (lf 3358983) (lf 7674728330355460833316) (lf 3358983) (lf 3358983)))))))
set_option maxRecDepth 524288 in
private def p40162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dd24b7c52b0946126c3c585af0b8a3dea4b2c52b005a00a425184f300320bc4094832f06560ca43878a65026a1f4c56084e10de204244b286d112de29a439e91b315ea1ed457c496f8de20d2c170870f015602a41cb82fb1d463c844348801119245142d581db03fa26fa4b2c34b05c202ac1c986db14d217741cb82fb1e863c84434837f1223200448886c092a723248a24873894607242d148358f7e20c2225c36f06d20cb417882cf0a561c444ef849b005a00ac0108019013a118455688350112112c4a98a8f12c2096c4398a8a92a7022424d8021005a1184196895292c317a431d4953893600b400c84df0fa62bb46f88dfd0c7611ac2f484431bc921ce1158dbc8897112c6f8483594f61f4c55247bf926a21aa312c7430f550d1e4008873064d0b3e38882cf0e520da41a385490c490d1e38882cf0e520d1c1b7836913be008400c809d106a1c44394836306de00a400c81290f7e2914560896712c22a923dfc7110e520dbc2ac836306d20cbc19580ab0152259451b89530f7e04c452b91b51359259600c80290e221ca41b1836f02520da43e98a7f12b229ec4b0c10912c923de49e88f692af2b3c3e58a7e859f277c251802100321bcc37b86f9059e28fc5218a530a92153404e8a3b148a16844a980890b163812167c02b0df2006437a825b0dee1bcc4ef84a3005200844ab85490a9a02742d08129059e25bc4b08ac5153e08ac0448dbc92df25bc115896b16062aa4084858b011236624b7c96f10df21bc4b9496f82123cc46c6858b01122ad24abc02b0df2006437a825b0dee1bcc4ef84a3157a2b5c570822b15a61684437c58b20490d1e1b48347106b1514312ca830fa62b4a1a3c62506d20d1c53f87d3158118961b18369146e1f4c5224347805200641b1836f02520d1c56d810919150d1e1b4832d0656277c0548835068e2a0c4e3862504c628a4169868d0f7a2b921a3c9df15b60424014801906c60dbc09483690042152404e89f1003200841b78549013a277c41a8adb021200a41b18129065e0cb41958711093602ac054802d068e1b4431d918d03fa1f4c55291bf137d20d64ab802900320d8c1b78129065e0cac05580a914be07f44b7434786560ca4055839315b60424378834722ba20d43de8af8906b0b843df8a7702a60e5c41a82fb0ff621ba8aec32b06520064010836f0a9202741b187250e22277c01587ab0a661b6c2f4825b0fa60b3a56dc36f06d22ab64ac8a658fa6259a4abc02900320d8c1b7812906d20cac19480ab04ca45743128957138f0cac19480ab14ca0e4c3a1873d15ca1ed4570496f804200644b78adb138e04242a4809d155a46fe04491be94bf00a400c836306de04a40108a5f12de2b6c0848549013a25945564a5f805200641b1836f02520da41958329015609948ae8625238e255e52f8957235e1cf41c94a5f8212297a8e3c32b0652128c24d80ab14ca0e4c3a185c494bf0dbc19583290156008400c8549013a25945528a5f0f7e0e4c3a18ab8a2bb0dbc1b4802100322a0c4ac8549021202744f8ca7b12cb02246ce46258de20b841b7872506d20d1c016801907be0e5c1938873100221a417d82f9021208941158965129a25ac2a48441235e19bc31249df93be27c24fac153064e457441749e99066249444849df93d21c443e987c713be27d41b491c58de61ca2486c90f1219081610287aa8dab1b541a251c38e6e1b6a102c4a3093608142e351c18e060c5a8dfc0ab015235dc6cd81db1b1546f60b9809c859f0064016844312ce2b045748a45154a10bc11582cea3772a4c3e98af0a3731fec41a51b79622467453951b58b8607f28d9c2eb0e261d0c36d431385d20c4a18bc2e9062d46c62a285c6a35f259c4b987cb12b146b60b6809ca3571cc41c0c2e3070146a63e58b10a34f02a405391a582e603828d1c8f7127a20ba8d0c93d1191467e39b87a8859f02246dc42cd859a0ce4167482d921220b23c4c57903150c4617483108f0b1e243618784a33b0bac39e8390a3371bec3c386d10c394666175838aa32f1bf43c351958e2a09cc2f886388c3f187c3628624a327070c29185a2a3231c0430d518f86d60a528c6c53708c12416482889b923a226a8c5c365052a462619c841aa30f01642215185924a21da231c42708c50a5e58a8af10f7e2a4a149c293065a0a5a8c1c2770bd218e214ec0a505394606496885c8fdf02c440887ef113610d28bfc81322fb242446b517b883e17fc02584348feb1fd443051798cae129a8bbc165024545d644f885b91be216a8b9c57b0db545c632b867290bf24bc42f516f858203128b6d15310a945368a6885ea2d715fc253514b8086452c058c09f016145a62618694a2cf012c142846d22cb01ac04751638c9e0aec14e40c581420312465c5310d82232c8b0c9351225228e49688a2a2bf215c4978806a2bb24f4439515b90ba24b4406515980de03128abc0a5018a122414e5155901a454e496881882c305841a25151925a20e28a7c83b229b24bc40d514b846245264088859923a21628a3c58b0dd21d6a474c8eb11d145162708530a2871c541378344a2830ff43a1838ea27f1344067513d8476092c01a513b84ee18fa89cc26f0c7104f62a0813d0ac144de13784590c7544d62ef8604a26702e415a51318bbe18b2122c237048a00d238dc7090e35) (ReplayFast.packedGroup 6 0x83a549c08d103320644968804840b2a4c10291a915e12c46197832b03f92be619f833903f922d645a849295eb226445c4aed808a2b960588ae189b6205c44588be87170fec1c54adf86ee066c4c24adb816220440478809923a2022569c2c904ee1a424abc7af12ad0e0e171817907052746171838293630f7c1f289b10f962742567c88d127724f449d4acb84b60aba549c20515252b062b781db02f92af6072817c95732a6c0584ab5903622664978898956305f4556d15110192a7e54f80ae954b14642d14a9f88662a6e40b888b11412a5e453891d10392a3e26a80e09127224c44a893890db2494436487d927a21f2543c24305551c863848720950709b4164832b052129fe1ff82c894d3067478d4a5384de18ea4dfc029003226fa51bc3f314a525860848f5692af02244ab8a430b3d255e0448365146e1bec50b896112ae29a24b0c365094a126c054802d00421c4c39b83f70f56467c529869504de25848c6847b052929ce3e6899e946f28dc539808894f71ab435486a3222129ce1e38019078600ac12e836514e60a4253bc711238929ce252849b06720d04136826f0d2a467c4ab91c514d32c543dd8af094cb14dc2e34a5f82e6083a52bc50b0db5294e13682c8949f00a400c894c85a709b41694a458386168a51bc089146e290e388836d238928fe2008694946f02242cf8365146e2bc43dd8201162928de044859f06ca08044ab459f8b3e46ea514c33906560a524abc7cd12ad1ca6388836d0e51285e3888728929b05a4091420187ee106a044c08904022532507c1e3064e46144244201841a08024f4c1a71e9d21c60d28e428f970ff43e547fd8ffa21c217dc2e105f5277e38987370f4d272e49a88c2935b1f3c4c4496785d20f0c1ae86ff062921ae38a89608f9702ac1e0c2eb0e860e4a100c089040221ac4b38a0f12ae1cdc3e583c70f0a1e0c37f83c092fb04342c681791e3d25c64488923924a248a4b3c7c10f9a2bd24acc6fb0f05255e3db8af88403022410084a30b46082c2cfc7cd0f950c668dc892885670ba418c42018112146428b859f039208041598089129b1f2c435c7cd01110ace1ca80890e120f0c1e3897d13fe253408282e1069e1b9415947f981560bac4b347d18e6e1e022cfc7cd141e167c3e5c7cf150d167e05382f705620f043e08af48783029c015801906970aac337825a85ef0ba41ae831485670bec43587f912421c7a100c4a30b4a08141e28200852f1efc4904205840a2bd43e28a86840b1f0c3e88a968403283c3e18a1a8113277c10283c1149e0a5c044820915e225c410081091596167c159420195e20804159cb110f96082c549420192e207241a582e1014e167c565855b0de208044e5813102a620c43fc886b05fa08941158a1715fe19bc1594089852e277c10283c1149e0d2c251899f135a168c2d2895712e204144f482f710d61fe4418815302b204d4044895915bd27a6527810501564674539839d1e9d26b601480190a3204aa3fdc4e10ff6231c2824297852e255e102820d23750a5e10289df0782255c4cf8af10156029c0148019052e082c54987cb16221cdc4d681d30f06147c09449ad879e285a4acc54315610a5e1058296840308044ac495792e2293c1a58193020a255c17b886b0ff220c40a9813502622b7c4e5820712b30a5c201895885ef0e541a582e1014e0bdc17d822504561bac50b8aff162219bc1574957933e293c0558957074e0e748db4957933e293c05580a7005200644b88123020a38ac1e6cf19033a3d321e0c2050156029c4d6899f13d2255c0e983cd07822c4454987cb15e1255e4f48205135a267c4ab82e9094607242d086ff062a0d748dd49e9840a26b44cf81c3040a26b44cf81c1041627a24f8c6ff0f0527a65788a93052e1f2c58886ff0e6e1e0a4e3c7fd112526b64ab80290032064c4d689bf82d204924d6c19312ae128c2d1820512ae2b2c4d6858d15e126b605580a71eea3f540ca8e8a92e717a430d496f93d2055a419c9251065259e1f8838a92af08144ab4959815602a40a291b492af2bc438282e90f8e1eec8dd8b11162a0d741e18737062a14643c1495381f6054a47ec35d0835081610282cf148a1c4447e872906d21f4c51b48fd8de61f1c529486f919e200648788fc8897162c85c42cf8e221be41b18728840b00ac17880190e22112c39486f504b61bdc37989df12b208143e38ace840b277c167871108961ca436e86f50de61bdc01582f10032096c4ac8957005a111c36182050f8e2c0a102c4a30b4214ac388822b12e620042aa8ab50f662ae41fb8204900308ac1a582f100520064094886f05c21c3c09a810905fa3cc443485d11002254a4acc02d0032111c178802915822ba41158973154a1554094895912cd255e0168019088e0bc4014895715822ba41158973154a155409491af12b3042479a495792b200b400c844706961f2c4ab8b03045625bc8d78555156a25ce217900492df0b8409a810905fa20d40a94965926a20c24acc4a30b4200b400c844705e200a453f8a8715162a5c115858b200210bc53d8555025246bc0848f308897277c1a582f1059e1c3c388802900320cac1b4872506de112c2a7812912ca29fc5438959021204d44b78a9b12e61cdc3d585ab228a23264648801105e054a4b9ca7f150e128c2d08a970b16)) (q (ReplayFast.packedGroup 6 0x1faa42bc92f10ad03ae47580ea918f23ac463421b921e086a46fc90f11e5236e49a8912900724d440147ff926a1ffa460c935126522ce49a88f090ff24d443f4825927a2092038c93d00e1211e49e88469113237c44447ed923a1fb2453c91d114d139649684e490a324b442847e9925a1fa2458c92d11b51b0648d86c0915f246436048ad922a1b0243cc9170d811956481865490ef240432a44e591821392249c8b1092521d6457849290a722cc2494851915a124a193c879064d213e43b8326904f21d4193421b90a6086a412c84f0435200e428821a81d7209c07547ff904a03aa038c7ff00e11fc64018070802b1fc400a47eb8fd600523fbc7f700291fce3f980148fdb1fb400a47e98fd200528acc4b7014245628eac05308852c561f68b1494a71c54529519f8e26467a222c42508891e260558788a3071c548c1418d815606320c4c0ab0311063e055818e832302ac0c84467884e119a22fc42708bd44fe054913e819f02a406747a78e261e9a1c9c2eb07250e4617583908f5b1c4c3d647a98e261ea20c5c0ab031513ce21484f28177029c05d40f985de03e218ac2e9062918ee38a863aa2771c5489d463f8e2a18fa31bc7150c6d44e638a91388c731c5431c463d8e2a18f2232c42708c9118621384608beb10ac2fa443f884a10fa223c425088d110e212844284470bb411151378e2e44da2a0c7170a81148621285208d9f1b3c8ea515d884a45724d8c3e3136102263d78088a30f10948c3490989ea168a46ec90911b92ac604f819501ca2ac405a5239868a059c1828122a4332264403520d8af2479a290c05f0a42186422351f98992129a430c57710c14796213847522b947762638a64a3b702a48ee5161892e168a485c8df121543d62128515088d43a626785732351110602984250a2a12042204077808a17fc3f7407580ea01dc1a250e7899a15cc2e3480b9116202a844c52b0296156282cd0990ba6423a7e0c4250a2a017c220448b80d6474a12fc48b04be423a5e7c3270d82458443a425f89561aac844425784be007412b4b5186ba0d9c09148618aea1b6a245c48b10c2486443090d490f743a425984b5220d218625584ad0d56439a425c7f51081135e193889510f5122e054923d03e6034c245878521ea12ac92191db248a135c1588b4f04162f6226bc4ab0812443a245c0d303e648f42d580bd015212a43d784d723b6122c25a923b0f36473c250857f0afa0ac4913919910ba082c1068b2916a22c6c5a3813107ce1c2c425485d8fc647e43f2448b815207cc8ed84a9091648e4737920d0f36473c059857f10ba205482a8fbb05b2237c43091e489af034c0f984a909561aac26b9239239e12842bf82b120b2489c8cc8bcf1f8149163a887552225490e87e86a9220120ee497883aa48300bc094523f92461c6a42ec4a9094215fc34b8fbb056e217482a523da47a43d4255910b21ea12ac91f523d895215cc8e8923ca47f1aa48874bcf86ee2f3a87ad23f21ae1ab487a523f8d521aac86d523da47212ac91dc4b5221948e691c90d7095e43ca91cc69f0d56436291bc425088148d6403880f925e203a919c247052548c621484a6a45f109402f8442a2830bac8a0522d95122a743dc8a9491af235c484889c9fa715cc2d1484b8f26212c0f24e459fa63a240cf8e449fa7066c0d38fd2a3bb07a48ee522b8e821eaa057c039015d48a67c084ff218d489e3ce82c70d2d48968fa85a493fb275450482d513f90e3e175838ea43b1b6c907842b094d23ee49288faa3b7064c90e8e7d033e069472091db1c6148760c9819b0342069c90e522389ce1b6a489c9130d81488602a81b301de04aa90fcdab06ee371a90ecfc723b63d9a90dc02504a9212e4a188eb1095486625991029053235445c4093925e20a2048c0930002024290bc113105724744154839907224b444b48cd924a233290ac26d05950e36175838ca42715cc2d25211894e483e32f865d0db5483686b875521a1482e00b802505620962904c42500a61204221520784b60c141a250e992ca436425c90d292cb12bc25690e89187259446147d18ae647843e885caa40b00c4253520382960492900c7a50b9547fe36286d10f0d47f63cd8696a3f725dc103898aa3f31bcc3c351f78af2464a8fac73d071947ce25391f188561b6a42ec37723ca0eb442e892d110947be2e88596a3db0bc411a51eb8a4604928f4c36508354796245848923c92af62458487157911fe212847f22b9221e4848886902f222c40b51e78a2a168a46ac92f11a947961bb829ea3c715cc2e551e18ae6473a8efc6fd0f0147760778788a3b703bc2bf818aa3b300e405851d78e2e1c4c2e251d5866a1b6431c40af815e2034407892d125e20e4403817d0012023a8e9c039011d20fe484883ea3a307cc8e7c79b0b954736029809c8ecb1d943b886daa39701e423b8462a3930b2434d51c784ee0b2a8e2c1690a3a03bc02e8124a37f104420c8344a3770bbc1768034a36f0a1411651b58e461b6a8d7c7270ab5219e46f8866a35307cc2e34a9f808a2a7a8c2c029003602ea8aec05d0a4611027a6c1ef03e20d12483c2652261173646f8906888b017c22245c98b9a125c2e44f31893212842e346258e260ff431247ab8e261eaa78cc36d05292c56396870b0f621a0c3c7438b81560bac1c54af182d2) (q (ReplayFast.packedGroup 6 0x4e3629b863908cd4e2e087800901194e263a183fd0f514e1e47488aea70b0fec0c752c580924b129c1c0830c72117a9c0c5830b024dfe30686130db54df628a937b88ea48da9bcc2730be2088a9b7c053084a475491b860d25364dbc94c51f38ae6168c2d285170a161d9c98e91f2a6ef12e4428537586c20c529b9c42f15194dc616282c706894dbe2c184a6a6db129c0c7874507194dae2b985a0a6d3201c40791fca6cf0754067536592621d62120c24100694d8e2b7817ca6c3114c22a84b30a614d7e327829ca6bb01ec03e8344a6b7231c4575359a63a129a462c8df11894d5e02e93558a3a48da9a9c02504b54d46907916aa69f4534063532f884e4cba8d6c04f23594d360ae8344a697020c1a24abd957a030a9a4c0ef268f013c28c816d02494d161fd838ca68714cc27953418186455405a533f8cae45ae055916aa67b169c0c7933b87f622b299cc61723e94cde032808ca66b4c8c05a5333857208548ab437f86f60dfc5e740fd842a08b407e87eca6630a9c02b80baa65f195c8fc532d953648ea995c1db12354c869909158a65312ec0ed80c6847302ac0778123047200d2993c1230e0a0492992c0b126472a6c21a532190364c7e40780b0a63b196c98dc6590db54c6609181250e0a0c4a98bc675094e4c563a585630b314c4e0f6818aa62303940ca8906a61f095412c861506294c3622982b70c4e1a52929c64f042a494a8f6c4f5085e47b4093530b813e193c8ec881711694c2643086db0cb6129a983c64f10e94c1621284a6a60712ec8c65301a4b2206404552d989764b6297fc02f04b148be30b922ea5c30a14970848a952f125c8f3412d88a62a5c8ac4127825a006c09352fd850a4bee8ec923523a54be6005914aa5d3185430792e8a5ef1d9c36d52f583d2033a979c5810db54bc60358039101a204445188091136114c24584350866177c132862d0dda23e44598604a5df19c4918c7790ece218491886daa5db07a492a52eb80b609640178124a5d321842d285a30ece295a973c28515b54b961fc88aca5c7459c970d23523b14b7e0d184ff12394b7640d92db901e476296cc1db01854b5e8a992aca1eb017c30b90f4a5ab110c91b84a70c1a184c274857d0db54b4e1b68290a5a313fc08752cf8eda1b6a966c7730ce124b640a880d0fea454c49652cb88ee185c8ea52c98086085405a92c7a2b623c2962c4ff08654b0e95692c19036203c05952bf8fd24aea95ec74b0ce14aee40680b4a573017c30b8446a56f4a6421f52b58fce1f9439b87aca56707fc06752b187fa1d0c3d652a1a54210d2957c5e90c7121e630288df10f14ab615c9158a5574634244829ca5531f543c152a7897a0b0c8c652a58a3a111a951c74b0b31496625e9258a54317dc339529f883e01ac23687f7114210ca94ed21908654a6e32d86592533143428d86daa52f15ac0c052958aca16520b0c17102c14a4e4509291902e02d2947c8a3112d4a3629d8148a4df014c28e926ea517203c05a52898dfa1e0a943c8a3100949de93b927ea50b1fd414e528388ea461a940c79b0b8949fe072819902f9050e09f8143006949f68a980c2924b24940c7527b80b243d293cc7010a512a7e2fc8a9e8ccb19942cc5277907248ea93ac215053949ce44b856b10a145ae266916aa4e31c0430e526f890248da936c047046a044c2fb84f5088d49ae03c8034a4d314dc22f52678572499c40d80c4a4cf217c0508649057221d4009829ca4cb192410a87f71169498e90c8434a4c30d84189525f8296043a92ec46d0865496e14e886311694966032916ea4af236c47c525583564802929c2c30539494634d85c90c4e14ac22b524f8aca22d2926c21d0069492e28986daa493068c02080b4a48f0174223514583564512922c6110c321b6a921c57f122948f610491cca47713fc21c523980b648e2913c56b244b03940c048838d82220c1c0520181de062a8fec039016947d602e8523088d47862b7891aa3b7019406151d182b6059c1a251cf899211828c6c0650189458e265807f019d45160778124a26315d42bb86110db52b063248ab185720a7a54fc21b064d25963a183fd071924f61609158926b076c4838009018524ce0178122925f01944069153018924b6062800b0539249617592248fa313343e8491d813e2a7a3f7c0450fdd04f638b813c923701045584077883e01da48cc4d1244d245e26691fc922b13348e7491389a24742487c4cd2401241e0518ac092071c344834901898e463214dc0a505350a8605282a091e71c34898462d8e1a18b2219c41f08650a7e052829e91e302948b14437883e10da21cc41f087110c620f8430886b107c21a45318e1e14c238ec70f22891c26384871c8e3f1c2438f47918e161e423c9c70b0f251e3e385878e88af108422b41838146060a0bdc0a302f50606051818082ff028c0bf444f8842113a22ac42108a9114e210845282fb028c0be40c78142031a17fc2e105fd0be617082f885fb0b8417e40c181420302064c0a10191030e05080c288a3108422840b3813e02ca05ac09f016923ae0d591da915b0bac8fa487b90f612ac4b24895899a4782441c8951105213644a884c906f225441b488b924a22b2427c925109d1fc649287f08fef222c3fb48639116218a421c88b1085208e445882290eb24bc43a47eb925e) (ReplayFast.packedGroup 6 0x14aca38551780d6114aa8ac1931211544e21988d70b2554463628528a307460c21f550f8b2e4a4694888d89203109c23a8900aa1b01fca85c427120154263ba8678aa0f15cc9eb5409869a5022284c1390e3905662c586e90a1105460ac831f02a14d2e040934aaa0b0cfc14a5503926a2032a80c4bf09821502a7fc377179953f6885846b21d953ee238806509622034408915310120314061808f297604c41f5826329f30d5c4fa54f7833624d2a7ac059088d53ce03284b127d34fa4046413d827a155aa78c06b08da0232a77c069068d53b6017801d0251490602d924104b953ae2349334a9d302e415854e789c2141245ec8bd09b52b8657080b4a3f3109c8fc54e580fe132c23054e391662482902d205031d538623a843ea9bf11c426d5353802e4d4aa6ec29705f94d160c793450315536e02d812929b300bc12d54d7896e5112a6ac4b109b5476e0ed91daa9a7068405a54d18ef21dbc89554cf8efe1df430d54cd839e049aa65c6e30e1153267608ee50bfe3c3aa63c1d101755316098884ea9874914624c05f088d2f166248bc5168a0e5c5a44bc598920e641ce8bc4a94f01949f3808e98bb039402094a7030131265a38bc307462f325eccc4d18ba076c6244bc9a9862f645e4839717a5530ea618bcd073e2f12a61c39b074a2f0aa60cd1b08d6341aa5fcef303b63efaa5ec1c30a46017409554bb88e200fc04654b989620312549c06515260312a5bc1c9296b1ddc2d454b38bfe39a249ad15122a612ec49a541186b60424a0854b1850a3672945d32928f6206c001928aa95f01940378d6aa66b011499a54ad828200d2a55c47928e552a63178466a94f20fc40980b4a94b1c54389869aa9473dac2358f60a943393c2ff8e9481830194060547d9c8e51f40728e36a93f16bc38e549d9276238aa4dc4b1018d032603784b701912fe61d3839d17f152660248432a71f1b949c747fd8ffa24e2a4bcfb31dca39a485f932b1ead51f671b8e471cbe3894a3e8e90a92b011455c8432a927128424b94918e2a1c4c348548f807a5236032808ea917066c059548999c2329c6358d3d28fe3222a43c05b0245521607681228fdf107c3f75483a432459aa40cab522b151fe072947d832e51ee9949479a29e241a9dec05b024e049417493bca8ef01d404e54758a8211642b054738986137a93ed27d101951c60ea85c6a8df037c6de546d8382105c107546b901a02c2a34c0d91d81519e0ce856b02f9519606d8dbca8c7068c924917f0b2951863559032a8bf2264962545d8d5a40daa2dce4f28b3011405854578aca12b443a539b814a4e6aa2ad3911b79514e355901aa8a31514230544f9022226c21984f50b51513625891daa89701bc22954498f1a16faa23c47d20091e260d88788a88b01bc22854438afe07b42e35441a44e044c1cf8598a87f1d542cc527f8ad649faa1ec8d70b310c0e1818122a877217c14d54398c920a82a1bc6a5206950d60358450a867023c16b80c4a8632bd4219542f833a50b602280b48ccb107c02284ff034602d440688111026214444d917d0cca10e2a15c47b013a153423054298dc21c6aa13c2770c71509641b88ec8d6b04d41a68153105e20c48d087bf0a621ad417d54238afe0632a10c035237609c41a2541f8262055a39cc7390e76129aa0ec62126f701749bd541b87da1e3aa0cc2bb053d505e23584daa82b071c2d154138e662742a08c6e302a60c64384540f8f6a0f94205540d87c6102aa05c131281304240a949718f8a0d5438489710815501e32b8674a80b1cdc3d551ef8aca47ba9e0c0a103b615bc9e080c2a80715cca00c4cd094d4ffe43087670b414ff602180b0a7f7100c3d653f98c824fde3a58674a52b173c94a48cd91f6233431686bf0a614fd679885c508061ea292bd25712054e86035856527414e169c29200a347054c8d18902a7a315cc9e853f3894219ca9f8c1b10af2168a9f7c4a10b454fb602a81cd0175492e28585172639149e293924aa7d706cc90053e9904e136a0b1c17502c60d12940c4cd25014f9e93e8804a7cb06ac0f69200a63719e4339873926354c4e2bf9312a57f027c10a92bea7c71fb440853e18ee616949efc4a10ce14f7610a87eaa7b749f445b48bf904622fa932c0e50ad64992413c80b117d1ffe3f587ff104d4f663cd85c8a7af1dcc2d053d5915a0642118c21504614f4e45388baa7a3133c2e353cf8ad621d29e6c041016121968a98864a797002c9c95211884e48429e4c24f024d4f1e0328ac105721fd441080c0a78b226421953c38cae1a5a9e0c82311694efe55a8434819b125c0669200a73b1c0c9ce53bd81da0d129ddc435113e228442d880b277308c49dbc00b011d4ebe236803f275d4d9e15b9366a76b457c11853b38bee461a8bad17504614c1e25a9306a763202c047528fa51e10d29d7d1670bfe498a9d6c5e90db54eae2be857b26fd4ea602585ff08714e9e3248850a74b01bc25b80c2a74714ec2305203807e10cc901808ca74315a42b3803f08da114404681352741480e27a9202a6cb24449b253a1886610d4228845309fa177c465539f8ae60734552539d849e0c4a9cdc64910e94e663cd8690a6f714749bd5211899248429cbc2c1018d4e5615c93938c920a7299dc18f2676062a9c8c079084e11ec480516f897a45ba9c7c34f0e11)))) (q (q (ReplayFast.packedGroup 6 0xed417f874b0fc22ba45838a8b07ca22341c5893b158a1ed42a285af15ad21ce1ca83a5150e29221c5cb0705fe2a2c1f2872d076a1ebc446888f127623043da91470b6a0e541cd89c3071629b216ac2ff15160b544f642ff90e60bfc515487387e60fb6252849b01522b4c16642ff960e1cb43a583b50f5e129405383ed0ce22c5449f87bf10fe230450995a72ae60ac41e282af14da29241ca8999044a1bac3ad89d103320bfa3fcc14503f90ed61da895716061fe458387b315d11fe61da8957011202a43e58a6d0ff228dc5158b03094602ac054820b040e26644e18ae90b4a05e42c78eb105723e723fcc3b512ae2c0c3e48a8a876b128c055849b015241dc1da83950ff228ac15c8eb906ee29b43e5838b160e270c57485cb0b6a3c323fcc0a714260ed41ca82ab0056006405487f9151628dc1f988fd04b51fe61ca9595091f292454382db13d90eeeab18a6c876b1fe405580a701520eec7138eb9076a21cc4cc81c903823c1c2478ea890e702a40558eb9014e389c00c8029032656440ce8169024a146478343b5815202ac1dd8eb90ff2284c43983b5078a564c536487383aa029c0548a8b10e603848d38087128625aa439ca8b1362029c05483bb1c4e037c6c48ae9007221cc0c98af12b2121ce05380a90776389c3fc8a130032266405a83cf039207044088b031e0e3aa444d89710b1648ec57f8ac51dd6153c22143bb8ff241dc50980ab014e02a415c8a2b14ca270c473808701c21354574896f151626c443983bb1c9121ce0ed85d911c623b449d89c72b1a50344cc8349079229221ddc8e7007241dc15c8a2b14ca1fe44e1896f151626c450980ab195a32bc4398999016a0f241dd820925562924440896b04320d24a624873814e02a404380e115d2135450984a30156064c10781691e4a068c7ed85db10e6169447285530796248c57f8acba71e29224b7ca13015600ac00c80a9146e0ed410583bf13da29b44cc825b050a05e47ca48e7a0ee0ae45158a6513861fe450980ab11ce13548d3896b12862a2c1da820b077e29b44cc8a49149e05e40828f24928704c41a9896f2819239e4e180a920ee0ae451582cd0cf602ac56581db11ce27b413682c908022c1c3c9894311d217645744acb9b6e037c7e848e7942609f405482cd0cf6029c015801915d21764473890d05b61abc54586612ae62b2a532c0a914fe09b44f6820705b62a2a3fcc4a30156029c7d78e610ff207fc4cc819d032a425c5528f508ff302a476f80ab1f5e41dc15c8a2b2ac629b40538e610946126c4e1817921364b0c532908c876b0ed43fc43bb87760f3c536958b160556a609a8152ab2b0e5caca55a78f962c1cac18b03014e0ac41578395076a0ee41128a8b14920f941a486eb05f21efc447840aaae7029cab955a590b61fcaad0c0a72b420abaad1c3490815568611295a107961f545248aff0692566aad0c225160656841e48a4906921bac17c55a1880a0f5416d824313d9563e39983df0152563c3c78a2b0cf60b32acfc3550dbe0e6c39888938816224c3ac559d938e102aacdc6e505f156661ae95978dfe0c4aacac3a514da560c581559382f22662ac8c0ab014e02a475c8e27032a3aa2ac7c6830f7a1ccca0d55638156558aac6c17903b629b43e583bd160e1ed4581558b8e6227423dac7b52b131cb43c8509b9dbe076c84d558787f21a5aac2d1b9283d560e05583bd233949960239264959f2b3ca0649a983b626a2ac0d18122a20a7c14d8491001e0602abfc7090eb62304490534f897a4d3c929557d808a02c454d93a8a2934524119557b8ece54a24b8c6df12e154b62b5952d155a02caabcc7770b4947ae00c802923d555de3998790aaeb00e40329369a6d2023aab9c3bf056155a6ab4817ca55720348a988150fea4aaaab5c363062904ce099956aaae30d8c37c831290a712dc429556f8796169aab6c19b06ee221e05a83af110e204a4d6c9ad133d55ae09880e92ad3121c0614a87814e2a1aab3c4a30b455596404808aaac70fe48cc55618efe19d2aafc2b92a56031c0058179053508061b487d9040155763cf81f50b95556e41188e08193076c483914f0191212e2b583772a6a212ca0c5559aa3222daaabd2ad209d55560e89544aaa7069c0595551842a23c2aa7c77d0db555362b984c10b9503a6074813102f953be03394eeaa9701fc01a55498a7618d41a251db8976476aaa2c0572a89551e36d920f0856500aaa2c2a3017521062048840a833193ca0c55438ec61b6a07ec0a501f949a62639268905320a42cb54f9a31a098c03280c30072023409883eb29f1550624f8034a7cf4f9c046553f86de29da8cac025232a118aa9ec4b52a2d54ee03c8462aa7317a431b48418ea20eb2247c56b123500462468011091e54d41bb88412a6f1fd4150553586ee067c0c040f381e6079c0c5553386120952a98c1c1082e0f6aa97c28b043a0952a96c19d02f954ae15c80c4aa53185430786daaa4f0b8c1f384d6aa4b087491c479387de1e4aa91c3c70f095486268807f0c5e118a902c0ab0b060e1c9025519896e5462a1cc77f039219dc2d286150c1e2182986c6430c9a21e2429c06f22a6228c98680c48927028c32483770926214c41f87f50302003ca1c551f85e20dcc3a583d8aa3b00fc2388432aa37011421955199146454c03794450186) (q (ReplayFast.packedGroup 6 0x27c0588cd7102a203432787f50fd2323c14d8063056e44fa64bccb9155a325c9fe881510b62c5406b8c18997332e49fe881510b62c5406b8c3299af0b8c172804522b602c2641c4a10ced31e6234950a910f4fcc33c874b1a72335c6418aad1f3a221c63c92ed1935221e17182e1008a069c4434cd78cf21d2c17182e505c201143b986730c8202c440a87f511120a8466193cb19ad320e17182e1008a3374058881511120ebc0d0819b19064bb46514d398cf24fcc3bf8d391a1a2ab47ce8c9d25da31f269cc6790eea4fcc69c8aad1f3a55dc3568cacaaef1dd497686ad192134e633c87750efe1ab469c5573803e00cc12a55638d861b443104c8f9a6e3e7464755358e2e05141a255338eea5012a97c77f0392484aa96c6fb0c4154564e388b6a98b10d457acaf5151552a66668c68926f012c49b52bf80864afa9e0c4bb27814a7e01f929ea4ef012493b4015813e00529a7c2c3269d527e0ce952c8f8b1f14acf542b80f250aa995c56f265531760ca8c5ca8170d34a055307814a4c1a9c6c4c727192c5601e8b14912312dc4484297869e0a5aa25c56b2a6900460098010a8930124a6952df8dc21c7a412c41f25bd03ae17380ea84370b9410d480385ca2092272c2e51005108e21184e4a477012491d544580a254baa19c4b72895504e1f49576a81f1324a5453438af64d0a921c1ed2485489e0cc9226a81b133c0fd8401019d4fae1e19598a7cb016491b4faf8dea1ca2666cfaf19994236022908ca7c71fa4402808ea79710241d553b18c9e4cb29a4c57923f1456e8ad82a0a67b20543279536a65b0b8c17282a0a5cb06dc9a452ab8af206c42d252a5836215e44844f51808a0b9c1708f5128593ebe0228faf22b602c2846c0b1102a216c84645bd8aca16f211cc07908f646b4213804f015603bc01a826b047149363f6881ca47f1744a245175833a45d290bc1ab03d614241f8820ea3e31c0c30d4239809e03bc0b281ab013a048c1af823905212ab60ce942f155a45d28dbc04f02ca45128bac2e705c64a5a8afc2e705ca01149f1942c947f28fc348401585ce0b941708041034600540895157912e10d289cc5e922710c0e8e88302a28f11ec8d64f9d808a0b9c170924909fe3e7284dc05b2a65425e022932d2491423617282e1008608ca7d7c2e305ca0ae414d4f9d83463d4690b88109dbf546ca8a942c9cc3107c48e4015905a0052713c059017532be23b91d4962b0b9417091b6960f0b94170804304592c0e03594ba95ff12ac2379516870b06bc1c281eb03112bc60f6857f035e062a574c56528c5236646c881724912b5e26084de95a701e48de4acb898e129a562c8b722a622e442f82b9111b4f2ca95440ba9de22342054aa9a46a024208ac11500692a2e25685cf09b52a1e27a949494db129c532c42923e129260e680ef0af24cf49f54a37854e19da515c48709b5284e8b6823093db214c40249d180fe24024e3c4210aca12cc42849c380ba4a924d8c57f27c92666313951692e315e40d891e692df15942cc48bd8b2a12b48be88bc92d7014c23b9236928b225c4509153101650ca49fd15f045924de8ba843492570a14032803d11fb1ed404748e7a58a054a448c46d2889223e02c8515246d21fe29b855890e712ec061486d80aa02ea3dac80522a6201c42f93328eb70ae48ab46efa762228234cc56526ed1a4e1de92e48d1f131c26686368d131a6424c8692852f566c14b938e8a1303bc0c4448f884e020c92643bb834606846eb43b58a72171a1c5c6890d1e129a1c0c6ef05f50d662d8850886ab1b841ac870885ab0b5450942ff86b6532a16ac2ff072a0b5458183b50f5e0d5454587db15fe0e044a08923071627b45438aca87170d64390438181560b5458182ff072a46741dd8a6c86ab0b5458182ff072a02ac8ce8a6d072e123a17fc3b506aa1d6c54587af01520bfc53683df0716223443e893b0f6a2c1c39983810f1e19ec16682bb14551ed61aa875b15160bfc536838b1122248c3da43558eb62a2c16a8b03076a1ebc055919d14da0f7c4368b070faa1ed457f892b06aa5672436c75b151602ac16a8b03233a29b41ef83b50f5e0b6c50989ed2b1e2a1c4a28a49138e568a3dac2d516060ed43d787d515fe0d54390475b876a0b5458187d7160e1d6c53683e9077624fc43f9413040e082cac989c28eb702ac1db919c87770ed416a8b030fae2c1c3d783e90e6610443c783ed0d0628aa1c5c3df05aa2c0c1da87af08160d2452483cb14250bfe16a8b032b06284a16ac3b50f5e0b5417f8a8b0fb22bfc36f83bb071648fc49b43bb894a1d2c33880a7072a0ac4509438b85aa0ed417f8a8b0fb22bfc36f84a50e9619c457487cb14da1cc43d780a70eb6163c4cc8a13078a0ac217fc2d50f9629b43a583b50f5e12941cd83df071625ac1a9840b12e2224457f886d05fe19c4ad08a1287170b543e58a6d07be0e6c1c5897115fd0e2e574874b0946126c2a98555158a168455484df0b16136487d42ff95d20b543e58a6d07be0e6c39883b50f5e126c205888f1182451c562854f1552137c26c908e85ab0bfc54582d514560e2c1ca839b07750b5617f8a8b05aa0e2c4398a1287170ed417f874b0fc22ba45458b070e5a1ebc1c5831f06a625ac2a9854d158a2b5c8a3949f234224c21c5c38b05fe2a2ca078b068717) (ReplayFast.packedGroup 6 0x1fd444491511012226c45c84350dda2a2c88d94b7213a17dc6a48d4b1a8e2c5411280ad20e60ac4aee9163056e0b14163816300d20ea40c981a125d501a68e9809105ba002c033806906a6101c14e83270bc24dda1d4c27d05b6095c64882f12b660ea41bb8fe2abbb07540f48fe30ade0ddc0cd817eab073e74add80d71c2619ec11280450162525440688111146202444d84350dda560c87655db8d4a40e487992e31c31550e97190eca5d709f49758f80a9a35344aa155d98d5a44aaaddc0d32b7549de2b59276abaf15cc48755d586ee5062ae9c1bf0245574626781f3019d56eeadd8e80ab9f4b1446b95cd8ad613fc0cc8594ab970c1409355bb81a656eaae4c7170e261722ae3c2bb0c9e085492d55bd80fe56f29d3c0a5274d239e4b3825a91a3234441b88e6ab8b070c09255b783e656daae1c1692b8307041848126ab7f1d540cf8596960701ac58155bd8a6e07cc2e484670d1a033aaddc6ab1d292c0e01f8b03011d564e8df820e960750d42298b03026a564aadcc64b261956de3cd85370b9156d63eb919eab6707a43c455b187e6106aad7d2c51d1556b6388855eab57565c0934905886a24143344571890e15c492b845291db190c34c484d909a23b2ad3c41f11464e8442855a3805e521aad0c643096a21429dbc03f22f617fc14288a1126e202c9db48cb89fa13dc46555958a1e565269cc5191a71567e15b86889333266434855478ec61dbcaa3559d904e537aacdc5a10a8a1f72accc63508cd56560789342ab271c744378902ab230f2c0935013ab06404aac7c2852065563610f85f48637029418d558b8a664a02ac1c4ab00d6545c0479577850244d2ab7c07f0a6e119a9adc4e126b6539aa66c7a10e9152a612d802f02554f2e017825ca76303fc3f4537791be1812400c801124d4d7e18494daa26b44d447988f711dd4cf634f910c99af335c44f508dab02225a0b5c16b21190f261e4825aa65b0ba4176825aa5ff1e6c3f252f385d20bb436486d90c36096a952c28d05160d120dac1b5031d425612c825b06120ac2846c305290d3f6632492749f5b15ac0cf84929f3b1a948944cb980a20a3465c4d39861253320fdc1fb1a6f0b1c8b14b1589962c5266bc64919ad343601f82850bfe08c266fc23120c13376184908e99af1fd442d823105ae49d2666c46b1ce9332e86b846d1bfd292691081b30af24fb4ab78a489993003c0894cc58a322922661c2c703f644fa65cc30504a932c607781b5290d06362bc818c8643028c1904cada1aa11b46fe4ca583661422651c19307a9327664c85a30efa218264dcc990ede218264cc5a50b52145c4304c97815201cc02891ba8483094c1204c9180364bfa647c2e905da097260fc045033a4a4460ec56b033a165a60cc4a10ce92c5638a871700fe119a556c1e903192a6e54d819b034e3f6254dcfad033a4252498c0b5153610ca475c04503360ddc99e80b4910f4b1441c927e8b87409427f8f3483f3170c2ad415f80f607e429c80ed02be0522422c71508cd1fc610a935e8d6f542c70643ab8ce212842d04325896a50d2190c56f10a10c6e2b2864f26ed06a62b585651f9104fe2cb859b090e10bc26d413b85de0bac0c740cd827e04eca434071a952036403880cd05ce0b8c02280b1102a20343fa91510352423c65c8c9d033606042488cc4835301140588815111203340d48cdf0ee61d2c17182e1195a0ebc1d581a1081223ac64841a9808a02c44069151019a0b9c17181a919ae124466f92ab194a066c0c041a9808a02c4173880d22a2205444480cd0b0e333419286bd06421adc17182e10cc206a466183af075210243ab8931108e4aac64c818102f615bc0f241a9808a02c406681931986066c952944f01ae11c460c4071819a07243bf8887054a0e5466682e705c60b94022841f013e02c440a880d0fea45443f48063155a335c14d93b109220adc0de81a900e2060465241a985ce0b8c6928c9d227e07540c14071808a107c04f82e505ce02c440687e9064a0c6c191944f08e211ac3f88071108a20bc0ab8c1d008a02c4a2782b7083e027c17282e7101a1fa40318811105645442c382e305c2423421781110352060c2d281d5092e033a556c0450162205442d80d7162906f60de877f2549033606c82e305c2011405888151112325c0668d0d211e2ab47ce81a7193a31f41d4816903d206ac202820e819b011417280b1102a22243fa82e305c2328c55680cd19ba326c69c83a905b20a6a066cf9d008a107c04f82e505ce02c440687e900c6203c45c88150fea0b8c0f480d7183e0a6c64782b70356033260fcc75183e26c42388cca9947011420f809f05ca0b9c058880d0fd2018c8a888150fea0b8c6648cd711e20a6c2488d37056e44fc0ea81e90306328a64bc887054a325c022841f013e0b9417380b1101a1fa403188150fea216c17181e9035e035c58a829b191e0adc066c0cd019d2c566588b15183d221ea5480d9110d337666e8aad034e326a66eccdd0336328a952c5790b49456e07781b500b60c240954887910e345261bc58325e5307606b8c1c910f221c23880d7186d221e4438f518bee1fba69ccc99155a3322665ca8b19952ae655c8438998b4cb46624cb991d631f495281a11ea132b617182e10e961dcc1d783ab033610246564c8f85ce0b8c1728045083e))) (q (ReplayFast.packedGroup 6 0x114a7d49f582620fac4fa4bfd8f922ff2affc7510b3557f607795fb8356048aacfd5f506b12ca699b84b10186052c5944bc18efe19da5d7cbc10f7a2eba8a3c079228d21be313959e86b350cca6b93a522b209a4479886f06b157e61fb8696abb30bbcaec4d29808a34a2afbc1d5274957d68ac868128652f3e25f8bceabe7063c07b86daabe317bc253520780b64cb4012807b240d2f3e23c84de86f30de45e755efabde436c2368e02abdf11ac2388df6abdb345c2358d02abd7228ca1a4fc7834e066c7e355e98b0a129aaf3c31b034e4aea91cc1ab2471579623c8462abc7385caf0c46d21e1577e0f691dcab8b12ec42853758e064dd2939d273258956ee61d8c39068956ce0d0909093d327a47ba55aba14206847c253e780ca4f9aad1c7130d11563e2b28592a87f0c24a1f55498342069c7bc54b582d2070c28c95ab0ad948e60779238a87f568c84d53c58ae654629dbd1d9246a4cda9d8c4f522894c962fb9324a6ef11ac808535f8e221c4c3f251e189921f9c3f187270f3a4d2c230954908c5468e9a5950aa03b153c3f34d29897a3496161892d925a02c2686cc37032122360588815101a1fd48a9888c99bb22b44b287e2999705a44994cb1a7f6083a5c4c4f527892ca60ea820e95530ddc0cd95812575295e40788991dbd24c628b8a5691eb01142d085a509ea064c49848cf861232c22d9c19501690c861428aa927f907be1bb9580839f09b478c412f839e52d2034d3770d3e4ddcadd8045016201a406b812f064237f440a87f510b62c5403f84270152345c8868f6b02d216cc15b82c7058a41843248d0d053e0a7480d821100b600d407680ef068a3f2c1bb908f082607040f7820e8b67011405888111136132c88695bd220605a468b880d22a2205442d807f0152458c95981d503d23f2c2b785b32036016c0f78635091e118c23380e30a86060c830812706ee33722d9d3b727520a148f641ef83de07c40ea8169162a3d3491c830501c6049ca4f851921f50c869bb869f00d244349bb95bb008a02c4034812f01f6204c8be88150fea203458a84cb1a2e233c15b82c7058a058c8308649053e0dccade9103203a1aa488788f506423f2c476908f034216cc87d818d836206322d9c4ff0aca50fa190c41f06420ddc2d9908f2b9a105c87d81c9041d23d6add806901f6407488180ad1a3a23b484782b103422ca410581b1171243ec1cd84ff12dd23b620b81af041d233e03f91632ba240722b8c3df179d15b628c85a8876f0fc41db88ac825f01a486a8ccb2b7601142b680b1102220244068069119e027c20f846d275e01ac97887ef292a023414482810bfa17e40a5857101f623b425a812f203d23b64519517286a138409a8153105e20c447b91a1139618b438e88ed0a0915c62b695bb199611b43f785f90bfa0114058881110124bc41408289275e203403488cf0d3e15c480f40eb81d622ba2b8d5bb08da525427a804500d6023497888a322a201a4056809f083e3dbc4128d2109f603fc0a6810721fe08446928d290bee09f447a9065003656cc7e7837f0ae20602665c8cf00d2035c2b6869f1c01233e66595bb0ada035c03488cea12b05a40e185a9041e4fac0934ccb999647840b4867b00d204bc86a425f81da1502097d5bb008a02c44088809101a228c02d80fb015a027c20f846d00d64bc43f79495011a09f414485f709ea536c84a83090422097c3f48453025e468a986c1690a3257128f0c0d700d247846fe8f6b2b760114058881100c6009400b880901ae01a40568cad0fde52548e988250bee13d413e88f521f54786add80450162204440480d700d2478413e8dfd21aa4bc6236848aa3c3035c0348cad00d23dac8f082b72b7615b4a4a84f50fde17e42fe85f7008a332c034882509f602c44088809102a1fd405690d51a32345483090fb00d6122c3249393053e023414482810422053447a837f003656cc7e551e1ab76134403495d1019e40760ea81e91a3934869d8808c9a3b3dac88191e11f95332e06b80691bf923d612c825b05620f2c64848cf995a563c3f747fb89660c822b6c0d700d256ec6658dff21ae233c8888045096a4b8c6908d1d013e107c8ec94950ff62034408882509f6140c451889b21fa54f419284350bbe14ac986860521d2214447791050ada24423fdc045096a4b8c04f91d9292a203440888a31012226ca9e8325086a177c27086ed0c0a4c3447a95a70ff5233e86b92e3203a01ac022809f083e19ec0589495101a204427a88a31012226c245808d086a4bc413e8281029617dc37684b304be44d422a84e1026a14c446788df0c0a178c3f480ff26bd5776215821f0069576e1ad871eabb30ba4094558f8bfe406aac1c64920c11936326856d10a1550e13b863ca93b15e40c8537780d2442a9afd35f1ed901a603484710d56035c70952eb8df6188a3c8c791293a175a809c46b08e237c2034c6ab00d132460e485a880d356ec06b806920261ab47ce80452256384c81995b72b1e4ff489188151022203ca4a885b101222e427a91d301222a2c005814b223608b4178810919223e02809d5db008a19ec70980b1101a204445188091136546c21a86ed2a86404a648c1c3024d01a606b95bb2b0601a47ce43a99f0206547f140699c265764adb9123008a02c4a4a8815101a204440784f510ce) (q (ReplayFast.packedGroup 6 0x64c0e181ab069a20bc41887bf070230446988ca729de0dd494b4061ac8a00fc2388329066a0a3c26a8c89197a288c2428cbd050a0ca419a828f189a0184630895d15b601946354c4d866a0ccc0698ccf18d60b246264a23850a0ba45d382f5172e288c67082a918c132163bf8c9098f70ba417780552ba531de14a8c5498af07cc8b14c5585da0ba402d825a98a30bb41748057054e0952625c2a52ccd2f66281913494475254084832092bb02a417682ef084e552a48ecd4909aa247401b804f01ae31ac4ae8a232bda32249c88c4b1a7a13fc9958bd8989734f49958ae917b3329c6988ad3836258f2511c0b1101e22e4408889b086a17dc5118ad3104a2a2c6424ad3a92a13d43568d591477584c6984a2394462094356960527223404aa78d0894474e44b028c7a936f195ca01495d81b6318248ec91d01ae31aa48ec0db05d20bbc48e8165024606ac0e08c61008a333c6708ca705722aa248ec9811a92036c48e8c6112ba0cd41948291136e011405888150fea32f46678c89057249d441286ad0c82597a4dbc4d508d22b4caf6495d81b60bb417482a52cce09742fb8c611912425c698491d81b624746308c892ce23384a24880d22a64564681491d98960cd405e83330592036c20f833705d249ac0558a2318a211ec9c88173147607f44ae8109136e041448e8bd898a30ae463b4a23a4d611ec5114c4b817a1354af68ccf24d60ae49c880ab291130a617582ef2cd526066a496491852260405e84d501c2333c19a80bd0652312c112828f06660b246269644989f0394a254c4d80ca12c417582e905720a14a958b9317422e7c41082a910ce33841cb82dc989732f419a8329052a31324c0d649130232f4917809b1899260606d8c61066a0ca41128291185212c405e964906664ff440a880d0fea454c6258d0324d601e405582c9199e329c15c955f130211dc91e4c4ba55a333a614cc6b2c92109417682ef01522d9c01a806300fe352462596452cb64bec13e8c4d185211bc01c80b110222024b324c4d85da0ba430b825a9897312cb258c4b05da2d9c19a832905d2313c30b96569897109417682ef015200d403f806316ce0cd41998329066e034c6098c5718a211bc01e82850842029410a808f100e215c1168231189a17dc4e18c4a989b0cd41998329066e0bd462a966d189a314407293dc9fb30cd419482ed1fb159c615c8cceacdf07b40c85649ac92014cb22566d85d60bbc0f4966b835e0622b33c2eb05d21dfc0e483d8ac935924b3356698eea0aaab33c05d19115926b24805918c1598e14282bb1725592602f80370162204440496492cc659966818cbd050a122ab31c47500be00dc058881510b6598ab24c46900be00dc058881510b65924b31d663087e32f42fb82850462333ab31c01709ea1454b318ae91a61598ea858d3c95d3173c57456618c824c125b3c0a916cd513e02293350162064ca27565f8db21b246ac8d310eea558433882a50c4159761428230acb702a426a833506660ca419b95ed1a0633bc2378b672b75219643282dcaaef55dc57f565980ca54aa7ecc2e9052a0952595c0b9165532ce8a68fd8985330a41428cb2ac97592c65e5657852a096ab25c059054e592ab27c0a72c9d5956053842500b246eab29c51d27c959468aa942ca93b0bac177949cac5b0854023962cac9f0134935564d80a648dab25c2ed05d2185c12e564988de340ab23c79b0fc5591619a833306520cdcadd4ae180822b82935c2ed05de109c9355643837658f25b3c0732c652d7e5b3839f16bd5906027816d2bb158fe15480baac7b15e409d48eb808a02d4475880d001e4544a2541b581de0e1c0da563b86ee411aa73c05f26f9138e01c809f08de01ac25a842115b602c44068811101e228c40488b915fe0c9404684db0cfa04d41ab885102a6138c2d6882f234214c2947d28f2869426e30b89c2926700e4184805b00d6122c046827d029624cc84d48c5918a539a9fac4990a664fd2925c039011a48d49e643ab8ee60eac9258670ac7317dc1d5563788de42bab1ac137119503ae09b80eaa4cb02949325633884a014c8dd5631808602d2b17ca0104562852b16c2f5046558ae02180411e5545260d082f5229202d2b14d3772035589e3c585c4aa5b11ac8774c538c9e3952628cc5318a20d12666c42b093e19d4a96867294db3334740466d8ece1de43368a6cac4b1c5c2ad43cd879a066c0d38f1eaa9f15ccaa756238ee61f8ab10c191031606bc1c6554f8ee623d236ac76b2a9d1b2e36586d4ac3f0e945a7561da12e31fab0dc51101e20492150c1c10efe15b20bfc17b02fe003c24882a0a127194c4284fab9f56066c0d38fd69f573eac0ce90929dbf4f1440688971dbd47762b991dc825f146409756198af22a92b0bc4ab282d09d6a108275068958560d885a2ac271dcc1d5561189ee56e2594c065112e22848a9880b1651583e0838432ac1b067449a560b80f211ec04e87290ac1121e1bb8486a4c304ac9308124a78b13049e249f586ae01948c680c304c627d2b04c0ef0356063a243c487091206060c0800f0541581e2b98a44a52301140d392912b4d04fe2ea8751027d569e3a891ee960712ac57f8b030cfa569ab02c0450162204444d8435101e22e440688a322a65254acf94d4ac07454c451959e9a53193c6945601a3b2) (ReplayFast.packedGroup 6 0x1a9481a86ad206e495c7fe86570bd622e444c88d50cda40b4238803f086a10cca2a85f709ea40942e186710aca173c02a874b0b2e067ca1bcf9302d245122f5c5eb28b9313e9bf91868bd751842f58e4f28d211bc8088471200a11a4a1b866d205a330465e9453204a173c62754538a2a514c1d54c4f89924dec79a866d205a330465e92490aca2ba40d1881309ea45f491b8597002e1d2c23084630a7618d434ed1bf23c117aea348471200a11bc808937b1e6a11a4336902d198232f4053888f27ca461c81284f50a3614342b285cf0bd640cc94d937f0ec219d41548ff51ffa06943528595206a234c99791510b06313c7c945eb88de4044234866d205a12bc330869d0c3a40d42f485eb2a42132434a869108be3b0415b878b0a560194062955b0b7551a6336902d095e2a2c26d90250ba640dca348e4f28c2071c6608cbd07561dcc2d285a9193215b424b84a10af2306427a85150bd23cd43528f930552401401d90351fea3ff4219869506ee065caaf8896a8d300e405880390cda40b425784db0ba640dc54590251022226ca309455998232f41d585f7086a401428a94538c26183443093d6a5ab17a423148f180a6475491b87010bd61872336c8f11c9e19b481980dd28a533362f492989653035c76048f18cda40cca2988f128dd223615c888c91fb01a407048f191e219b4a29903291e347644069153095e03647608065291119b63369469199a19b63368657206a1a9480d466da03619b480288f1202211d44789011098e330465e8901084a005c01092d491e32ca47c988f1102645f44069151198232f447e846908de36f402991d524de110491b93ab0c26183479a902509ea143436d8199244e15ac2cc859506e61d2c2ea87490f2e40da47ec8f1101a23f4aa58ec091fb23c440788b9095e330465e80a9099e4c142b993ab204a136c2ea80d3206e19ccb3486708cdb406c478880d0cc219b407d9455202258a4aa58ec101ae034c6de8e4f0d4a23f2aa5c8a322a64564a1995f5056e189c81a94fb899a1a52a63c5192c0d515621384c728aa129c05480a71d82393c02288f1197632fc9c894fb1b79515620f8b291f26028c478880f1172204444d8817095e32ec65f85630ae622d481293911b7a00fca6f951d08e2175427e84f7086a53ec81b95b91d8256dc81a466da03623c4408889b1e6a19b421384c7298e129c2b985c32a3a5152a63c0a701524e44070466d809223c4408889b198232f4b1494c7258a10cc21a8ec1204a13d42fb80a9099e15cc2d0866d0ce5531e80d9011101e22e4408889b101a228c8a984af009258a4a0b94992b3e10d2594cb291d823fd44d88f3511e220348a984af2cb6393c02092ad057240444968641159533367fa88f1101a454c25780df2cb236f2594cb2901a60364155901b099e15fc05586a5206a195c8b5930519992ca67fa857f11e220543fa81af15e22ab40188373267e506481a4acb8afe02ac2138aca91e32ca472788f12bf64092594d4c7165200dc05d80db037e36f401d8f34a98f23c481295fb1c9e0aa47fe8ff51652000c00084af01a6596c760965f1f2523c6594954b200a531caa59005084a000400280a7136e3fd481a88f10fea20848b780d31d81552e02280491c9e4e7c79a54c79c9e00e4a244b29acae406c59490250162393c0e392130ee65172a1dc2a9298d2ca6b2b8b291c9e552c05a4b29a036161c06980db1d8236f4b2d8f93287607141548e270176401402a85c308e23cd4a8e95cf1652175420b9036a877596c7c980db1b7a034c7608065095e3ff47fa82b92a560ddcb2f881b001e50eab2fd52b229e512ab2dc0db1b7a034c7608065095e15fc0f681ad0316508c0188373267e3fd481a952b229a5062b2bc0b12c9703747275649a2a645ba9b7c0ab26dd57eeaa580b2aba7148cb0355bb901a454c92c55478ae64a043cd85332a8e566aabbc901002e4df20fbc1f70b95557e15b9580aa9706740d18f9313623cd2a44d52b1fe951460b4887ea75b15ec2be84a1099a1e6ca0386730d221db49d64ac5958a3fd2a24c4411b79495e1548c0f8eea501a257c4af1d8212c480d8c0f0952137a607c4af1d8212dc80884b108f2406a603c0d9203512be06c901b095212ac25684af202240b4ade9034927324e43ac45f184e617c431d42fd869a042417e4c058e1a177c92b4c01980a301c60087bd181d301e3dd87d3180d30163e787cd0f6e301294bc05b0612097291ec6590be935662a794509a13185c02f82589a031dcca034ccf833a02d2439c19b01690506277814101f1210e03288728303210c431818098f701fc2658462923b070c0b4891c98ab20ec0be4c51809e0ba417781652bf50b7e14282de989b0cd4194829518a126060e2933080c326040308cee98230ba4177894c95b700144784a3b89624632511c04f22ed247628c812686eb15fc17582ef2cdd01866a48981123a01841ba833506520a546288c6086eb247419a833306520cdcadd8d49123a260403086ad08e23d441ba48fd88e2525402291d91022226c21a86ed10122034451957725e10dd619a8329052a356462a9495191213d44128a3a85bf019447e4061ac8a018465e816918f63184142816901f600fc23882df05d202c4190949515b6205440684f500160024033885b22a2049c49b822d2812))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc25b812ca727217c9cd82bb00264e4ab33c4b1112e226c8a988a311764e94a6b85b109b5556e121955aaccb1cfc3d3565f8bfe2192b2dc41f0635595e17a822ea2f302a42689178ac9b1dcc2d4564b8f3e0ffc2e54235807a022a117c235000a08ba7fdc47f18070a1470245ed9ff63e341bb8fec844717b41114bf597ea0e5c60155e98dae1b442c245f38066088c36b86d10be657a2b15c427097e129ab0ad0a11fce0ddc83b5607845611fa436c1cb10d958160ed94a685bf00f416f5359884a4eac9ac56039cc24cd440795a12c0522fe9d288bf2c2d580e45c9616abf7195c2669304abe31a5c34895eb84ee18ea524c5191491577e2ad82a9017255c40935311859e15828a7d311229e476aaebc1a315c1573e2bf95deab7b5464adbc4a110a5199604f856509761992ad0d6031019499628b936aa27f01bc93242c7858e44fa436c2a910d955960ea927eaabf1c0429486d72321556e1af95968ebb1d74358875eaa970ba41af8344a3570f9c8d54be38faa277a5f0c4c509bd2e3e26f80e0971b125c24c874897172e2c5f08b8d0b722f9a5c5cbe3171616bc5c74be38b6216d45f153e3884201ac23793e2a9bf071c9985165807a0a148b254b380a611dc03c809ca91f3764a44c28508fd51ee2ff847e8ff710843fd5385898e56f299ec6ab2679425628c9094a0271aac7ce4cada02632b29a4c0ab26911f161ef87c4a60f108498350378c1e40da06ac0d500d11bc6077938485fb1bc417e546f808a58aaa34c1f52bad15b60e1856c9a3f018468f5251899a49429b6c0ab26d947b602591ec86ff0b8c1bf40af814602ba92dc0a524b550e61529438a71700ec9c554658e7e129aa30c47d1f815176406942ca8b7203c9fe516d89fa44d216fd2ad22da0b7aa2ac0e5033251eaa24c28500724ff48a5881100165592064c2c30191511e23a81690a3a21faa1bc05d02d214748a254318ae65052a0bd15311460d629f4c05522894f6e258806527b6537a9dbc5b121314ece037879b099a04b634b8691056e189c09645b388de12cc2b785b3123620342d895eaa7431084ad0539788d658129bbc79d0fc54d5601e8285011d4a4e21a88d70b2d40de10f862f2479283e1f5835704c6053450742df85be0a1423493b3046140d6142948ea06711d4917502d895611bc9f450258dae187280dc2a70ce5404651f82c8a00b1a4451f922a9ffb108401f846d086610d48b393a109ee13f4adc88b49feb120c26f4f9388da214a336c05d0cd93cd623488249d8312f49cb4e4f88fa223a6dec039276d330694e9336997f13fca314cbda18e1aa486543c98792096265dd4b31c95301e89d82770db20d12562d4bf21c9236e1ff82d090cb011494984388b870ae4432952a88ff170c80d847f2c9519b623e9354895f076c93f914f274911fe3369005008a02c433690050b86406c23f84af097e4044236946e895f2b142e184df203511fe2e1901b197611fc812866d200a2044257880d197e0114412880922a6236c76080df180d2b163369005008a11fc81288db1d82170c80d84af197632fc2348825158a203440891531012120c603cdbd00ca023c4fa9336958b19b4a2c90048cdb170c80d847d0cda4d5c79a466d91b63b047278dbd08fe4094924880d22a6496481a85c328e6406a23fc5c3203619b402280410072401479a847f1b7919b646d8ec10b86406c336902d095e330465e8ac5180e40147278dbd00ca3fd406191db03aa3e4c05581b10af21e240c685a50b46008c01880f70dfa1cf427a86db0162204444d951b08da404425f95f108c53fd672792dd1b79393e2e180df2035301ea2488db1d8219b48168e4f23b6301a727c8db1d822b148ae8f350cda40b440d883b2622301e4b88f92958b170c80d94470b86406c06f8dbd08d2236c760866d205a2b1452b881b23b652547c984f52c292b162e1901b01be36f446d8ec10cda40b42bc8f9325ba476a46dc5c3180d231e2bc81b70b4506d62c181b490f3178443c474d8ee616922e1c74d1b7a170c220900511b63e4c2bc80ab198232f40d885a50b4613d428b85190a163cd44638811113652649bb9211206a1a7c81987730d4240da463c441200a036ca2d45c391b63e4c3a68dbd09aa19b481684af204a173c2e1926f200a231c7278045236e08e427a90112c5250c4a0b45c38e9a36f42e180db1c9d170e79a866d205a40942e784af15d2068c57084f50b8611a4b26900491b71d346de866d205a231c7278ac5204a236c029848124de48dc79a84f515d1236e336902d158a40944638e4f033a1d346de900511b650ba562c8c71c9e1d346de866d02e62b140c9819503363cd47fe804f261a146448e94b72c3603b418682cf2c162ca62a0855a958b1d346de8441200a231c727866d205a50b446dc80d126a2ca2463d4650e9b1d3481985eb1172203c4638ec1095e2b12463c0d3118d1d362f588b9101e1d34463d1d91c9d22be15481c51c4d1d362f588bb101222dc45188b911aa19b481684af198232ec65f8cbd0d4a1ab481a903724ae3ff4a2a900500b2514c81285650b9e51749f2846908ea4044210806b2a2e50d429694370b2e1654374874d1fea0294a2b865111b622bc47c88c70c5a141c1338d2180763482a1bc1a5033e50dc79a545d8cda40b42b284f50a3a16540d28f34a8ab) (ReplayFast.packedGroup 6 0xa7615c888d000b19240028001053a4534a9546078c0e1acc30556e385725152b56c2b920e5302660488e2ad3b0e7c5a2568b8a8254042e555ad8e2e56b2a98c65709a25244532886122f14b9e3ba8309054a54c296ac2a50cf144c68fa91930a4244c27e1c5770e72169a7ccc1f3041d0ea628a8c90832b0ea40ca8db10d4e065454b8fca994f11ec317953a952f1a9c0ca8041152e329c0348f991d665a2c7cf4f99832a2a5c7f14ca78efa06546534ca9882e591a54bc1a1032a1df454b8ca788823eca54bcfa90d4a1ab47f28fe70cae52dc96686cd89ea5ab2353c3a9032a037c6d843a9832a0ea435380d91d651a9e35381951f950ea635381951f9606540d08fa903260654020877d152e03ec5e78ca719521b3496a83a91f7e12dc7cc4ca99952327664c8c9d0a161b527ccc88d1f3d2a5e23f877d032a01040c98a9700ca4b9a54bd6e308d202f404380ad171e130c54b8fc31f2e4b8c7cc4fc3ad3a0ae49908fc2adc711a425f84dea5ab1dfca1c84a10b49117e38b871508bd4556058915522dd1df60d181951fa91a9e0ca86a703463f52353c19503423ea40ca804103265b8c3be91e70a2a15cca5b86a719213fae35580608d4f1dfc3538fdf1fd612b42e98ae48d4f1a9c7f3477dadc611a423781950326479c28a8fc1092e48dc2d4843f002e1dfc3be861d25aa3efab71c1952dc60654b728fb30efe2a1c64856e589aa021c056819501c2135403486ab1f695b8e2388fb2adc30dac1b6855eadbf19ac25352f7abb22184b0d92f70b4d57ee9d595fa8397072caa256dd8b0254a2b6dc7610eda2992b6cc7690ef62992b6bc471277700fc9dd52a188e25b3c95056d58dfe0c52b69c285007a5ae2a20c0e50ad613fc9628897113a4544416917d2881477e39c91dea52719d4339874b0bee4a4ab68c0450efe4c9699286709457227444d917d117628ac2c953f991aa21d49fc8596ad9b0394ad248bd8b9e159445e55b7899a225cadb96cca5c311bc97056cf80ca12c401f847112892c0e2388a8b11462c0a1c1c73107055b0e13696c305292e362be8797171a172a62ad1db03b615bc0728c5510355b362359519112d20e6913883924755b2e36d80f71a195b26260857b094d5b1e2769528ad8b11f4917546b808a51aa931c03f24c65232b61c32b05a15b06041863508c55afe8bc85770aea4dfc93d56bd8d4a44d457f546b90a651aab5dc5f725995ae6032948d103245ba56dcadb01615ade3aa950ead6b1da436d55c5814257121f7c58b0f660fba18cc10502a60c649c7557f86b61b7cabf56b386d2285ab58c3f7245552a6184805b295120d637583a505f10bf617e883528111aee2be85c48a0b1ac435d8504aad71be4ab554ad8df20d8c18b4147828e52b2b57c13502a95996b3289df0ce95ab62fb8ab8ad5711b4a8b56a9814a193c25a88b4ad4f0b0c021892cad4b214c406564f98b6593c67e56a38aca173ca8756a1a2aa210aaa0c79b10b94bce19a8329052a4bca176c6d9066a0bb419b82ef0c760214aa08694ad1b0194b46569f899e07cc8f15695ad2a11fab4ed253229a4a9a497c92f23b148d601c923501615a6e2a39236a46b48d4978569980a24cb2b24c06f2c91288e17482ef14455a5e17582e9082e0f529d0d3a110195a562ff8ceead271984b475691a29a52e2b47c0611a2d49d642f927488170e5c205513f884212dc89f5645a9125912b46d15329715a2e258888cad13319c15c8cc699670ae465992acad0f0fac0988346a6b3184c9ac4b7b96f62cb48624b7f8f861c8255cc04515712de621484250b4a14a25bbcb7f16f22dda5bfc7cd0f8e2dfab42c74914c94f9e21286750c45399e1fb87aa977f1d048b94bbb9c7a399c0cc8e2c977312c423893e68e5b131c24245918b221cb25a1cb431772163c2c58b3a96872eec5df858d16852ee65dc8b3eaa831294aa04b7d8946127401a4b758af215d407c4b6f94da39a23c8c791033a066471c47919d1e06547bc472d96fa2dbc2c58b7487df1cb42da83ef0f210e0e1f38382ab1316d41f79588ad07266c16a8034a82726344c78034981b1a0ca0d4c0b8dc61ba45bf4c099276504a2c8c5910b1a163c60545919812164460656818016496ab3fd08f034a067c78e4bb9977216445df4e459c8a426282cd0592141566604184c92b312de63e08b78acfb109c2128484acf723ec31656799c8e397c0cf8e8aacef12742d156758336069c7ea4d25897a190c69243cd879a3d3c72f81a3212159ce0d18f56acdf35cc2388e80ac6f1c4438987dc96f72de43e387b116f52de65bf87cd16f138ce656966f2c6e4292438c48f0c710f361e688711c52067c7194871832e21c21e6c1a1079959c62c8858f158559be6568de496e7162c88e4b718cea186a598c755169d2cbe1f8838c965b2cb45978b710b722dea597c5b50b622dca596cb2f165a16bc598411f8d0244d208ac11f0229236e13680cb11b555d601f84bb2aea209405a94f990222024406915329f159b62b285cf197d569610a95a5046159ae32f84a6a8e315cc0e391e695c311bc570502d8142454c42880c30ac651c276fc4b729ae4ecc29584a1250123462b98ede8a6312ac01f846d00d6585c81688b9116e22ec44c88a3101210cca1a808f09ee04d41ab88d10a614e6e2bc962aa64700fc99191d8825b)) (q (ReplayFast.packedGroup 6 0x16743c68639094e137c348857513be1ea4a94463980b6014402b863900b6014402b803711e64cd425495aa91e731846328d731cea2da429588659262155a3c6c59d04961d9c0288057002e185c2fb846308ca12fc38b89df0a6a54a22cec24b0ece005c330859d08c6119425f87170a6a5a3ca94459d8a7a1d9c02d805100ae183c30b859d0c7333c4677893111e51676028836f0ee60e2c33795e3095318e45f387b717c90dbe29e824b0ece1dcc1c5825300b6014402b801f006e006400d860f0c2e0894335866f0df617dc3888a772d660ca41b792e910c254a449885590326129c9a18535095223cc5908e3309862efc3c68ef31cea16746f8478d88da35cc70b8d831c1a3854432806f0f1a4d045918bcb03ba0bf25dfcd9d08da3d82590cb2117aa2f1c5ed8bdd02121f4c7c24b6989524a3a479ce691bca4fc45b4459da1ca453c9f88fbe8a7b092c00f80190cd619845f0853d094e5a3c2ce860f0df623cc4308ae18e22155a29ec24b17c21d9c3b9805100ae183c30b85f709a2132c71989df0a7a1ea449849df8cc20184b78453d89a2132c1258be1099e1d9c3b9877f0c2e014471984970952016c02b8037003617dc3d4952909e614ac57089df2142432c29e8f8495c339d46b9928f1cd1277e71984a913be42fc85290af210237947ab85d303422b824efd335032645823d4cd1b1aba1a846aa472da66a429231cc7bb0f9a2fa229ec1a12669092e33586170032007c02b8051049615e4253838f09ba03821c7c4c509961212125c01b0bee19bc30b80510a7a1cb43bf838f233a0cf431c824a8e5b1d9c30786fb0e22153ca9488610a9213ca1c7c77f0ece0e3c33785f70c2e014429e87730496106c198863984164ba2125c77f0cde1dcc1c5824b180258545ca82db179914f623487730efe0bac194833315a6313420d8c23188a308460d840929fd0e2e1298051003e006430b866b0cde17dc1c584690a7a0ccc31c872d0ee615e4345919e8e5b0144396463985d611a402d80570f521dd43b987d703a618e45e28cd88f530ccc234873700a2007c00c87ab233e26dc396c639189a309231cc05b00a2015c6268c13182a425c61a453d871611a439b871304a6016c0288057003e00dc00c80170c1e185c335866f0df617dca9486390a7a1a2c24b856311e61604274872d24565ac4430862508060b1c3c183d100b6064c23480510c2e1ea44ef8b691afa364c6f18da71b8a5b8c6f04b699dca42fc7ab914f1f65277e02b86171cd11ea602d805100ae007c01b80190cd619bc2fb93350f5210d444b889d22a645f498b84ff1abe387c71a91db1c511ea602b8e8a8e5b1d2c3ba87730fae074c1e69141178a42643968f4b1f4a41fc72c8dd5229e5a8c76b80d9211d1cb61e693351cba38ec715929324ee13fc2d88bde8d17129c8fc84c3090914f639b871300b6015c00d89df27f64ac43ba87730fae34340e98bc5210214f472f46398e262efcb64872d094d14f63b987750e6e1c4c02d805700364fec9588d0d079a4cd21c5c7370e26094c02d80570036183c30b866f0df617dc3d4853d0eea1dcc3eb87d507164ad49fd92b1066634340e98bc50d150e2e33094732d1e51cc3d487370e26094c028860f0c2e19ac33786fb2a520e2c31c8e328a7b1ea439b871304a6014430786170cd619bc37d87ab066654a429e838a8f531cdc0288057003e006400b860f0c2e19ac37d85f70cc22da426687a50f36137c25387a90b82018462d8ce708c230b4656932296d319ac00f80190e6e1c4c0288057002e2da48cf8333281a54a4b6480e097c71f5453b832b233d2da63cf87d70ee61dd439b805b00ae185c2fb868b19ba094c02d8057003619bc5e281d30afe07b4b10468ba102424472f90971e9d0e2e39b871300b6015c00d822507162f8c4ef93fb25621ebc3ba87730fae34345b4438b80b6014402b801f00320894a3991690f5e1dd43b9879d0fae1f541c5868b115a129c2c08b6983a62da21c5c22528020e2c2c081d322822da61e68b69178a0a5c5ab54018d2a134407051698e6e005c3d48403058e038229ec4010672007c00c801708d214f4b3286391c6618ec8b446398032005c264846109da4cba29ec46906721e94b6486391c6614f423247a9a80a007c00c87130f522efca004c4d810e3134630932319dd5bc66168c5b2646339ab63cd31191231844128cee91e71c5c39d96c6911757ec221475f80f209e431d47578976159493343238bbe23ec445832311e5141639b86f30faa1e02188c9211182272c49388df0f5e199c3f3875f0eae0d741ca86b90a0a181407d822506211d763e3875caddf0a8c7134cb98e7a1e1a38fccb9005e05aa0fbc57f099e07da371c6e30e3d5abe09883e3068d230e27096af1186141a08fc269023d5bb63ed96b28ebb162c3ae56eb826a0bf2aadc3cb2ab516a628a85a8a39b12048e656e98416081c596535d82620d349ae5687a696119aabfc0290032048a78fc7312afd390e78f81951c854d76b43882f02ad033e9ae80ceadcf04340838954adcb25ec4c1822b13355a1e38682692d0d2006400862caaff1f0c2c7957eac330d741df841aa43b11e429b950b010648748d1816306d2157a90ec1f507ee1722446c69104ee1a5a359c6170ce5182e2f8863b085600d2292c1b72c31144628885252439) (q (ReplayFast.packedGroup 6 0x1d2421b8e8108ba225c8a8922502f615bc0ea8e91171a1e8474c86a11d2d1176024843909ea168221bcc650c1e1854630886101921d9c72f8e470f52094c71b81970c2e39a402485f70b4213d406f80d90b3a389421b82b92119032672f8e470f52094c71b819701ca3194307861518c2218430b85f714ca54a472a839108ba1e3406484990cae19ac74b80d90b4a16840ff82bb09ce171ca3e478d98ca183c30a8c6110c219bc28585a081931e347488a032c56129c73a84c5098638940648e968f1b280cb64445d98c231945328e3701ca21843c6889722a248940bd856f03aa3a4449891dd08ba14cc9b580290b9226dc5f185570ab621960b984848f530ddc72a478d9cd2012421c843509ea11a4b378b6f27ae18e40b9960a8efb1ab474c438ba4b23a5a129c6171cd218543078c6500b6137474582530b3a0e2a26ec16909b916766b9966f08da2f3c73a438b8c2e39a41c58e9904a635cc01f8c6518c217dc21a889722a6167474895952a5215f43be86ad1d011df626080d9179e3894a8c8e748b3b0e3c7408bcf01b239d4712806b096654ac72a438b82d2185c73482531ae600fc02d8c6518c217dc1c58e910b3a54a4078850f261a04948a28e8b0326391c1c78e8101b22f3c7128e7508da24d48ab459d87163a441298d730ec215b474586171cd200fc2fb838f1d0203645e78e251cea12ec0378e5508da4efca95438f807e11c4a62438ba5ce319463086152b2a26c498e95290afa1d843cb87490fc610448cc425398ca318430a82532b2a4e441c7931d2a5239d4745857d0716037c06b8e811c4a12ac2ce85d51d324ecc51545bd8f2e15f4aae86bb0a72152495294768b3b16742668a2a8b3b035c712955929a9094e06b825288634fe445c425381be389474882530b3a3a2a129ce810c2e05b402d8e690bee0e2c2e782531cea22fcb3381db08624ec47234253a28e01e423d82528b3b31940b6861500b6183c26ec51903864bda1c7c5192b2a55ec9b5438b8c2e0e2c9c880df16dd0e2e23486171d22035c06f8e251d022dbc8a3807904a708e41458e4703b6094c232846109924aba129c5cf09763194630852b0a7614d42de92a52a5223844118ec1018e3a5c15b84c90f464f0a125c2ef01ee54a201bc38f0eea2194125805b0c2e17dc3be80371eea42440d08bca806f1df41c7877510ca092c02d86170bee00dc7ab89e929d500de3be838f0eea219402d805100ae00dc30b874b0bee068c2ce878d1e6a379484090bf0f5242bc26e8cef003219ac00f84a7071e1d843ba824b0716094c02d80570cde54a42c084ed233a074cb748bc48f1b068ca758cf08b3b1df443284690496016c02b86170bee1674b63909719e223623bec38f0ec21dd4125805b00ae007c00c86170cd61d2c2fb8c611d16319471b8e691cbe54a427f81a50d1e159474896c90b390e3e43284690496016c02b80370c2e1d2c1c78c611d16319471b8e691d3213fc5e38e9111b216721c7c86508d2092c02d8057006e006c30b85f7179a5b1c1c781930f1a42e47ba8d35086a1df444b8bbf031607b48a981d503d2445c4218f028f1b015c02d824b10ca11a430b96c7003e00dc00c801b0cd61d2c2fb81a3033a32344f48f2115e22efc3d488f309ba129a1c7c86508d2185c02b805b04962f34b638051003e0064335874b0bee4cd485c8cf11eae432c924878d10260e3c8be84a70e7247bca94857b217d2f3643284690496016c028801f006e006430b866b0cde1d2c2fb8e051bca367470b8435034613fc44e8bc722fa383498b84c10b391e3630b8cef006e1d2c77280b5102656ec8be90c923de1e3485f4bcb88d24cd485c4bc78aca1744a8948d9803e006433588d8977f1cecb6e49df9ef2174c7b9459d8bee185c02b805110ca11a44ef8485002e131c29b859d08cd29a63be8a691ea92da62618b23911a21ac34848d9ad92130439c952890cb092c02d805100ae185c2fb88d910c923ce87d8f6b215e440c0d184ff0aca1a3a432c86511e63a2c71b8e691d0248ec5f084df112e389425f84c322a639d449e8e9691e723cc5f084df097e130c59190b921be11b49914b2396463d5c8648ee5214a4924b24880c9647425c5df932296433a04479d0fb1ed6425c85748d98496016c0288057006e006c30b85f70cc2018446c878d11e628ae3528e9691e721944798a2b15eb1a948644a2b88e2425c99a819d13d22bc479048f3a1723a2c7ba8471266a064c989877c91b31d2c43287a921723a2c7ba911708e212b421a93351136068445d909109b61dd42e9911e8f531ea471b8e691d2213fc91d84710b9e28aa3d4c8d9217e1ea47ab48d988e2425c21a8af51ef521967028d731bca425c6ce478d871619ac2ce878c8f53068cb51478d899a1a42367c8d90b311a3ea1e923a8c73005c00d853509e6125c230459d8e2a007c00c860f0cd61a3c25387390a7b15eca94436f8afa54a2125c24b0ece1dcc0288057003e006400d860f0c2e19ac2fb836f0ae62b5ca0184a7098e38cc3d489df2a521176498934286df0dbc12587670c1e19ac37d86610b3a1c5429e863908ba132436788648c73007c00c84a709be5a3c430453d8b3a14f41c5805100ae183c335863b2a72223426180e08b3b0dbc29e824b0ece1dcc3bf838b00a2015c00f80190c1e185c335866f0bee) (ReplayFast.packedGroup 6 0x405477a93fd01ae205440895ef1bee216c4049495050a0c849aa84f50296002c11682f1021204a47b24925940623841ac84271e26035c03495ef0cc22b2c81089251b852b2e213835911c23c4c06b95ef00d2280c056849f25c6311c62287ef0bee19cc33896d90555280e41c8f1314062ad621390f094070d644708069084e0d6447080d72bde385c3308225124b51643f79495246a2034376828111465af241cc359221d1ea610a86a1850a4f8a2cec6a522590d6635080d911c2167406f842706b21ea42348e1721e244b404f849d096a356c6ab8f1324b2206c40e88231132295c40488a71ffa447a3d4c0df0b3a238406c8359008a109c41c892500d611b43d48807114a02340a585590a56535c1928f14924b3bd487b88f3ab7602c241cc0451bee362470e82c126410d6633d84271072578c2138aa1154e1ea440d88a521e23c4c1ac87ee907311a441c4869a63e201a41cc49f092a109c878946b1e251ea640794588d4f2a6452a839714e916762ce86a181ba3a62335c1970f51167627a84250cd6432c018801f261a1a84850886903261672350c49d0392169435080df085610a421386a70daa342c623846d29291a9e24e81c90b4a1a8406f963d188a324c35388388d4310ac212842919f233ec36a466b91c219ac05684f501be1274018842711e6064c49286a121c611b4a8d889722a6280c3c88fdb031603640ea93a51e0d280e21390e3003e00c40b4812306124b8c81546a18326007c01884270346067450186a11f8a05a4091830925c63e52501c4f5093e127424a8031084e04ec0c580d9240a07545018f651d5211b49d28ab52a35280e0188af1084e147c5328d0b1a8a31cc03584b325ba030a492c193093e12547058c47188a068c0ce8da31b6e147c9028a6491e713d4434466b89ea037c21390a111e6167447080d90cd6438c705846d1cc123ce0c984f511c221a602280b51022226c434951a91c3109486548d98eaa02d444fd17f0b3121a606f84272bc520e621395e11cc11ea602494408f1b1bec30d46a18d4e3c92335c59d084a109c06f80b3101a454c3358eeb21524ab4829466b9e2602cc408889b1012007c01884270cd637dc03286a1104a480c7b246a1884e5782335c997084e578c05993352b4252522cec395093a109401884270342066c0d380d90b3a19ac0c581d50d4242f4871806f096e011493e80b08d4300c424e81a10336069c335818f0276007c2d2873d0b461bf4532930d192919ae00f80311fb64c34792459d893a00c47838ea91d721176378892487fb133c054857d2cd50fe67208e31033239f21c3cb5f072e0e945b1431b968a587c5a442f9834258c2129c51529c105ee0558579265d05462eb80c9a84a0542036c06d1d22185c734841f0bee094c71b817b1d1648ec44b80c91caa0c6c74b84ff113a45f417c837b854a501a17cc5650e961dd42c985d11d3105ee30b80c90c1e533c632861518c217dc129817b12623242036c06d1c8e032463285f70c2e1854307825302f6092c578406d80da0dcc06482531c6e185c73485f7107254bc745406d8b5603241ca86171cd2094c71b8049083e318c62f82250bee395405283871c8e0394a978e8b09fe48ec41c92770ad6066444b889d06f61a3c8a8882d021e044c074834d0dd60be44348847068e079403682190fd10e1e22e80c882f70a947348e370cb61da472a80a5070e05ec745923b112e2274416917d07f23a442be87490f2e1e8474c8e970c9e0ff4723845d835e10de0f6942287fb13fc024841f18ca3184072856b2b9a066408988510baa0bc425a8e8107a6487473a43f9acb6501c74b417b98ca3184430817a870f38dc73483730e8e0e1c72388391d1605ee0e484368193094c71b8c650c2e39a463086150bee397c0648e8b09fe48ec0d28897113a228c8be86a11c8e02ac0bd86d30cb6160c1fc89651caa0ff474885652cb6165474b85cf24222da474043fd83da07dc2e485cb1c4a14ac56584c10b390fe62fb86171cd2094c71b8e5f01923a2c3508e4702f6160c32d80ab247622748be81a509fe3194630860f0c2a0fe474881ed1a1a00c41fe87490f2e3a643358e810982129a1fec74b2dbe1d842cd84c11d32175474043f99caa17dc30b8e6904a638dc72f80c91d161a84723817b0b06196c91d889d22fa225c0d2965b2b4e117474b8e990cde1e543a4417b8bee185c73482531c6e397c0648e8b0d42391c6328c612a52160463285f70c2e39a41298e371cbe032474586a11c8e092c91d889d22fa227c3fa81a509fe3184307861502f60ff474083f91a1a07b494a8e9087f339541b9838d12ca0ce41fc878d1d2e195c34b8689099221aa3c6c5f704a638dc30b8e6901923a2c91d889f0fea50621fece5518ca31840ff96211a1a0fe41fe83730f1a506474b478d8cae130c34b46a18f5220e2335c5d52bfd11760d284ff0aca4fdc34740c998ca3184307861510c203240d8817b086f1d9c2d2417b84964d12064cc650c1e185463088611cbe094c71b86170bee391c07281970f520324369876708ba225c8a8817b03aa19ac8d984371ca91176734845d1c6d19ae8a888a3244a15bc74891e32d3e55342e484c71c4a14ac2cece7516de535a21bc0c90ece196c72f8e470f52094c71b819701ca3194307861518c2218430b8e690bee)))) (q (q (ReplayFast.packedGroup 6 0x15d43694f4b808e4522464c3f711913cd601f94f09e370724abc4f0788525b2277ac4212d513b5e1ad95a89cf7011421a47b38f665622653c4c9194d1b8e1ad86e2897f12fcaf2438387420e0a72ec6f32dd9396626496c09c7b0fdcada4e3b8e960fd271ad35f23c103f642c80fc9c5b12dc9d94e2b814a571a369c6d327e9387e03e92069a8b107c8af4d2d89024dba603c715180d23ae0cd88ea8c9b12e43264be1aa5a443252ec42b084e294a4ead62f13a928466a28ac287eb1f241ac8a5d1c3e1ec424e8429092a109c508833b06660fdc1fa83f11192103457d8a7913a6172c37c854114b22b9c1cf93b68d6b042435a4bbb884a10a437b852894232eec1ac87c714212eee70f8369083612741e296190b4a2eec5df836906b25acc5f086f50f8e265c6968aeb2ce2199c7bb4e29893a007c01881290b42074a70fcbcd06b1386e10589969193127c24e833d07e25a123d8c3590f621eec57b471d91921c726e1cad1085e2c126dbc2db13ed357652a8b050066007c4fb825b2c0d1f263e483589ab710942138e32941b28542178a0c9aaf271421789ba9a8b10bc5754d2f884a10a438285289a5b291c0868ac2820b5b9c520810512c51ef63de87bb1539342e68581951cb2065c71e4d0b9e963c6c0cd8e2c99f71ef45444bdd97ba308267cc58d15ed1f263e487d315ed32f6a5695452ad5324e215842523e13116215842518891ef63e987bd15f52e363e98b8c991b109485c46238e06188a622c6f50c3530d621290c697b710ac212861a978f12742d24bbf893a1bdc5bc4bbb86b2007c01881230256154c5e649df8066007c37d89de94d328443e68a1892c30fccafc49038cce28523e1c01f004e083404e460782620bf22f6c9a313421f0c4cb434b8696109465e436794d22eea1a5c359084a17b41a5836707e60d643038c3501b20b22303c42519de33c4b6c8a9717990d9e212835906ce17b635690ae86cf0d9c1a585ed084a33bc24f842b092a109c06f86951bca311431d94890cea0a9461a45ed86b21094646434b86960d642128cf119de5b6454b8bbe869725845048961069617b454c8359059e2f1a2f6c34b12c20d9c33083590856109c3378a8d05ae1a8c5ed8a21044a181c47788f7120657ac548434b8bda0d9c13e8033003e0d2c4b08c7386b22a6452ec7c7151117b64b0836706b2127c2158425054e0b5c51080b917b628e42f6867118262efa2f6c49d084a00c4337869326762a3452e822b0bd92f6e1ac849f085600b424a82e92ae22efc5e5866f17b61c4c9774c23a11e58ec7d84a97893e10ac21286750ce20a94609496185b60d9a3e0c35b25bd0dae0308ce686cf0d64639836706d60da41b287c113ed0dae1ac8bbf184627843e489f686cf31cc54b842519de33c41ac849f0856007c0168495006248c4b6c908108121a8c86486910e6e27c4944836713c228e4540836b12c2256a1b3c425003e00c41b2836713b627944a5896182522582639ca9718e60d642128cef19e25b64840840914ee324c64aca950f9a2a22649c42506b2127c24a95b10d2a323635190c898e70d645f08bcc989b035c7724c47a586413254bc42b084e294c31d832d152e27dc1ac8be10f831f044f94a978c4e10946778cf106b25b64622908108122a5a622c42b084e1c5431d96d9186b0cb48c44a978856109c54b8a90984b10ac2138afd14a627ba611c36d17c13086389873714c920d61a488349187292c563896d15b20d3408488c29837162c4cb4c15884a109c04d848498271bd43104be9884a33ba5f3c42519e12f9633f90c897c7432482682c31dc92f8624f8a77142e2f7e37a867097bb0ca43648a1697b70d644f895710e6e2f2a5e6cbcd15e61f0457b4bcd8f8e1f345894bcba45a1f3e3de87cf162d2efe5df8a99178f1f0454a4bbf8f9e1f245894b8d8f9e2bca5b4c04516bf0ae49904b45896e0a720bfc37702fd2b2e27f8f84956b454c45195f4952700e45494a9794a6278231fc26f0c7d277e37f825a929f1c14159492594720e7c52e48e1a6e62a0241cca09072e28021dcc715067a0d0438991c886b3109c1ac88e10772249441c894f01a63c4a4a7c3b91d312496af780db1d0e11ac73d483987723a64470883901b6253c4928e1708fe00fc24f82a72541249606d8839124a1aac70d4925956a253c4708839124a127c24a803f13be523440286ab10a644ba4efc03f2d9e10cc21a86ed00de12c414086ab226a2bfc83c88a9104654aa4a7c0db044a0d6421284271c2e1214a44829313c524961ac86a5221d0ee64928359156a0ee44a7819313bd280e007822c929f0ee44928ab506b2253c4efd2c320cd253e1ac83b91a5a34bc215894f211e277c7b881a3193a44024efc3590772253c8478d2d1a5e280c00f8031261a4c9c8808a65033a06d47e8494f87720d6400f8031034e0684880930d1ee10ee65018ab5124a238424e801f00622b2c5a2819309ea04941dc90a10b4655221dcca03006223844928ab51596064c00f8b4509ea049405680bd06b203841dc8c93192a10ac4a78f25193a1e424a7c8e1093a00c40c58af103aa3dfc45f93f10b9e277a1dcc193093a00c454b81a1021a041c0c790a112aa0ee44a74b4588d65252565c46b2c0650b2501c0ad124a02f41ac91a4924b23840228359003e00c42138a03124a) (q (ReplayFast.packedGroup 6 0x2e343f28358827b04f453086fd05a6176c21584250852009c2138cad2bda021ca6086db0e561cf436a8a6f16122c041f487cf0a5203ec8d6816d04fa25b461281550f722baa0aac35b0e42247c494893b23721e3c34281550cf628b409888db13891f3e3b18aeb0f720d6236ac13d14c21bf421382d32bda10ac21494c10db6176c4e086d50ec6457c1ac46d5884e0b4c09e8a6129821b544de86fd2bda10ac21486db0e7a32b42ed849d084a007c01380310a5246b40b687cf0246063caad80bb14da59d44bf47cf884a1bf42148529084e5304af68033003e04844e9825d28f653f4b6d835904161f3c50449d3884e1b54af694e92db60d641058bca8dab109caf68cad0dfa10ac2128033003e10a401886d52db214a4a7e816d28f60c2412e83cf290d270621382d3195a176c00f8027138209f48de49c1884e10ac4f98a5316162c5c2138a190cfe2f824ded08f08d6421a2dcc5b515f62b9c4e945b58b6a27042d789bc8b6b16d42dc8ad494c3176c4b1c7dd0f6104f62ed8429084e04f424e84950b96080c2b0463fa3c2258a2edc63f179a0d643f3849509be08342ed849f0ce20b4c2138cad29fa157c0438a6116262c144ba933d28520d6c3cd89291f4a4082530c5db0c7e127c338849509be0b4c21394fd120632b45e683590fce2984106849d0062081c20b820b01b6062c15a85a52152090ca4383cc94c318fc24a84df179a0d643f382d3084e1f0c6564a259ab60b4a4dcc9b908da11ac6ff49b99be611c486b463f944a10142ed871305a610ac214849509be2e341ac8a61137245a43b28a1109b2423c1cb89650c7d2986389873714fa176c1698427149610bc52095ed22d128965128a6094fb10ac21491c894c3176c24f849523c62a548b483f70fae0ca41ac86a90836137c1e386731a3d28962ed82d3137245a447087d706b21f3450849e385a6109caf645db8bb60e0c4dcc2d3092a109c474c4df2bd91eee12a861e8bb7176c5e683590fce0bc400f8031041a082c09186930ac11ece20b87e68d27127434945db85a61eec71d87af13721ecc58c8a4714a2136438d892911d238ec3d785db0416260a2edc58f0bb51ece3dd8e3b1372105c1ae8703085610943d9487d8e0610ac212887c93731eec3f38e3a8f772954381842b084a1eec43ec24f0c411eee381849f085610945b847b39ffa186a35cc20b13451a4e3808b788c7f298c2178a6e87cb2644217899a84f709ec0b043838df63082169c38314fa2a9c24f84950fa60d6416987e315760f9416d82d913c628945058a5d16e61a4caad869114c228f446d873323e20d244dc8acf0f1d0b4e31f86b907062a9c53e87d306b21f9c9af849509be127c215842905b60b644f18a251f2a1004338806905a61e548da46b987062a9c53e87d306b21f9c55b849509be127c16d89e31f2a2aac33886671a3d18fe31f838314fa2a9c3e9835926be125426f842b08523084b6d87650dfe28f455183970d074274355908e8c7f2a9c1c18a7d0fa60d643ea8ab305d20bac1948335147a298416d839713c60a5c112829087072a9c019801f004e125401883830c7e0fdc3eb835909be1ecc175832914c2106c3568207041630a464f89b902f2504a31fc38315762a9c3dd83590fb62acc24f849510fa289434b868305ae278c505863f2ab62abc51e8269271e247c47b893b0c5a1ae4606487d96e60e0c43e8aa696e710ac213867b0cfe44ec557487d8f760d643ed8ab3041a257c103835b0e4226e448f85b512761e4a3d9c7d718420d6437987cd15650e0e55b8e3b0f661f6455986df0f5e2dcc106895f0e12247c43e849d0066007c0138031040e082c4dc941303160e0c8a08a6096e72adc20b8e3a9547259453047b3893a12543d985c5154644bc5578abb154e16bc24f84950d2219fc89247b38f6644bc55747b395762adc71d8aa7093e127424a86270f661514acd8691154219fc5b947b3956e2aec71d87af154e2acc36f871b123e24ec3d98207137147c61cb8a3d2ab6282a8f1cacd156610bc58051e192be10bc4b651c985d2469637f86da99f71c44b124c958e6e1bcc9544b8d971a32523dec7bd19f546265358a670b5e29e2542ca850b5e2a724d3c9a713f12d4600f8031132204941e64af3803e00c45a8494d884a007c2148031129a14a23dbc7bb0f6e2bca8b4c6fd1841457e3db87cd15f544be2158427143218da7bcc6831ef1269e89785b5134d455e1a083352db54526809933d221544be2d585af1f4a279a87bc66715a1188e1278622a1c742a44d14ffd893e19c49ce8674924b199c85483a114dd1b963728ffc8d4f2494353422ba1c608ac3338a54951b2c1452583a51519438e33389f69433127c00f802d004e12540188427111a182c3484a019c761ebc5008297143142a6019801f004e00c433396828c4710ac2128622a11b127c215890304921c0c9f34f7394120e9450049259ee6249283fc7110e261f7a357c4d90d5d18fe21584270c7d4086ac289cea02b0cbca824ffd869e53749c74fa58852109c0a285408e130d6c3844c7386b60d4c54a4b198dd61b7c52846858d0a506a3e4c7c918e51ec671d87b116313e5624f842b084a304c37a824716e1240e4818a1c95cf16c45734f798d022c3a517c67f145d3dce1d2839b14693d963aa90b8982710ac2128c128da7) (ReplayFast.packedGroup 6 0x26424f849d085600b424a8031171a0fdc71e82ed24625b6406e820b040e106c579818b079a265c3e689a085db007c24a8427066a036406f82c905d9186e09d87370e2629f404c842b085212543eb876d0eea455cb6d84df2366120c00f8329052a3384217866f265a59144ee89e1072e276a09dc099003e125409d876109be455c34187110fb6224c2de8a7d0652120c2a785490aaa3c64aec861b265a59144f589dd13ce27844ed89e51296269c1cb86b48d07026409d8155092a137c2348773084a007c34196db01ba082c60896c68d07055424a849d0e2e475c6a082070b710f9604d829482770d640b6880106b1026604c88390276055e3de8358827720e409d809902ae11a40aa935f07ca59f444986830cc21dcc3b096db14fa01848478d0f085e153cb2080b918fe209462d4683813220e40aa81572cfa1bcc09d868317b6152404d801f0066096405c8069093a12542e28a19084e07fc2dc891e8d07026441c815511260f9409d95710d0644cc217489385d61cf42de43e590724d7c09d8157085610a41e787750eca0ccc19a806907ca0b2404d89fc9073082c09d43e1844a0f849f589d4900339743de463f9256417a09dc425084e055c09d833181b6121209dc157027659dc2a7813b0c7e026424e831302da0d6478d8157013205b41ac8773013659dc37e8033003e00c49a387c30662186cb6a825b0ffb0ac434247c394ca1d8c4bf463facfa055a09dc09902ae04ec1ac863f041a15545e5463f813204ec31f820f06b239740b6463f86b2081c3de413b8132127c24e849502761f0c33087610eea1db43fe8155041a081c2e5863f2db61c5c38a94910b7239146a189a50cfe267231fc01f05d230444a683cd0c7d1ff600f87110b7a29f40308c11129a31fc68783cd09fe264209dc49d006204ec0c7818b0e7a081c2de81548f870264371ca19229118fe018801f024626444c189491fd6042463f461b8df610ac2128033003e186c31087750cde4c3a2dec7110de62992217c83914090f9600f88fd038a02ea1f0c42b084a4baa1c1c38313060e6451a438387460e5c4c341f98852109c2ad820f028a07e42a0409980621c4c39b8a7d02ae109421384850132007c2348c1505c20c4c8b4812914ca277c1c1874b08fe10bc03483e528f645ec1f08ac712da292c44b86270212228c7b094331d4510be1c187130e6e29f453289df05c211fc018801f22d204a43b687792db20d6421796e5020a27a406d8e36885f082c5c643e593aa00c400f8129084e01a4876910b1f023c3c08293972dca02e474a43e188fe012ca3d8905158e2c044f7896d15fa190c2f286e304ca2002189cfeb1a2d0b8637987d517b9055e21382d3027a1bcc0ab95ed1841055e1698427195a278c09e849f003e009c24a8173013a29741b68691027a1bcc3888a172db645220a8c13d06261f24512801f004e0544104809d0e220b4c2158429084e57b439186db07ca055c2de8261aae20704a56415782a2064c18987c9144a036c21382d314da50b440a885b027a1c44391842b085257b436d872b003e009c104809d06da297413e81ff010e1ebc31f8c132c520a44130826d05c20f8421781570e1a2c3452689c9074a250a1f0c3e307c226aa0abc42f06a6055c4e789c5135e1b9ca3d83a5112510be4b6897512aa10bca3d86010692224a0abc3530262055c58396af105d0b864ad8a3914422a444da82e126b918fe1f283130f92289421382d3027a1c44391842b085257b436d801f004e0544104809d0b7b4a943cc87e2885f25d41d2895487cb04f418987c905a6289400f802702a2082404e836d03fe021c3d78031067e0524148854507ca10bc3fe82d31aae23844a1863e885f23a41238dc311c22a341d2842f14810f96169813d02a207fc1048027006205242a28a25003e02741b6833f052209241218a0c82a3289400f802705a6109c0b9809d027a054406d849f1f2a19c4a7e908d04860aba1b4c49d092a1e5c2e24151944a05cc18987c9144a021c3d7813d0e220b4c215801f0852009c24a8031084e048c5e38bbb013a0db4af687230ab21b6c1078fa50b5616f460983e51b8618fc50881052ce20542189c2d3084a007c0188427041a082c4bd84170626048c719820b027a2efc24e8031040e062c2d282d30f86036c7ca83cd07c90c4e2088417040e082c106813d06d21c44169801f004e00c421382e90df20c4c18a81250a8a052465692a50f8525ee24e80310416081c0c5820d027a38ec3d889cf059e2bdc4d1849d0b4a04f4215801f085200c40918a55177e25ec56891b312fa29d24bdc13d05a61bcc37a8dc2906b36dc54c47fd9f2a04f23acc6eb106a1ff43ac48e99ee628720dcc1b92c7d1ede4bd82db1315176e105894c827b27042ed87dd138204f4169842b084a125421386fb0c361edc47496da8f6f1094215813d0df6188430d89f313a60b4c019801f004e109c1988a09261e46b43db4a0986820cc438b8295012e157a3ddcc93084a00cc00f87ba93e704f4215842514c21bec337861a93a727042ed87dd138204f421584250df61dd430d4343885610a419b83430ec927062ed897f82da0d6248fd0e5224a3c2474888db85821f3e0229320827b1b5409e47b9841632623dbcd0708da30ea36ac49509bd1a164ea847e82db1edc8af8b1682ab))) (q (ReplayFast.packedGroup 6 0x40742d082612d8e29943cb842b085246cc3938555093e04f4338956b07ca0c446ae8f4f213a0d642c74261885604ec04c87c90fc610a43f3872323660fbc1698555093a40742d0849f027a19c483f8033003e00c409295d9032629943cb879504c2089412c83c9017214142c7841d1d2a176c745441d87de011499a80b5101a1bb404f809902761f2424e83ef05a640742d0849f027a19c420e85ed1a9644a4891911b1a8e584434c45ed813204ec3e4849d07de0b4c80e85a1093e04f4338816d013204ec2edc7551069163e213809902761f2424e83ef05a640742d0849f027a19c484e90992122421c72f909f0aca027c02293a10169141604c813b0f920fbc169901d15a22a045318e610736397a130c09902761f24018801f024a04a413087e687eb162c88d43ef88d205521f4c2db15010f9609d80990d4d04f604c813b0f9204f460987e6827b04f404c813b07331f9c3e44319893e19d43dd4151958625a417e8a46827b05542aa809902761f243918bdb027a12742d0849f085610a401886750fc63e5454b82a7049e46cc0a8818f9c5207fc0c841518062007c094813b093a063c1e687b6827b026409d87c9092a04f480e84de827b026409d87c9203a054209dc20b027605542a880990856109400f8031027a1c04349812315e60c647fe91908633127c21583bf06124f9a09ec49d0132169409d81550aa2150c09e8e3b06321f7424f867107ca105c71d87af213a0fa44c989a112921b7c384892923720fbc8a08987073e0e644c143ef893a00c44b2818e87d3127401883e9040e062a1f4d09d0742127424a914114ce29ac103858f0b8e26cc2d8911887cb04ec0aa8551013204f471d83190fba12740188331040e105c0c591410cce42a45758b0114de249478f43e1878a53a218cc54f027504f609d8099027a2c4c2a78155813212540aa413d8e3204f409d8099093a2f342a8897506b61c8418c83b38416169218cc09902761c6409e855112ea150c571892923720c6452a83999a5e03ec76b431981321c6409e813b0a862b8c2a88975026a2f3435c835b06310e0e4c88105129204244c14359820a4e741988107068743dc56343318cce25b2188c4252ae6187c34242ff84da1a5214bc29715a233e44d14297ace2306c4c841f98d3e44720b6d11d0d3e446a09dc099093a007c018820d04161684092813b082e38ec568897513462bdc083858d1ee904ee105849d0062081c0c5801f041a049404c85a103f204ec2028297027a0bb41e68b510bda386c8fd89a312922684605858b06b204c417f816d0622324c4cd42978416127401882070316450400f820d024a1f64ab583f5052d07e609d809903f22a5c10041f9893e026424e81f90ce2082c01882070316007c10681250b42101409e8bcd06b2105c20c939d05da0f348fd8323929204c40b642ed884a109c06e8330852f1274018818b0b422b444d18a7515ee273c4be8a5483f3127c33a413b8132125409d815589be054209dc425084e05544328155013212742d08425003e00c4213820b024a04ec242416d934225244c89411130504ee3d88405093a00c406d84170416081c0c583cd16a2386c09d91fa82af1c4424f849d003e00c417486f914ca1d241d9816d2ad5055604c849d0b421ec424e801f0062037410684170416081c092818b079a2d444bb8997027726941f789a28133007c018815702760ba437f8c2102aa259c04c820d02db082c09240998132055c09e813b0dfe0ba4610815508d213d42a19495093a12542e280dd040e16e4748413b8132055c09e848302da04ec0fc829706460554176916886471bf4212801f0fae0d9414983e525e60d043e185da852f055c0fc86fd013204ec1708033003e096c23f89d5052e30841a1815483f3055c04c813d02da04ec17084830066007c0fc832304b611fc4ea8343878e037415843238fae12742148427202a08342ad82072d150bb6194833505290a5e04c8157027a120c09d84271a0635249d78c3883f302640ab813d02aa04ec0b682e10906109400f81f918420ca419a92f3052a59144f7947b1a9107e63b787710dba120c0aa80dd0646036417087af0066007c2148427068608944ef825d052e156c0fc854103fe16ac3cd96c307060bb409889cd135e26ec08486e48707256c16c895086870a4c3fe432385c20cdc1a190151842277c3fe42ed89aa31cc1768a4705fa2b0a176c5d911ca248c41995db02a62b340848a50852f127400f80310406082415a818b025608948a083cd1342262c4c18383052d05b60ab8359171a04ec0b6952314d10b8621584250f1905b60ab8359171a04ec0b683c714d105b61ac816d0e6e2e341fb878123d21bf44ef967722660f8423f41579cba0b840ab82ed11261c4409d8099085610a43b283350652125426f87af09aa1274212801f0a92120c8978a19052a1714979861b2c8a27e44d386b485db224c379813b0132135424a850505da1ebc26f8bdb0a9e15243418323153a29e41cb8a1f14b2556c16d89f886472864897870b073229ac5618aeb15aa2bbc1f4873309c21bb433f832312821e3a1ccc49d092a171435a85b9231216bc542839903fe264a35ad1250cfe29c460485d88d07286484e869f213d186e54482db13d50bb609d83590a0a1ef209dc13b05c2186c1ac813b0e26) (q (ReplayFast.packedGroup 6 0x81c2da42e192c6056404c834b0e2612742158425084e33bc17d86370f2a299417085a121720c46105829685f70564188813d161a293417d83a706b10bee09e8b0b01320d2c3d78159062229349c7892111821efc1a78b0d0dbe2bbc24f86710cea1984212875d21020bec56483c501f61a4a1acc20b13390c461ae849f0cea0efc7fe4105820a0a5c7aa4159812e0564241831086ab2d1482643118622056404c842506330374734431187d20c4421280991bc90c4604b813d08d202641a5849d084a01ac8ec880d1146545ca9e8455096614ac20e9281219105661ac86ab09c104f604c842502b2431c188849f0cea04f424f831110fa19c2188c13d05d202641a5842507ca0c4209ec311063204f404c834b07ea5b6c105935e863304f404c831906950c8e21284270132429c04b846904fa026c6f3806b00724da218cc20b0fcd0c460ac84e0827b04f404b801f00620bb6095855102450b8624f86fd0e0219c2082c105070504f60ac809701320d2c21290c719de33c4b6d82e1027a42e42a8829685c305642128099218e33bc1a58cf12db6127c191867082b30bb43308099093a10ac212815905c2187c6499191044a091c2d08a1d1eca28020acc2ed0cc20b8417683190b1e198431180990696127421287e706220f142d2832302b2154404b431181320d2c3f386610c460834188432381321274212801f00621694091869302b10c4604c834b0f5e1274212801f00620374103820b0316048c6858693064625da176c09906961094282831112060f8484087dd0fce2594176822506aa082c49242ed8cc2025c17682b487c3240c33082ad1206025c1218c151206198404c834b093a109400f80310fce0f84106812301ba081c0c58d0b21c50d5604c834b0f5e2c4c58289f70dc20d52188c69f0a0a198431380990696127c21284950b7a0fd48648a190f2a1a543cd916914fa177c2ed83108bbf025c2148427013609b480a918f1651176e04b82ed0561163e04c84250d5642ba282c099069610ac21284290a0a1a7c2c785bd8132127c2128495292233da2c7ccef0ec9141604c87b30695138604c8c3486ab0d542ef94e30c110f9667896da868702641a58775084a336466d96da85c71c8c5324159852e42e209ec49d0b4a0d0cb3b409785c602641a583c907ea0564270872314ca025c3cc88c90fc5025e215842705c60f2424a84df07ea02641a584e10e4629941988637027a1094719801f004e141404b809d07ca452213dc903218d025e0198027012e09ea282c2e30792125426f83f501320d2c270872314ca0cc42138425027a38cc00f80270a0a058490a809c8a0b125426f8427084a04f4719801f004e09b48de44e181320d2c17183c907ea05642b0820d0fcd0fd604c8be887931c5c5704159892a137c09e82e3084a109c0ac85bd079215820acc09906965b6c24a84df0e6e1b8a0aacf79145e28ca09ec1590daa04f404c8155084a308455d8a19225e2f945574159954e0b8c550849d156e16842c583f482ab02641a5872315661b7404c834b0f5e1c6c49089cb124e237c36e815505c62a8404c84e101f6141c35f850502b22ada282c6c30dba1b2404c834b0856007c21480310df65b6c3b28a7d155604ac30482252266282a270c15505c62a8404c842509c214147ab44e19242272c1718aa101322adc270815982b22a9a282c6c314fa1412270c2e315421384282ca3d021a04244c7820912bd138655b8099093e109438186711556199c863441d8132109485f43f5813232321f4c099084a109c85243c982e638ca171c2e30792026424f842507d21bf4380867107df1aac86343e9884a02646778a65013210941988af487cb02641a5849f085610943b086750ce2091c31043c9892a137c1acc099084a42ba1a1c0990696109421486fd0a521d8c532433181320d2c3ca8a1885c702645f3416d866225d20aac099093e109424a87150e2652445578abb0cfe33da09ec099084a04ee7f58ce6813305b404c809b02a902660aa816d013204ec3e4849f092a29743f3854f0a920b8c0e7834306b21a542c5813c86b3026409d8a9905b228c21a1c13b15020b64513413d827a026409d87c90fce153c24e85a1223904f60b6809902761f243f381cf14ba153c2a482e3093a16841a183590b1607e409e435995921a04513434381320d0a09ec09902761f243f3854f093a168424f813d0ce2446a1a1cb0d0d0228c2171c42b027602643e487e308521f9c39191b3027a1ebc5758a8915ee2bbc5618ad514d61b9c333870d0bbe1384171873107364d92169c5cf117d0986255961727a6114a0b6c261013204ec3e487e70e461f8c24e83ef05a640742d0907f068605b43ca8a651a620d646444343813204ec3e4849d07de0b4c80e85a1093e04f433889f713d627bc4f2866707e905b613083ef05a6026409d87c90fce155424e901d0b42127c09e867102da0d0c1e4911b120602e41f28cbd02090f9609e809921c50f2609d835989fe0fa21a1c49f027a02643388f811eea240c05c829682db098409d80990f920fbc169849d203a168424f813d0ce200cc00f835902da3e047ba8e3700ee0a5c1e4847e82db05b424f813d013219c474a8e8b09fe0d0a0b6c49f027a0264338882502d90d6609d80990f921f8c3f3872320fe109424e83ef05a6) (ReplayFast.packedGroup 6 0x16d600f936c8b5f007c9a8458f803e45aa2b8c01f2279129e00f84a6848b007c1224035803e00d22aac481245d154642988968a5f5254a2784f52c71142615586728a0b51e496c44e18572003a24fcc052865060e64c8c9b0ec624c42d1400f86ee15bc0ed9329103620ec42f800f0305127614f84912449125640d92ac88970a9c684443989fe1652218c935116d10be32b8e2c88571d442ea882929a9109e235804b084d10a60ed82d2884f24dc21a82d72901003e007829a884b007cb5f441d8e8e0e42205c5650b9e165a008c0111f590fd6049885724d90606327856b06ee060477a43e9807a01ac21088b704f60efe45b83bf11461c3457f43e58e2a568a1f0c03d117222dc45d8899101210d4219808f045234821e2c19718a90efe050803d00d612ac2378421117222dc45d9153114620248ac93a515fe50d4047826907d604e4143884f09ae212447f862d0bca21d4a2b856b03c50e9e01d87ea87330fdc3eb94048707173caeb436980d6454c45194b910de2bfa1acc79b16450d462529546869f2a2c2e7843086974fb429181cd279247d21a4d0f508fd0d0e14096bc866312b4b024323904e2a2a188c2c32d22494a17dc3df08150b8e363858485c31d8496742d18ac2063c2af42978356142213dc2e505ce1fa2137c26f10d509ce4158cc884571dcc47a944f09425aea0fcc1db097606749a041cf89da13bc9978870831f1c04911416d807e10e20accff306ee3e420abc50924aa160c5974155803e4e244db862482a3007c1398279006904f63ea919e820b007c91594650f5502662379164812f01040ca80b4806751ec3f740319ae6068c6ce402d88fa51ca013c3a50eb1007e00f80991432009c212869f2191007e00f86dd012e04f4013866117b602641a587d90faa407400f802d160a1bb4568402d803e1ba40a84027803e1b7409e8711012e02641a58425004e00b408287d90a9e15542a4803306d229941748cf3152e00c2019c099004e00b424f8425006643020a8c6e7158d0416013802d027a025c04c834b093a109424a854f0a9216843f185c5062242da016c13d0e22025c04c834b093a109424a87d50a92171467496db2181009e09e8099069600b401387d51431009e016801f0dba04f43888099093e1094013867119e60cc4532402d827a1c4404c834b093e109401690cd19ea5b6c019c0270ce100b6016813d01320d2c3ea842b084e18dc0aa8097084a15242dc83ff01960b448ab90c6805b009c04c849f084a00ca013c13d005a007c36e809717b62a5c01380990696153c3938ffd020900b609e809906961f6c0164105820a082c018401f827a02641a58425003e05443ea87db153a44bc50c8be51521054609e809701320d2c01381510fb2153c0ab820b0209054600f8a99027a025c04c849d084a153c2d08a8108962a22013c13d0aaa025a00fc405004e0d441a98349003e04f404b81510aaa252a0a8c13d012e026424f84250aaa3e540b680338ce2431a00fc13d012e007c2aa894b2ab62552013c099084a33bc0138405003e02641a5813d0e2210ac21496db0eca176a00fc02d027a02641a58711093e10ac214867302a21d9409e809906961f5450c912f005a025c2128033003e056412c809b039e05548644159827a026444984252ae210bc84041518132109400f8cf3191e5a5450a402d827a1bcc449871101320d2c5ed8761068619bc53e842e804f009c174813d0e221be4532872b080a025c04c834b093a10ac2128429084e153c2a485a10fc60da419891b30c6e00b438790a519da432485c90bf096a0a5c296852f032605445778a6b0c5618a42b84151884e026421290a5012e173c2d890af0906037406c8de51cd23b940358039268100b624e85a1013210945718abf08962b52013c13d0132127c212802d004e19d4622827a804f101409e8097004e1bd45ed8a970a9e15540184027804e04f404b849f092a19c40a8809b0aaa153c0e78695020a05640c980b903f1056609e8097093a15242d08ad515c6063c55f4151893e19c409e809702b2152456c402d880a04f404b809906961094016854f0aaa1c8c0188a97218e04f404c834b012e1c8c54b8bdb0aaa05b409a815083f3026421283231cd5054609e8099069610942138097010e1c8c2428a9717b600cc00f80d902a2056412d948913dd054604b8425093a04f42a785a1004e155404c849f092a073c1498695044a2f8c0a88a31144e063e2c581f8806310ac214809906961f8c8d9849f006219d44748bdb12064272018c1050062127405c818e820b00c400f8129093a168404c8425020900b6295813d012e127c01686711f2a304c112854f0aaa0b6c4a589db2dd62792016c02d012e04f43618bdb013210942a785551186056404d8de482b302642128033003e096c863822b08fd00b609e871101320d2c212872319de2992013c13d0e2202641a5842b003e00b40138031084e44bc3058637066a1e54171413d827a0b841cc413d85c2056409e834305f62a441a782e905d629341cb8a70869f04f417d8aef02b202641a5876d093a109424a96db18421c5c8eb8b0f15ba16bc67542fb82b202641a7834a85c3056404c834b05c20bec1a7c715069d0bee04c834b05c21f5c09e8b0f02b20bec1a7c3f52db50bee04c849d084a125438b91d719d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c8c9628fd682b3362c9628dac81ab11240ac80d508d2073402a94c70a3205a4986855904bf586c12f434ba7da24742b683cb10f103560ac8a490d5601841a5845d01aa21f40ac80d31dce31c48fa85f72262021c76187db050a201c42b822f05e224721a5c6ab02b2035443e80a700c220040e5909d117e4ab440d885f118605a41a548c385723ed41bb800f2baa2ac486090cd0c8216f245fd04f19a644c2400c45d02b2035443e93ed100224ac15690070a4652dc356903a9003056406a887d27da413c29186ad055a52dc83c445d90fa117406d80d31185117635580d508ba0ae443e815927da036c6f38db32ba6383c007909d123a0f2c2b6445d90fa036c6e740d588ba21f4355880101aa22fc78788c9807e5b3c956951d086a20743768809114e0d0ca4648bf90fa1446355907288bb036c400887d02b2073445f81cb0a2215e4077845c8a2321f406a851111871aac6c2451182b221f440088bf1182072c35286ab05723864030909d1b66003c2888e0e91831aac6e748bf8d5636fa400c87d01aa1aac4009167050a4eec403880510121a9444c88bb2a3a585ca0b8f0e9003056406d86ab10fa03542c380fb187a30fc6c288011b9d224e826847f12563b9243ec159039a0154998943b198a034c43cd4c70bf7425458894b4826f029401f806b095610848b38285042a201c40288090fd624dc44c88a304f622ec2fd951d286a585c545870f026e162484988ca90e342643358dae8fb306b498947b18fb21ec2173d2ad05ce206ca2f8d8c85cf0854025806f0142108495686e7103620748a986510ca622643f588a7116e4b1421982e729ae2a2c60b963490df225c962485d877e363c96286a52cce3744adb8dca877f0efc3c7d6cf25890efe7938c750d4a0efc414415982b2036c23484d50892594c719436981a63c0a0acc36902b206fc3c7847f26621aac427c0d31e1d1e3e06980db1dca3b3c4e18d83050a08542fb803d276a02621b4c36902b242e442780db138621b430b86b486d3036c437815906d211fc3c790128f934ab483a478f90de056442e878f29aa175435587c922551e3e2558421117222dc8a988a322b24ab4a1982b70c4e41bc4d894fb0f1e3e7a42ec1bf00de2a2c45b9153255a4b647cf91c520990da602a90130cf621c442e94d50baa1aac8958e1322461e6c1b4809890bb19ec05088b707d22172438c06f01422a2c45b83e922a6379496c851d02d245146d8486f837e036c998886588fe0c4603786ad0f6e219449583111c29219683a96d31b99217696b8dcc8f6f1edc49592ad1c2e454c21788b7151638323dbc67b0142373483b83e9085e2a2c837415981b61edc0ac884f8d56446a41cd5cb27791ede0ac84d500d21edc41ac6ab1e1d1ede0ac87b7202620d423f867b0d5a1aac08f912b15161f263e49122906b19ec05083e91053585c36ac03f2d9e1b523dbc6ab1c250d66266835882b3056402a81bf01764cc40698d8308fe459c0b487b6875b10bc3b8878282b306fc99883ad02b201bc23f8e0520d21cc63da9166875b11fc35287311c29056632b81bf26620564266842f10a6201445b96170baa11fc8b38e1682b3195c33d81bf266211fc1d696171516056470643ad8cf6028445b83e922a6214c9d28497099a075490092ad1b9610a46d2415990da426401f96cf2a3a10d427a858b0b1a17dca0b8671100a22141b0948d22ce0b6c0ac83ac90034ab437382150096206c40e86510ca6109c44c88a70c0210cc9ad94d6823f00fc05088b9116e0fa444c91531146547421a9159286613f408f47d98cae19ec4008a8b29aa17543ec88271256400a413c657099a10bc429900b100a0262400c0a1116e0fa48a992ad1fd91ff6803892b209d1b8e05088b707d2454c37147db9b0a026476147d9a09638b482947cd81e648e23e4c1bf1c5a1e6c250865f2a8a2454103885c8f8711ac2378de08f7b54545454771899a1dc23ddc57d094d06060cf81808f6f11bc2558807100a2264451951d286a13d429595de8f6301ac82890091dd21ed404c479988d611bc6be478f8c821a0a3c0c57f25011dc62be865f094d1dbe03490ba8ec71d2c51b475d8c12541c9b589571d311d6673484411ae51b9e37392ac8a2313342b991d7014e16f432f81cd0a224fba3a8c65725991ce60348f0e8e673cdc3048f328e6324ac83a47218ee658dc1d5471b8cb2177a38ccecf2aa23c4238ace0d088242fa385c4850ab11c2682684411b991be670a844121911bd66c184411dc91ba63bc92648dcf0ae493a881a8dc74ab47fb46e18e1a1c3c22745b581de1bc42da436986d2201236fc4cd2926475a36ec65310e91b56a8e84350132505c40246bf899a171435346b98d4a40a235ac47f1c0a3fec8489069007a026410a880710ae08c411685f705ea270c7ba46a7899a52448b984a68d271ab47ae468b886a10cc37684f710f10d869f4922106c2565a342c85f2aa2394a341c0a3279d1a06352911c8cff1e543f14667899a02c4ade880c87fb075415b9250803f007c1fe4637803e1a2a315c01f2dbd18a600f8fc28c4b007c8ef4143803e050a13ac01f04e9051e00f8146822b007c08a4623803e45e230dc01f267d182600f89b68483007c12045ed803e325a2efc01f2611176e00f91ba8b8b007c39c45bd803e500a2dcc01f2841) (ReplayFast.packedGroup 6 0x11761a780e50146036c22e85d71d9e1ec43528ec48f63011c3d486a51b0d175e22e834f01ca028c0ac80db084201bc2eb92ad0432206c37586a52011175e2eb86a51ff1175e2eb86a520a111761a7815901b6029c22e8ecf08fe039405180db008e1ea46c1445d8c1211fc03780e501461084023845d008e12ac2eb904b0f6237122ebc06f01ca028c2c384210bae37321a7c159038e036c06a87ed044a4cc40698d9f069e3d623f6c0d3054703541518ea28f630a14b0242a381b6035421882a30f621fb479588c91b191fb63d8892b0d4a36823d8c6a51e8d10c66cf8f3712563d12151c15901b60354053860905464ab440e88090862367404c88c8854701bc79e8d8f1e4e0a8c40c916682b3036c0ac45118ee255020acc6ab02b10da63f984912a6d056613481591fa9084601d82151079056613490690bd6446c0ac826904220da2225c03b01ca028c3d4421181ca028c70282df007601bc21092ad103620743f588090422023c13e844b08fd0fd614283f501310fbe023842100de1b9c24886b882b3056413490b8874f03547a142698f6209a40ac83a707de1aac7f143efa662034c0ff8fb31d664cc40c992b909ea22f415384ab00de1a947cf952b103a229ca6b852b0d66195c7988fe0874f0e9c07283ef0a221aac298909d289620fc40f92ad109d14c60e296ee874f015c40080db01a60a9c25581990ad610841d387ed0a62206c95686a50d66195c78845318ad6235434186410a611fb676792b909ea22f435287ec874f12ac8268ee505330394051842100de54ac40d883b0d06489ca258299074e3752400c1c52c7d1ec640087b101a63aca41ec28501320bd449f480184d21ec406d880108fe03940518047042a1a84413c0d31b0520060698ece87eb0bd41fa88068f63036c3d847eda08241d4837842b085e41da3d8c8650a221aac956881d1012384c81a847e8ec7454c451915928660af42f2862d11f621da39ac81b0dd7011c9ee467d9256401a32ac0bd11263792298d3312572185c0c984f5254628da134c26911c2035479080d502b215ac29886ab1f0114c606a8f57014212ac21093312572185c0c984f51e864ab440d88d510ea1664320876288633cac04c8d9284d3036c134843101aa3c8435280d51b3a1ab429880d50956108440388050d06228c3208aff0c4e3a8c7c18f85099e4e62298c09908fd10c606a8f7b01aa2a2c45d8809086201ac6ce443181aa36749aa847e87d710c4545426981b609a2151cf1725b23d02134c6ab02b2035403081e304d23d6479b82df1e8909a63528269007a11fa134c0d504d22a2ca6a85d51f0603547bd80a705461b7cafd88268547195c05e80d5014e19c433987b10552016422386fd075a3dea134c8b71176454c404915904cf0b5ca4641e381aa36720acc6ab02b107369d291592866535c1f582690272078c466884882b3099c0ac81cd01a63c0c11288c920d1073606a8159039a034c06d8d811b5a039410c8dc8839b036c6cc415984ce089406a84ab09aa10840ac806b007e07340348531258a225c450889b1146202c45d943515fe52ec04796170e1e04d40a782650baa5b3c75a8199054514c626a8069069f3a944648f44839b12ac01f806b08424cc40c980d3039a4b1427f8897114222f4451880b0a6250d457f94bb011e17543878135029e099415196cf1d650a8e962889d22fa20b444b915109fe028c2b580e5110e19ac93992270b32044ca9387350dd624e20e6c225054e4cc40c980d5117e07344648f16839b12ac210834f01aa232429885d51e821a9442e415984ce035426a815900d20a8c0e68eb50d4a599c7f495b71fbd0a8e2b585e700924b1427f80e5033219ac44b889d213a4544416917d038a0a8c91381132a3e16622f3c0d51f01056606a93310326071406980db0bce362c0ac8d792cce237c43845e78bce4b1427f866b112e22f46bd9099156a56dc6ed45e78ad635dc6c884290d4a10ac6cd8da1085e368a133c2671faa200403582670bd6135421080a301ca179c0348f05204e175e32a83e10bad179e40082670bce17ac33e80d31d7d19f607280a300d610841f0867d0baf585c01f806b0956459c14286a50d5a20149f185d71146085c10988e52cf6114a35cc19701ca028c10a83770fda20f4912467d8ade1084051806b07c2585c072803f0956459c1428807100a4f8c41d889910ea228c10a84350c8211442fb86730b620aa49b18197207d179e2f586550bce1ae481186ad085e40aa2f3c0e5014601ac21083e12c2e5b3c01f806b0842547421a85e70fd608a4b5c86d48cab039401f85052cce076ca8e8107177117ae06a8f74869f15ac051834e8bcf206c452959e84cf2004133803f00d6179c96288a11016522404745e781aa3c82133c03f00d612ac21080a30bd64b1427f80e50332221c9398897113a228494f9151114609ec416880b0bce489c229845127161cd41f382990e1a19f41338135029e135c32a45eb8bd6238606988be8bd710a429886a5023e1b542f5450580de141246fc8971af22ad4adb8db49197105c84c480181a6200406d8d82917f0354751487d81b636c2400c0db1001086602486a500de028421092ad1036207444c87eb114e526421a821504322f64a19485d9e8e10bc7a448019c0a0354173885c88bb4ab410a924c839b)) (q (ReplayFast.packedGroup 6 0x11fc9fe8043101a2b948a98469255a41340299357246e13d45748f4284d314748db410d801e3a2c073806f0142003c21086ab00c211fc74a8e69021a3a4430d8e4700a63194240935702e647544458e370bee008407280471caa0e9c8e6410d801e39a40298e9518ca018433d810108d2475491b860d25321df43b087950fc6501c085c417055504062e7856500de0284255842109b61ef445c88b711aa215c8a988a3018a4e94956943329ae0af415f81dd0ec61c342f2852d0d621af4397862d0b26165c47c88ff139622cc26b85070c06042c08681010fd21394141822e843301bc8a988a3018a0ff49d242178ec24a62108c6671c19078e96d88b882b3173c5724111801e35ca073c4d5001e035605e80e0801f036c007846b08de3794234888f01cd003e069821102b20444073800f03764cc406a95550af2169499d80e30d5619f477340d581aa078a108c0db01a60564108811101aa039c007857903761d3410b85a309ea1ab47758d891d8e0124a418432842f1ab475442118222039c00781bb0af203540f189090d563b9c3ed80492539078e3558ea48223078c00780e7037615e406d874d02b21ab406a80e7001e06ec99882690cc202842bc85a3037a169427a90a12676038c10b8219022208448054217a0a6085c6e942699e76368c4958f4883c7036c05e815903c61aac1348299044a431c464907284d303541518d9e83c7056406a86ab03c609a414ccde70d4a386462080e7001e590c0dd85790b4613d42858517293216bcb338e0e84d3039c00781bb0af2168c27a87fd042f5b3ca4c41e389563cdc7ac8d9f01325b4c0e6c6d52b390566073800f0376483208fc76f1e09039e0e686ab02b2047c07381ad2662446a0e6c11f01b60efa08fc0db05e6047c10b811f0d560bcc07384d504d2034c0d693310e723b9a08fc6ab05e6039c02b80d50956047c237846b1b26379c9988801035a369c14c8dc4823f039c13481ad26621aac17980d5023e05dc35281cd0d4a4334aab881d22a6229c45b94d7151614ac35690c10f02433a08fcf591b3e1a9408f81e285e7036c17940f781ee0642179c6ab01ce0bcc234846f245e384a1dfc46f1c09085e069879881cf085c07380db09aa112471943a784fa569210bc0db01ce11bc41380e708d201648c3846f01aa02f405086ab1b3a0e9c10b8db1100211fc6e683ef1bb1085e10b80e51b650e9e0d68e270bee11fc6e68e13255a0aa440d83a71bb10bce073800f035a4cc406988350d56039c00781ad266241cc9569153116e2a2c3569013035a4cc489192432255039e07380d305e63c0a188cea71d42490c75442f381b611fc06982f301ce03547518ee51b064b1490c809885e7039c06d80d31b06035407386ab08fe034c02c8f0f10023a8c76d82111d9d078e3c78f86839b4b1444b96670399039e35580e703c6003c0bb82f301421a9481c912101320fa44028a8b039b454c45181cc85e71a94043847f06224472173c6a51c31078e07380db026f1a9470a40e7826e039c17381e320d60b7c81341e38cf6003c3718a8b0d5a41cc16f902f248640ea09bc0e70cf604da08fc67b2d9e047c35692c503c504de09b82f3200224ac82442f38bd60bcc4648ff085e701bc050842105e504de04380d50caa0efc09b88c881cf003c0d680e71c4e036c05080bd01aa0b9c7038d9f1b9e0ab410b92ad01c6454c57888b71516383a173c0db00b2200443286b483c73ddc7c48a8b24863df2073c0db01aa1954173847f0d5a039c92b8e1681cf1ab4213801b01aa003c06d865505ce195c0f18049035a039ca038673267617dc24b85510869109e00780db0caa06b405d80d505ce2004073847e85cf381c1738dce81cf078c33d82ad0f6e01240508c331b92375c08892ad0dce085417a80e710362074329842710ae229c300849f04590fd64028f34874f215cb16434f8cba24c2172c65d19390a8e11280d51eb23a9446483a6801f1aac0078fe302b2071c109800f1fc6034c1728159038e4cc400782a31d660d3c49588c91f190d3e050806b08423e5c7c586a505e70f8441442e5801e21f2109ce2724f619bc2d44111884201bc10c92ad0e6a36e2007c159038e0d3c069800f2662179c78781c72662555484e819702220ae49568377103620ec42f849c8223071c9989072801f034c21680db001e035410980e50146085c01d81111d861ea47684217884236fc6e78d85008e0854956806f2499084e2188ea4801f034c007845d0426112c23f421381ca0164a1d82131d763b240cb83f4842710b4088c47f0076039405184ab01320a1435096d3100e2014a5382e5042e084c0498857114607640eb94330e1a18b447c88ff1166135c179814f045e0444376860288bb034c06d845d1b060394051842100de4ab440d86eb08fd117606d8dcc801f036c06980d51b3a3d0c007845d0d4a3a9a22ec92b0d4a3ce2007c0d51e860164a1d80a71d4624ac15c8733001e3ca21a7c159038e029c22e95552662034c84e834f1dce413c956914d11850d3e1a78159038e117499880d301ca19f683982191e1d1176069845d069e039405180db0f62379c827867d1dcd1ec602487b10fe61ea414287ed2d723b423f9cff711923b0a3f6c06b009210843d483e110523b423d8c8c10432361222ec0d308b9175e6f1952f1ba9) (q (ReplayFast.packedGroup 6 0x42020abc6a502ae11042838157085e04042f5860104d23eaa300d11b020200c40ce8165119e3f8a2f5c50702ae10bc0808f810346446a283c50702ae10bc08092c320e5141e0ab842f0a0d179e0da852722b5141e06b8f0e885f155401843fd93d2068cad9425f834606747ac89b11f69055e21790c7085e0ff4030803100a21124864865701ae3b94283908102e6179c7ab81c302ae531c12f930c8bcf04040d08c468b771ab4865450799e250e2217c507085d16a65b49072885f0ff426a842f08d6040429787730d5a035c78943fd8b52431c2d483fd020200c485c86ad219616ec7ab92e7209a42040d392c28b7704040d18c468b530ff4283d3970201109e5b4906c87fb109c26a842f189a195c0808031095611ac02280d71e061ab44128f131d464b9c76d81a701623984576880d102213d48a888a311360ff2217c739218d10a63bf92d486870a94a844233a5321e8435d41018d56003c74a8101046600c4007806d05a71d443be41578ada247428c87730ef20c1450b855a825b1e8409641118b9e563a080c10102ae0444355846f006208940078e6911923952080c00f1d1604440ab86ab0466003c74a842d08de19ec00781011d221ab42178e9882af1aac007834302223a2c0078507046600c43568d731d2a39a474c8173085e3a44b3382d308524b140ea8e471c6e233c0d5815714bd141e26a844916dd0d0e00780311ae63a54036920882231aac088426f8a3a5702130c26f0ebe4732088c00f1d2a044400783431c4a3a2c23782330cae19ec0188225001e12ac21084d118c6317c7348e550d5a3a6413096171516141c74888a50f362662130c0a5007e01ac2378031044a12ac21088b91176226422e85071012547421a8261011e13f427b8c048b2f1da41ed43438222003c7128e8b0062185c4e1800f1c6e08cc26880a900624ae428d922f0a8613d430b846f0cae003c3598671054a17143c18e5f034a22f40818e9082230d0c08845518ad656fa296c01b29b1141e052803f11321174a8e868b0b1221d2272c65b0f75135e32c958c893f097480a954a845708aca46449d82a2182a22ec5690db9114e9bf843e889f18244ab936a889b1464463887888634dfc4e1422b84fa02220e6c0e5032e044a086c1c91939039e6e58ae91b1d026678790e9224500c623f822b006211ac007804b0d4a1ab422684311d2e35cc74c809901ce073440388090a56389444c88bb086610d427a85f72c26043474541cd88d612ac0e6809888631aac218444d8d5a1a94018804b08d61aac115800f08623a5c74c80d71c4a10bc7489667086610d427a85f72c263a2c21492c51c8e46dc71b444b81ca1412218c00f1d290d0e00780d71c4908ae115847e85e751644088809101a228c23594950fde1bb4355834325e108ae11584310d4a00c423586ab00c210b426a844925c24ff4408880f292a4e5c40488b909ea1ab41798e15090a30ec6c18e051c2e20945458d9d1c1a05a40af82a30ac21c9c9b8443180621a94115847f0d564ff44068811272e4544451889b0d5a0efc235949509ea4e5c2558aed084e195c06b83fd88d612ac7818f13258a173c7518f09236e13343cd8eb307fa1a42213c0d71e210ff63138453089e0024295946703aa1722115c6a5006211ac355800f272e1fbc35685f7077e14bc115877f225a0fa632b8508877f135439c42f389aa01a43ed403185e611fc9fe88150fea00c4aa883bf209900c601890c9077f0bcc23f83bf27fa20348a9893d102a1fd4aa892e11b9a035c76743bf85e611fc9708031077e1be488e43bfa5c238549fe880d22a2454c356912d0d5644a40298d511aaa1204937923723aa3e0c27a929b0a1a4dfc5748761224a4eac3cb874906e6489c7f281f70f923c421d3d2e50542035c43c42f3806208ce0078a2a81cf12ac04c9287286900c6179803108fe039c77292e101ae3792018c2f301ce11fc01884410a2a010c25592e10dea30ec61c80a90d56384c30486230e2a15dc2ba937f087e11a457285d32c26385a081c1f327b100c623f93fd101a454435580310902014c03080d71e1e31bc781923726ae475427a850d1d462ba49bf8f090f42133430d93ab1d6655942e540318d56018423f92e1001e12ac6c18e051c26040c2348030820702a432b84d1260a30ec23f93fd101e22e40218ae5151617547068e172bf64eb4b3493de806302a432b84d1260a158c9708c3b27fa204c8be800f26ae00c46ce81031c1a57ec21f84f5257a1662081c0a90cae1344982856327fa203c45c880d1162205442d92e1008612ac21084490b9e2ba454584f5087e17dc591878b1b9a16ec10a844d0466040c95f42f381ce003c2558e2508fe31946308e690152134406b8d7308de0264355880510123a5445188bb0cae4c14a1a852b021a3a2c4b885770aea391c9bf91f51c6e112c72a410d88de003c5458e910d5a07cc9ec8e9881cf11fc073810d25c24ff44069153255a1c22086c47f01ce003c3ac8e6901321aac28a8971100a3a543ae8e4722a6476c74840e7821a039c23f93fd101a454c9569068853320349244283834e569a073c10d01ce0a0c23f93fd101a454c956904d095611fc9fe880d22a64ab435686ab22a601bc06282b720de0a6483b82a38cae245a14cc481225623c43cd82188507043407384ab0b9e) (ReplayFast.packedGroup 6 0xeec10b80dd02010b8e2e282e30f050eee10b8e24823702ac9c084a6822b087c02d80a91c3e577412d8115022e046c41c43118be600d4179c4f101f10b9ea448dfc84bf52246b9421781a60364108c00f1d01040e311801f0a7904060078efa81cf11b404cc03f0dde10d2018c33910d628fa007c6ab01ce040412f8061001e00c404c810303c7070c0b4805f0a46586c8f58cfb22c218a4a6141038206084404c41038206446a04cc0991f3a040c007803121ea1a0204cc10101ce00e4030810308de003c01884ab03c64764572880d0d5a228ca1a95170a56189c10b911b013225c42d98fe2842f185c95c90f50cae135c69a911f042e19c2137c657054a1aca0f1cf7521ea3e02081c10101ce097c35581030202078c0d3800f0062426c173410383c604040d181030d4a3e0a0f1c0610206039c23784ab0202003c01891fd101a078c35288a31516545c3138f112252355489280a90c2e4ae426b84cf09ca4a62081c6ab01ce0404081825f84be4762081c26f0202003c018909b0206069c173c1672139040e1378031001e426c073846f095604048fe880d03c61ab44518a8b225650d4295810284df039c23784ab0202003c018826f05ce068c92483832bae203440985d5114645f4a1a95170a56189c179806102064ae432b84d709ea19c426d876118de4a62081d12302063c3a179d12b1e264ae427a84da85cf00c4080800f01ce09bc2c38f812572195c27a86b3054a476440983fd1d4645f426d426f889211bc25586171f020e0caeb91231e1e175426781f3225624543cd84a11645039e3558031001e039c234922f0621059e0b4826e81cf1aac0b380e7001e180401890f505cd059e35580e70202059c007860100621ab418886170ea2138c8508dd325864ce40d08da281cf039c35286011c29039e35583bb01cd0846007909b0061039e080860101ce059c7028a8b05e6010410840e781ce0eee00786010062270c30b8e1281cf22e44078101279a059c45b91531172203c0078601020200c46cc8d9f01664ae432b92ad033a36c427a858f01cd059e35586011c26059c01890f5001d059e3008e050c02384c018800f257213d430b810102ce11ac409917d0c021a9484d8d9d077638546c184db8cae188c98a867088d71aac0b3880f117200c4007860109b611ac2718e1289b712ac26d800f0c0200c42ea8e13054a14ba235c46b054a381a297c6170d6619e432b87750d4a3872271c617085111ae70386550c2e54221abc19d1b61059e355800f0c0204040b380b306ae42740d381a10336381c6cf91f71b610d5e01881010c02003c0b380b3279a426c95c8d91034e14546cc416780c2003c30081010062059c1ab8c41279a367c184891d1c0e06746d885e70c22270a1abc00f020200c430b93cd13860bce3008d9c82cf02cc080400f8d56059c00782f304bf0404035846f101a20448a9880922b20b5c8e9400f84be431c12f82f31dca04040b3846f0956203c45c84db101a228ca1a806b00722044404808d026a474c1ab951704ca097c007809f084211ac07d815309c620bc29788f70b5a18b42f2885088d7059c23784ab001e040440788b909b6097c57a80390c4611ac7ab85790b663eca297d0c908d702a430490be85e7059c8ec810084bf040412f81678cb2059c17981010c022da446041678c020bcc0b343118c02384a0b3c4d50d56059a179c00f08d6040429787730c02047e3568e16801f047c05e8601001e2a3a134cb691b9105669618dc4823f0564080811f04d2056485c810105e611bc25591fd101e22e426d880d114650d42958159151617543528ee5217e432c08190c885e719640acc1590202097e018822505e505660ac81010c0211ac25586671c09056635581010c0200c4112815905e638120acc60109aa182c0ac816780d236120acc10108d6027c21084ab285a2034730880f1172585c2c48851008a182c45186e11022226c3008031044a01c434586531b99047e3558601020200c41888193023e1a840ac90bb1bc21f0c152803910d224ca0acc19300c218040808031095606740b3846f00721ac412f815921811ac62378101006212ac15292e71266202445d84db0baa19f47dc416780b635f46138da7015207a497680ef119e125c1c2815b02ce09d613a80ce8d4342e4b3981008cfb05a4467411f862200c426a867d023e0a9435086b10cf21dd435ac6ad223d1ac623581010bee4c8a350c031054a11ac30081010fde19542fb95088cfb040423584ab0ccf52542c68aec86230c4485c8601020200c425584d508921964237806b23fa204440788091172474c26d85d5090a432c8638417054a0b6c5ea46598c023792188c101006211ac73084f52b8600c4080860108d64cd42fb822509aa0c4408f82a50cf21dd417986558d5a382a305c4ab08d60404a16880d11461b8440788b91022226c40493351cc2027c0358d4516050c46080846b104a12aca16880d11461b8440788b91022226c4049151266a3984300809f09aa112424286a506223c848ba8b031b390c46080846b1cc250b440788b92c2e162c54585d5104a12ac40688a30dc2204444d8809266a180404f84d5035e0c445b580690eea01c45818da28c070c240e094868c031aac0ab45eb901e217c56d450783921034107442f8a1a48da134d0b9034e)))) (q (q (ReplayFast.packedGroup 6 0x195c2a394b325a60a44197832906560d9408d818f03fa507410781d30ed219fc3f382051d0e3dc4780910926563f42371ccaf0c1a184c4b584f5099211dc22f8e5900f2473c02986570cc2018408d818f272250746ac81730a76473413e829106ca2c4410781d30ed21f9c33f8205223e1f9c2fb86e30dea40c45748f3a8deb4ff48a5880d001608548a98fa31daa4b64838467f8992195c33f46e38fce1df233fc31123f1098602690d5009a437c330806100a6195c33f84cd02e6120490492370c1a0984ad6929911161e84010869b1506473233fc66100c201340298d070dce120490486d524de48dc9bf84f50dc61ab437a87690df243ac20b867e8df32ba47b046f5a7fa204c8be90e50b9e15942ca86ef834e421a373c04d1ce91b8e7968ae9201d1b7625684b11de11b560298481085d1b3615c86bd86ee1af20adc05b061207040ad9484822322e446a81108d7b067c42081ef11091aee830804315523f2a35cc37717291ac65368e648d4f011455446a1834e0674756468baac600c43d58b2285f301d407a803484e70bd417c8f4b04e62042333c7751951196601086088ca3067c48343699d623b6476683691d3d18fe8bf840a8c6f17144f8462d8cf24fcc9ea4369814a0da22d3c5790c4512ce27f82f51406044a1b4c047042a0ddc35c80e506d10eb627f8e9c873b12ccb5541018086010479740d18a0a24d400192ba809b03440809331038e0132109c1690bc908460cf8e408203040410840d1809a04040078449042603442bc86231c460eb41ce43b785661c143bc85a681a3034423f43a39c6612145d440d18cae040410980d10422029c2de800f01a610846bf8eaf1df23b2c035803d050a028c2b783a305420aa45e08e9d0bee5b321d1ceaf211e21e435c8e9c81a3084c080800f0422034477d42138202003c22482130c7e08441cec1bb05ce0a4c2bc80ab0cae1804a0a8971037a169428b86371c66423c1598ba716720e8c1ce8bad076e2ea2109c0bd0cae194410985bd07df029c07042138ca201bc25b800f0842112430082131bf640647b4803d0a7a417a109c6510202195c224800f0c0218b4108821307dd1946080863f801e036c74043ef801e0fbc6fd9019215a11b431f43ef8ca20fbc32ac2a92ac10fbe03784b7017a003c210908f10f20fbc6ef8fff208e3d4c329c03d0a790fbe037800f0ca64b6440e880907de13847f743ef801e459c6cb83ef1b8d194e037800f1b563e3c3988f9a8ca3003c73284b7001e39346b68e41007a0a1423696048c5b064c0e38d6d1c8231547184621832a066c78e43498082534a080c621069201340078441020242ba314c6710d9a1682297cc6716d2331a080c52f0201188606b83488c17188c2bb87510c1e1854a9845f3855634021a4c349001e17cc9718dfc8be7003c6fe806b0692010c026800f08921804305851512e2321484785f308d24d54403880f23fa21cc0d08f1c8be7003c28a8657079210fc91b860d0c2600642de8d1722063f2c7b58861229e188c77d4349801e0d246fe45dd8ada24740b485190ee64c421a4c3490be6013433d85dd0c4202b4070462188da003c31185630af23dac0ca8e6109ea32148478fcb20c20ddc62e45dd88da01ac33080fb0a3215b448e8169148a1de41748cfb10c2516491a9323292a177440682810dda228c89a8605118a11521a4c04d0692182e00790ae8c0314642b6891d02d2291467d87670ee60ba42ba82cf0ac210c621884848a4f149c92345f38b0e01322f3d4f9246917961528603005e4a5a2d9c0ef03564c622d6c1f5121d149e2e285268a7b0a14a9587b50a7a20722c7c7710d4d14f607e808a875b035c06d8e22820f041ca8d4235837e4cc210bc4851695013600790fb009a085c0078235075a11fc830800f05be036c6fe43ad801e085c11a804d00b220040538657245e185c95c909b266211a451b851b1ed60eb40d6906122065b8c7e54235809a085c0078211046a11fc9fe880d22a64ab48304235a1363dac0d192c320c1013610b800f009a084411a90ae8a5f003c11acb6920c103ae02780ef03564c64091835d041d013610b8657001e112411a90fb08fe013484780eb01b638ca075c00f215e346468a9061009601bc25b80a1084254ac15c86e7042a206c40e86510ca61fac42f8899114e0a6c21992c529ae0ddc27e84f701d5013600790af00de112415488010ce601342fb8dfd1c660b9c04c426f9256418211ac00f089243ec857933100ae200406d81bf035a423c7198f6b0cd63f2a10bc217001e1084224826f08d2163c9ab922f21f63bec7b5847f0a7a01049248dfd05ce204403588090a5e08d22c7c26f001e11242c78e3284df085c00784491df616b429e8dfd00d609bc97e847e84df085c0078dfd00723bec268865701524c142b190fb2136185c95c826f0ce213d41fe80b10e96227a29ec0530902482491b850d0a7916b63308217001e43ec33d8449215e01142d68dfd090a01ac97180b1292a48d4991880d102213d427e82811146202489a8f35211211522d6c00f0b1f035c77d453d8cae13443118b6729222c8c3a093ab27021612297c0fd20c1136eab184da8a4716142f984f10069138e15c8b9289b757a42c286c70c4112ae4ab80892466501a237c0f101de1612235c85310dd0eee8088694842f) (q (ReplayFast.packedGroup 6 0x514c8784323a64617dc130c6ad04c10bee0578ef280cf03ac03380e085bb15d42bb80911f650a6e2ba857701223b9213fc4c90cae129c30485770aea09fa033c4c90152001c33080610cae2c5403384692a4211c431185750aee00f48ec881510b64bbc2fb937f2cba4132033c65700ce0a1e338877f07d1019e2fb828500cd09fe85f8091a6fe094a033d2f925f5001e23f80eb0122381407580d5000e0244143866100c203ac0338f0304fe11a4a9094e509121ad213fcf03162a02a4264866100c2195c60190b925fa4c1400586ad2296447c2fb93df08ea1d84a9092b680cf02447818287000e024403884c901d601fc2388043180634cc9fe832125fa4c8c40a94950296002c033886710b613d411682f1069a0424a048f75105e20c409394ef0f7e4acc1c082b7080e0b72057c06525f9024613f8007050e02bc04880eb0086173c256866100c22b9423486ad2a4253942448e1681230a1c00380af0b9e12b42d58b150152010c330806107c211a4238952129ca0a149fe88150d5a216c26486570a6a14ec1709077219608c498285f7012216142e28670815f0a1c07580af270a3832057c287000e0c8c9c285d5015e0adc0218d3f291234ec83793fd042a205426c886710b61fd419092fb05ba08b414d835305f502be8b181d503d252247ee84d9015d0c8e1439385050e001c330806108ba0adc83786ad0646449c234952129ca122629a853b05c11176075916303fe07a414994891fba067459f40af833a15ac0574323808608548ec8ae509122052003ce8b050e1984030827f000e11a4a9085bf29c9024608d8583256d001e2848323050e03ac54588bb101222e42e784ad007a522414993550122002c003800d00ce515c22e8e6908ea2eca22ecc6318be226442b8433086a13f427b85e11caa117411686c1106e5022284c28704fe4e14748448989124a12010c90108ea005c010888a864703ac6b94287850e013486f42878dce03ac1438323085a11c438285090baa03ac02690e50526121487882850cce2e5a284c0eb050e0c8c238842d052612141428bb2864709fc373866100c2013419187150baa1422333c667055514260548657214a341c87290f12bf6199c284471581521984030804d0cae429468390e527fa57ec30d88131f7e45f495e8c1c86471b9c0758287009a0c8a382c5cf095a0f860218ae48647173c2568043214a0a149fe881515ca216c23493571ec21be427a843f0bee5124084822e850f01346f8427f81d60382114c3232069077e0ed85cf27b50776238841f007a019405085cf15164f6c45c88bb07c207740ef88991012547421a948d09ee0a1c13f82290ffd1a4e02690d481d7035c075452380124d021d3c547239d09863a890f081d7036c075413f8a461614276959881d703ac09f939104c205ec1d385f31d010986075807908f6473c29a853b1cb2329c9c8813f0e0a098468b82e10d263a0487d910f22063dac2b285d1197d1c2691d88d70871098609f8261215d1c16075807908f6473c29a853b194e04fc130908f215e345c1708e8127221bd687d910f2522440a347c4ff0d1d17ce77d91031f96076c68e413f827e03ac330806100f211ec65391cf0a7614d417083fd8d5a3c4a09fc0eb027e198403083fd0392132423d8ca708be32721fec0eb027e05ec13080870be64e4443c877d07fa516440686ad0dc73f9c382819b21410ff67d987150ade525a09fc66100c203ac03c82610dc604fc1fe939108f6329c8e78e590a7614d417086f50d263c0c784966d1d451a4e9c886928deb1ab477543fd8dc6198403080eb00f20ff423d8ca7239e14ec29a82e10dea1ad49c8847f0e124ff2397c19d2a0650ba37ac66100c211ec6538079239e14ec29a82e1272208e435a86f509fe2ba4356912687fb198403080eb00f209841fe4693a28e070411c829108262c4452f413f8dc603ac130813f0d261cbc781866100c201e49c8847b194e473c29d853505c23b6c78492911e251cbe13080eb0dc604fc77286938cc2018403c8693272211ec65391cf0a7614d4170872f28b220348488fd5222e59d449a472fa7225164384c80d0d5a3f9c0ce87059fce24d489346938cc2018403c83fd88f6329c8e7853b0a6a0b842dd413f8dc603ac349866100c201e49c8847b194e08e48e7853b0a6a0b8435a804507fa02d4409880f22fa22e437a909709fe2ba484c813f224d1bd63568f848d271b8c330806101d601e4130939108f6329c11c91cf0a7614d4170946f217202c4409917d0d26068c84090bf2b4e432a371c66100c203ac03c847b194e473c2dfc53b0a6a1df4170c4c908be39648df82e11c6903ae02690d501d601341308e75214a01342df952f03921dfc64882a1037a169427a8563292a528c8728fbf297e246a2dfc5f30d5a43c2075c04d21aa01341308e75214a11fc0268ef321be12c435693fd21e220340b988b101d6199c20b877521ca1f8c2e785650f1616fc0ea88ed297d03ae02686ad21e24ff440788b90dc620348a989bd20ae01140b982b91552526c7df81d5248603ac8728f6109fe1be2371c173008a195c412949515163d8427a90e5009e451433389171f7e421c15b8aa920ad098622082608cff21ac344426184c211dc03c950b04c21b8c4b5847700f2473c657860d0c26132422f8e5900a6) (ReplayFast.packedGroup 6 0x36c470b819f0855057e09f89d101d6002c09f8dd91c0a19840308007014e4cbc2bd8771162a03ac264956f0c5e1b6c31a81fb0c36543429b846902be37946d8866b1b39057e28f815f068a1c940b7855a827f03ac005813f05f60c1e6ec81b59b0638346d884e11b9904fe3308061036a03ac00582fb1bb219840308007027e3fec6f28e0d0b9e06b4053932f0cae0084a5881a505ea13fc5ac894f16d904fe075800b05f63764003813f023d0ace4b29587071904fe2648657292206b414980a7265e16043308061004204fc70282b30cde1db41108c3685674f7c93c8b42827f132432b94910b06501c3b68c37056618bc51f8691071a1f5c5e24021899252440d6805501de05a49939319186e0cb431783ba80170bec00584c90cc2018432b83b90042195c00380a7265e0bec00587710cc2018411484c9077215ec29b94892b3204fc1dd85f70c5e19c436d92890de6156c0b1830383ea1e942e442298992195ca4880a7265e15ec3b882a30f361a44446862f05921b6c1f9876d17be1f7a09fd6d70b7502de1518a7f27b1002e003800b05f602dc02c937b0cae198403080a7265e57a4264813f0102020c1dd845b27ca13a42c287410d2e0adc17086ad1e263e148938fe728aa447a09fc4c9027e1d0423a8691111a473c9bc8147062102de18184c90cae0bec0058007014e4cbc075829309b619c49f985c50b0a13b4acc83bb016e04fc05c806308b652241838321083e11c4114935506d21ed48344307864611c459c43038016001c053932f0992195c02a81bf0606136c33843038b8a0b8c2c2846f0eda13a4930413f899204fa0c3c1ad1c4d002e003866100c206d400583030bee061c381870124420c1c190418785f6001c053932f0992195ca48866100c20c0c2fb81b50016064c2bf803d01d630dc2f48a3f0d2204141a9866f0fae02ec00b8055281e118c159854b08d2083c0ea8187178a4264a4784ad294e3b6a1a9c0a7265e15fc2648657147e1a440828293060e0eeca4495991cb215242a187e7168610147719049096201942e14303800e198403081b50016132432b9491014e4cbc2bf867105f6088461b876d0dfa0d841818321a10242e40d28f5686071ad4114c4710452069496296cf1db508a675182291ef5002e26486572922001c053932f0b0615fc330806101d60c0c3398c190bee1bec3a58959052630dc2f48a3f0d2a1a4464a87d706420c1c005432180fe5484162940f0a86152c29d8361068a0acc1b843038992195ca488007014e4cbc2bf866100c203ac17d83030bee48cc190862f186e1c0c3809221060e02e4191d489217e12b44bc803d1dca41347ab80650a790c8626483bb1cb211a44498307a9125b5a181c2fb000e132432b9491014e4cbc330806101d619c41108c370eda1bf41b0829301721ad42dd82850d5a2b2c59d4221899218bc2fa822107750bee06980068017195ca48866100c2046c61b85e90d2a0adc77284b100ca031440d88d5217e102c85c400788fe001c026800b21a90b5e61b932e801703ac00580e081233bec49a910280cf3b2c49a905e8017024400586230aea15dc58a80071a2e4dfc0334091800e3a04075809101c10b4e2938670812303ac00380911bf90a1e0e08302850701fc97a409180162c540038d1721f6476440a881310b645f41698091000e3f2c0ce804301d60b9c32b8283050e19c42fb8cde850f1d2c3ba91ef221d0a0e0038fcb01d60a4c1738657211e0a0c8878919050e4182169c0071a2e06d4005c007001642ba143c377055646645ca41b588ea132432b94910156046c9828671088610fc00b86fd08c618bc61b40918042440a005c0071d0203ac07080eb000e002c68d8d1702f6132432b80a90c4615dc04884692a4248c44988c910aee3f2c14982e7211e0aac83083910d710246048800b800e3a0400380eb1bfa001c0058efb27fa019440a880d0fea454c9999060801703ac00382e7162a01fc2648d1721f6476440a881310b645f400584692a425394a8685350a76440c2b28287211e0b8488785d1197e3dac0b481c123da2ae42ca85930bee06743a58fcb036a4bd436d93710a3e0c1c3928706850f5434a7295211a2e122437a400ba3b2204444d8809102a216c03f804b0992546c1909355104a13d40a5800b1ed608b41788127050e0704847428783564acc15b86ba84c3476497d880d05ae5a32003c00708fd019e32b8286800f03ac02680671be203ac0338d73000e05ec03380eb05f609840218d831b624cac16982a11b39098605484c904c211a422f80070cc2018432b95212462188c2bb83230ce211a4a72845f0cc201840c78c90864702a4264826108d2117c003866100c2195ca909231055619d217dc0eb04c2001c03384691c1a196435b426181d6098407042d3816220346c18db129ee3762130c00700ce03ac58a86230aee15d4130866100c237949bf8751023d098600380918cae1fbc2fb96d107d1019e04880670dcd024607580e1000e019c1308b150c4615dc2ba866100c20244734426180ce001ca4496d70bee0b4a033c067000e198403080eb009a098423484711c66457468383531ec21454227843f21ca184c30688610c463bcc8a789711f7d09860338007009a0c8c130862305f509862ba85770cc201848528d0726fe09821a9d0a51a0e))) (q (ReplayFast.packedGroup 6 0xba407081dd8992195ca48800703ba03b41a293710c6a1a520eec0a900b6123c7a681dc82d7405417f82948293001c02d903702920ccc1704149800e132432b949102d60e1480a8381211e016c81b8661182205a4afe957f290e049c108802301e235648cc836102921bf42e286da870b001c02d838482d7016c0b5828b051a03341a282ef22ed033603c80cc82d7016c996825b005e0874091816b26990e06003805b206e1984030838105c30e1c0b29487005e03c412d809b05c10cee20895b107ee4f0a170c16505c2049a114cc01214208a40a442e18cae13241c1832b06765244170851f0db6297c3d195b10d2d0e1e195833900b60a541c2cccb04b50e0e20183ff0d2d0e06003866100c2132432b949100b605a4afe9487024e4664011802f01da03c412d92a506c20d4e1a9820e86d308a48504353899235641a94361a92247a420c91bf05ff450c17f43538cc2018426486572922001c81b80e1040e032c9e183210fce057419886ad04530d4c1148e8e86a7069c0cd8fda86631f9c191c6ad21410c8637e91c282bb1f9c5bb90a102930e1c5ad8b5516ba1f145a940cd81da14ec0ae80cd02910c462fb8b20860f3a1c8808f71212e42d217dc2fb1cfa069471842fb834e06847b342119f8e084473e42dd81e2143c094429b8a1e54a213fc03712b21714015825484df2d3cb4e8b468017002c6ec4229833e39220eec05b091e0d149a5853b23a205220e8d5491c72069474741b983724cd486290bd1eba06ee256838283733a4c7368e8f1aea00fca6240eb81d6174c2e790bd266a3a3a075c0eb1d124cd485b40eb8baa3dfc749909721890086a9a934b239d002e2389080800f001c0058692800f001c01080a7265e15dc32b934901d621b415481d10efe2f0408fc11f0726047c19583f123820f6a08fc3d907ae0d748e040eb801603ac003802105ce0a4c32b9349014e1824997908f023e36ac6fd82fb1afe076c6e3841d243e2e0c15c8ba114fe0ffc3fc9598823f002c07580070042195c9a480a70c124cbc17d841d211e06e443c811e8373423c173829310f2071c59a8fcb06ee3b2c79f8c5520bd047e7e581971ed50086075800b1bfa11fc00582fb03ba001c010880100b2005c08f82a9014e4cbc2648469239e13b4a8584db0b0a1714641411f800e0084154886d001603ac1738293014e4cbc0dc857f0036016417d9103070a077423481bb1cb23b8482382c909c50086010847e80cf019c7cd4021800e002c68b82fb0042423c08f822921f63bec8308fcb0d9a443a0eec26f1df5047e01082fb0016423c8818efb20c213847e54021801603ac173829305f6008400380a7265e15fc005908f023e0ba41758333066a5a24b2a8c67198e344416480630976170c5d08397173d047e32b84c9000e0ee4053811f265d00860058d1700160bec00380a7265e15fc881908f035a03ac173829300420772062c0650976523440c80c483bb00f40dd90ab1dc2411c7a98065097606944bc853c837700f420f8efb20c23dac03284bb0a79008600380a7265e195c010400b88fe001c00586570caa0774075804d1be20134003800b03ba029c304827f0376421c8728fbf1de6138482b41bb809a077400380a70016182413f86dd01d606ec2bc803d0526421c7798065050a331482b8f61076e0bd44ec853c84ff001c311800b0b4e1074075804d03ba0a4c33080611a0e421c82b8fbf084a0ddc14283a283bb11fc003800b0cae195400380a70cae002c9a480eb03ba034c304830683bb001c00586570caa07720fdc54308cd077632b84c9000e1984030800b05f6029c9979349077215d42bb81dd08d211c413f829b05ba313c84084e12099077600380a7265e195c005934901d6198403082fb083a13241dc803d052615d42bb860906220a140ee889326fe1d440fd4311800e002c01e82fb050a03ac14986572692029c9978609083a5b5c2fb875103ba07ee0fd8ecf1f3e0cc483741fb850a24ac7848eb31e26174c1bb8baa83bb3b6c495904082df1dec33b413f8e8e0e3208fd3812505002e23f80eb009a047c6f8811f000e002c92b80eb009a195c4578e3321be0aa443680d303b9047e07580070016047c005813f115e001a09fc03d027e001c00582a902de195c85c92a1270a3c0a0b7c0070cae04fc0059257055221b40b78801002e31e40eec5bb03ba4b14b6783fc83bb00f49508ea282df001c005813f0cae029c26684a70af61dc4154866100c22c54ab7862f0db61dec33a413f81d6001c005813f023f495c08f413f800e002c45780070016495c35a80070016495c154886d0cae034c2dd803d08e24a8409f85f7071e1ab4786413f8cee1d2c7848ea309fe0442005c00b027e01340758df082bf0694384413f800e1984030815f014e0bec00580eb009a04fc02c81dd1a0e222c234816e83bb013400582fb1de505be495905682bf0bec005800701d601340af908682230444545415fa1be04fc36e803d20ae057c2fb8ef300ca0a14509952a82bf00f44e194f5230e13d4234815f151622f445d9489034a2024a468e9a82bf24ac778413f9c66415c4958ef2816f077c0ee400b827e14dcacc80eb0016057c003861b1bb2029c997857b0ee2158c264866100c2195c1dc8e05016e0c0c0b1816f08d249a443f855f0c5e1bdc36d416f9b06) (q (ReplayFast.packedGroup 6 0x195c07083f1000e01fc11484c92922016c60881dd02d20cbc18295fd0246049c12183d901e209541b28bc506a6423a114c6570992001c81b80210c2a5244330968f04060f643378251049e08fc07080a900fe0fc43118103006a13c42c2874104ba050407c91cf065e11a41418a17083608a2141c3cd0fc65ba430b806d1ef6445c41290be84bb038432b84c90042188c003823f0152094403f803509e240dc30a94910cc2185cb478203020616143a0869701961a4444683f107b219bc127824703ba05a441c84f51ab20dc420c8323050607ac22c825d06d25ba45bd8e611d250a0e1d2825d87022dda101c0ab05ad074617d908e830b0744850411d85661d0c1c4888d0d95008601081730cae1324a48802101c20bfcb49820322c60b140b140f789920384101807f22c61f8c3f3868d0a9a119a010c11d0042074c05581ff076e001c32b80f700a201e406b83b9030a0a349f996d504ba00bc1ff40f78992195ca4880f7023a00840ff81d3076e001c070828300fe0fc416288ad05aa4054aa581850c5a006c9e541858156195c0c2824485ab13240558637000e5a4c2648657292240dc2968d0d0322186c36386fd0de640142ad853b28e903de08e802103a602ac0ff820b076e001c81b935f0eda1d8416a805100f203dc04d926b083903de81b84c90cae5a6461b86db056603da16ac20b26be07fc0e98007206e195c07083f119ba5a4cb65402187420edc264800705aa0bcc146809b00420cec20d4021800e014408e828d0516132432b949106be0f34055926b00410d7e03c86570ce6001c8e78a43023a0d7c8ce8141048a26b4b0a898486bf290c26480ab0b8a4a242b042f3876e0e8416a811d0992001c32b866101c228a480a918b00fe22b41fe82f32d1e05ac1af8bc506450ff68c581e9041d002e005908e85ab0e841db811d000e40dc26486570eda1d841fe805100f2026c145953b239e10941e6842b05aa325472e869714fe083a16ac00700a201e48e790370cc219ec16a926b09110b563d782d5131a251c4cf87c1124e2434357899488570a3426494910bda0fc436d853f2285109626480ab24d610aa1fec3b70ec21db4264865729220e8408e8007206e19840708a29202a01fc45683fd079a0bcc35993f32d1e244c36d816b06be0d945e2908f00160c841b6842486430c8484742f381520bcc12243fd885607a417781888743001c1fe83a08857195ca48876d0ec230dc15995f2884b14d427a855a883b12248e743a181c20edc26486570742325472e86970196083a1d0c0a90992171432b91f9000e40dca4883f1115a0e84205938505c5102e330876d2d1e1b6c27684e90ab50e860f48aad0312160439d82ef234a14b20c2c18523f10e1e0a080348043008410741eb870e2fe45f583a117e500860f58020877301e40038051077110163e987c7164a2e445ff860717e10e6e11b839a87ff1324247819112ca0acc34b838905910ff6028807907710fc626483831a6d0f664b2958723310ee623d809c85e70bcc31143b78cae19c21d2c3b70747432c2388e1687371ab4847438796d62d841cf8b56870b1c9c7a6436196720b6c5b242ff81c2080c69b42e18afa5332163c51f024d090e017952483f71c5c422414989922c541dc411d800e047432b8243023a01e417f809b239e07ec27380070a8a052408c865709920d841c182c703560cac19d94910666064c81b93910912147c36d87a30d2e0adc17083850b3e091425443859fce3c4c9458e9883f7047403c82ff0136052432b84c906c20e0c16381ab06560cec0b28333032601e48e78007259640dc2648657272212242b0872914861b0c15981fb064608dc26c83b686470c8c84741fb83f608dc1db86b50d5a173c89341fba11e426485081fb0ba62ff21b0c0070992195ca48811d00f2198417f828b051a026c8e7853b2d1e0d1217fd14702390b4e5e186e517a108de11b8bf517f508de11b83a5073e2fda11bcbed07362fba08ec4c90cae0bfc08e41fba11e0d84848411d800e0e1c0a484c90cae52441ec81fb060a045c08e934b0992195ca4880e107fa4aca0fdc007070e132432b805b02d208dc0fd8f19070a536a0fdc00700b60e1c0a481ab05a605a41ec83a3023207ea11bc32d043a05ac12d41fb800e132432b949101c2082c054807f256600d415b81fb0d1a0ffc11b83f087ff01fc1b883fda51a4dc21f4c3e921410fc63f283f1211e12a41ff43f18fca0fc425490a083f701fc0fd8c7a8747001c02d814903560e1c16981690252536c01180ed01e2195c264816b06ca001c81b80e12566156c1d1869128ea44dc43f43a3856e132432b9491000e40dc1d1868d2ade50141fe83b7211d0ffe7e89067216a1a9c74343fd86620fc635683e99fce41dc70b90cb1d3200fc5544387866a0e1a1f0c88d05921a5a1edc331211d0f660ff8148876f3a0437a90ae87471f9c3ca92ce870f0ca463b43859e324d4c6ac4381acf259d47d4819d21210d8620586ad11a63a643718f1285c342647ee9127222e1af48374149800e052432b824305c10c861908e61217e22f485c43219d2222f474542e185c2195c26482ff870634dc07042e1800e052432b82e10487090c8a342118422423a121c2430ce50b4e2648657292240dc95c82d30ce2144c19083ed0d2d0b860038149060a) (ReplayFast.packedGroup 6 0x2c81b84c90cc201e40fd8051044a05cc081960b1ab208141248247126227fc395802681ef001c00c84c900f207ec0058657206e48c48fc85770aea54a433b817b022e091404d91cf0ada0502065c96107c10066330968f0016006400391710cae0a9c06587790ce1032e00380f7206e032a07bc33d024500660038615001640dc32b866100320a9cb4781490197218431180e08033032c07b800b067a001c81b861506662184997802b00320cac26e8a29261d03de07b81238992195c1a08b150592529207bc00b0cc25a3c0038615206e21849748623038e0382065c0070016312caaa8615206e07243bf85a510c22c54070402186161dec383400b800e40dc00580cb099201e4010812300a20a94647847b02e615848e784e701ed048e065800702460a3400582a500420d0c53b86788247001c065811780a2040e03c847b2379008606593910016032c01080070992035c20682a50cae077433a4021800e002c1528c0f019618542648103142e01e40fd805125960a9481b847b02e6582c01091cf061207045118597031d040e028828d28560a34180841302e20dc207bc657292219e43bd96b48197001c00582a50cae19cc00580071302032cb4980070992195ca48810301c103ae2bd836e819b132472c845f0199032e065800700160a9460784c90cae5a4c07b86770ed20f0c73380eb04ad03de003800b2d26032c1528c0f206e132432b86152d6605ac3b480370786399ca488961023a095444686910db60f8401581cf0c4613a40b1855a81d70d9409140cb800e002c15286570ce6001c00582a5181e03ac06585f70c2e05740958769006e16142788801022e0c240e080f68257002c0038981000e002c15280eb0196057460786170bee038408b830907a61d1c095839282bb195c8fc862307dd03ae003800b054a40dc32b80ab265e05242c085832d2630dca94816e8197001c00582a50cae19cc003800b054a303c26486570bee185c0dc816b0e961da401b8fd9292212aca94932f09e213b42b1848f040601fc1f88571048254cc1c9869707a2032c8e8815c81970a944008193019608a4075816484532ebc16d8bd68407001c01b880101c10776a9983e08373001c00582a5181e1324234845f02d61da401b8fd92a5212ac99784ed09d211a40dc953f0ab105ae003837b0015045e0b58116837311a42ab41b59c8239f471894551c450616167872904ad05ae1d1910e82570fec69b41239452405414a914304da1a6a08bc11706ce1e447218e49212e3c92066d34b27460d12005c00b01b6001c32b800b054e029c9979331035a034c2648661037e033430b968f0c2a052433a85c52a5213a4276874b206e163c10481ff0bee158c0c9855b192a048c095816597163da487c868f215904ae5c581b51ef6445c85f8f092d9e48ea091cb8b213103360058007054e45c2010c07908f615848e784e724f1002e0058173019a002c03c800700a2008430a86170bee40dc026847b239e14d493c81230912582a091c66100c2593c1b5961d1a1d03360058007004204ac09184c9001601e40fd80070cae2584106820b019a521c8a382ef2549048e091800b000e0084095c249228d009e50380271435048e091812b01f6002c0038021099208940b281ab02d6061413f89591f5e1cf42e2859f2c2a0b4a0c2c4c90016001c02880210c2a195c1ec8bc900f2582c6ac83da82d7002c06b8165000e048ca2284c900f207ec02880210cc205ac3b081852a520ccc030926b2d120b244fd418580a20b720b5d4070247002c0038123004104ae010800b000e198409594450e3e05ac1758061178a423a0b5c007019a132403c81fb0cae0d141c18165041d04ae0038123848e451a07bc05b02560bb4a438e59231e095401283a6801703dc105800a822f06e4183400b8042132400390370cae524400596930c2a03dc10181d28017038403f80a901ee0084003800b022e0902005c6570992001c07080f703560f64091805b1fb202a4104802102ba2f24005415d800e016c26486572922185481b862b0d7e1714237829b0251002e84786570992001c07080f70246016c7ec83f10412002ca76825502d60db4198400b800e008430b800b0cae132407b81ab07b2048c02d8fd90326524427a829b05c20c82091c0f7041603dc00390370042185426486572922198430b968f04060f640e9866f04a2093c11f822501c207fc10480a900fe4acc3118103006a0adc23781190e821f8c0918237080a0fa2091d0a120b20e6a08eca2906ca05aa07bc229000e008430a80e1015201fc0919693023a03dcab5831526ea0904197814101f213ac2ad40f78246001c010822901c25a4c08e83cd0cae13241ec80a92922185481b80f7041a057431586bf1cba171420582e282bb132432b9491000e185460c826f02ba4284b598b7682bb081c8b182c500fe132448991bf213214ec233868d2dd103de0918007004208a40709693023a0f3432b84c907b20fc405494910c2e40dc3308bc500162d2c9c280f70c56171417195290a6a56640b1840b070a083a07bc32301c203dc0ae820f0e4e1524acc8f4c823b02a426486572922185481b8c3703d22ab431580f30316259408e801b005e0774ab5824905ee30043ef818516660b6c5a441dd84aa0db41b28c010fbe061418d90a08247))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0406b82379df612ec114c29d20c1080e3bb87b283fb1b1c81241b9837239f20a4c4cb00fe539463d8d590a8e17a40a482d083d71d5c83041dd80ca1d5a0e7c2db076106e677b829d20b906d60d08272831f12ec14e401b805e006a0bdd1230d56440a0b8c415081e03320a4c5c50fba1cfc0a484a682df1e1c8cb8619088d058636a937f2411057e78889351fc905763529124828f1a8c356814682ab5a848ec4147800e44320a1c4bd042a193c161925a825742e46678fb2824743fc27f8f6e823b1ab4351910c822f06d473f4111a1b2044485941159d0e419c7808b69216904467428eff16d2419207ed1151e02419c7438d29216903de09f91990156129a078c53301e103d624b9004814b029437540f1899e46a200dc01b0255008630a8020813711c493140958f960552039c60f09ad014602380fc809b069c598402b868200aa01bd0dd1f7a24d4777402b867a0b241f24019828607f2005c1cf034e08fa003c661009a002c0c780070cae00640b7802b0fae00dc02f861700a213443488555213617c408e88e680a3195c0158661009a002c0c7801902de001c01b87d7019613340884037806e035c005816f0cc201340c7801900561f5c32b84d1111a1a4431d80071646406ca4889190ee6045c08e8115214a437c73a88251ec100de0b78661009a002c0c7801900561f5c3ba87730e96001c32b80372036421c10184cd019500de0b78661009a002c0c7801900561f5c3b087750ee6001c32b85f70cde00dc1ac81231646126c07b805121aa341c85290df210e43942e79529041a15940af815d1ec2025407840518bee19840c781b919ca530406d81dc805700ac0f59209009a002c330818f003205bc3ba8657000e00ac80d8241000e05ec0f5828b00a21984026800b031e00640b7876d0ee6195c38887d50aaa05c405484d1123201cc34892a502c212742f880f5028e03b4294809b0ab105c60038661009a002c0c7801902de1dd401581eb0aaa1f5432b901b0452133415183e1056e592c2bf8170845301340058661031e00640b787730cae001c015901b0eea07ac2aa822883d705ec32b800702de00ac80d8661009a002c0c780190ee6045c11d81eb02f61984026800b031e05bc00c823b25fe08da11dca29202a1f541b68f19228609b4344417b8476035c026800b0cc2063c00c816f0cae001c015901b02f61dcc08b824303d7426c3f2879b03d5090e026800b0cc2063c00c816f0eea195c003802b203605ec120c7730e96421c97f8202847700ac11d8241241208da120c16f02f64bfa11dc657000e00ac80d80e082f7001c015823b0cc20134005818f003205bc32b901b0eea155411b861b02f60a8a11bc04d0016195c003816f0056406c3308236847f067c71f423b8cc20134005818f003205bc3ea87110cae001c015901b0eea1dcc08b80e109a224644468691115a17c431d9087022a55ac12d805f090a07ac0fb81d3079a2d845ab839716c903c6078850f048204a2015c007005601340058661031e00640b787730cae0d6406d80f78c2e03da015c657001605bc1ac8661009a063c00c80070c2e17dc0154237831e00643ba877304531d2c101908680571dd43b9874b0056080e86a90e5214a39d486f8565008a173c0d3950e81ef17dc07b41fb8d8a1b443c1416582ca06547b041eba1aa439473a90df03763d82088c74b245e11a495c84f521ea437c86a811121c9077667287ef18b106e60dc9528831f018467e40198016195c00c84cd031e05bc3cd896116464f7c48983e0839f396c7d3819d2109063e00c964702dd05ee15b8171a10e39d482b90a50d4e3efa00cc657003219c2091c33907ee0fcc33f401982de001ca0382a7039e183c30b824702e2048c026800b0bee58dc10581830031048e0038051001601342348123082210640b9947682e3501c003823f0c2a183c0e7805102de002c32b907f02e202a426880730c16188c59180350e8230dc278858482e305ec0b7907f280e001c11f86170bee073c02882a5054e002c0268171203a1f9c3f185490e4e1e743ca80752a520774278824b01e24f5c1e6818e83bb2df4279417182f601340058007280e05bc83f82a5210e091c12781cf00a21f8c3ce896503d608240b8417b800e05bc83f9407048e073c028937702f5073e32b8671000e002ca0382a702de01342fb861701c2182c07b4019a1aa39d486f90e5003242920dcc051051a08ec17c92a4831f1cb47398e6f1ce238841f58e3e82f711a40b981718fce1c9ca3b416f809a002c87886ad21a905ae296948682cb39c471781991c7d05760289477013a0d7490d41498e261d0436d84ed09d21572095c4ef004d048ea608ce4822f11a49178e3281ef43546f890df21ca0e3c852402ba11e396c842909920fa01144de94c4804f051c2a04019808a5312005c00b27220062005c00700320144005817b0cc2009c19b8333066a01842f6926b1a22327c633968903fa0b244d440278992006403c81fb000e002c81b8657004e03dc3bc87672462218436d802b00f20144105820d0b46586c273896708c2026c12d866f04a903de00580070992006403c81fb004e40dc3dc40278992006403c81fb0016009c3bc8007206e1d9c07b877300a2469c498960a804f0064013810388f638d2013c6570ce2001c30a80f70032) (q (ReplayFast.packedGroup 6 0x17dc03a84f515721a9477490c31eb64cac7db40758ee611ecad685a10ac2125c25185750e4654ec2f485de80cf00ac027800901ae013c015800715ea001c03386a5224a4474b368f8280cf08e43528045153602d4406815f2249002674090af08f605cc00380090ee601d42ee92ab211e035c3108045016a20543fa880d000e02440338d292baa3aba048ceff1f9e53dc8834009800e002420b87750fce1f8c3918727256202dc0818193035e035c0228090816f105c0b9914725ce070406b823905222be41074009a11e02dc0e880d7000e443487d80710892021c02280b5102645f44069153083e027c8818d191ed63bec32685650d32209421c84ff22de3b0432584730b3200242d888ab0ea6108c48840b7808a035c11c8211012302c440680911f95013e015804f000e19840ab809d8d4a43ba027c02b009e443a03acf1b082e07242bb8cb12c45013e0278e810ee64aac2b680d70be5013e02780d1016e105c3ba87e70fc61c8c3938075215a428c8558fb11ea6035c2578ee080eb3a0405b80072562040c0c980d7000e0274776807521a502de1e680c5215a035c05b40d1809e05cc00380d1082e06bc3ba81bb0fc61c8c39392b102070f541eb82a5062d0346881804f211e001c06290b31cca428c8558f5308420104af39046819b24f477040c5800e031205dc1d1017503160e880d701773a0486a809da85a20348a9809d1cc202ec49e812281770eb477b409d97c224f477d404fa206013c00380d70176064c0e0809c8177013c0b980d7000e02ec20b877525ce083c3f193fb0cb6558c33840bb8422027604e80b79cca428c7d880d11dc10276108908f013a388c77b8eaf1dfe23ac765409d9d0201d6a16880d22a624d47dd893d1f9d013e68d8c5102e6485c8db80ef009e57f40558007016e081c0f392b506c6153c03a8345013a09ac01a40b7a42e03bc0d58189240223b409f408babd24842015c08b0056431c355808b005642ba02bd4f7101a522a015c2210e720334110805702f602dc0348d1f11fa44ac05d9013005607aa05dc2471c2600fc23896ad0189015e0668221016e347c89581eb00f2404c6a6847b194e473c72c85350a7646fca6881028057071c02b80bb014e132401581830dae1b1410f865d0c5e17d490883bb049e0cfc247891d16e9088635580cd819a442a0efc5ff19ae4ea20eec52f19f9021619b8335010a176a066c1dd016e022c0bd910f03be01a40668efb09763a040538057038e4bcc1108e33229237f468d906100ca060c93386d70d8a158c90842219bfa00fc032906124ce59642b1881b17125052066c069019a187c0e391491bfa346c68b847f275e060c86a865d0441077e05688fc83bb01a477d817b0976036c1148e80816f022c0ee90c703ba02dc88d4001800245ba05bc17b046201a40ee808b048223f405b8f0f00ae173c709803f08e2077cb6794f308663f8c9628f8102964ec205bc069016e3614a64838e816f11fc7098d471a9602da120c0db02f608c403481dd03d63c3c2e785651d2a090465f82391f01090674a872f1fc508c688581dd8d56022c857817b046201a40ee423181b608c211dc7e707ee1f7211bc29d20d108c6355808b02f642bc03482371d01033647e90ae8117033411d808b03d7003c87641499c4e4f24a7a40cd819a11d49f2850d230e1c0402c80a70476347c04590131a9a44ac2648e59241e05240f592710bd20eea0f5c47527ca461c380850d014e184412040cd819a110411d8e9504760334709803920e602c440a885b26fa094c02f85f7048e08c423f41bb8fca4ad4201820e819b0334045823b1a3e05ec74a911b08ee01e48098d4d225613248e791cb0c5e396429a853b237e38d40f5874b213a554c0d3863e819b022c11d817b019a42740dd911b095a3a547098f0f2aa6090e032880d22a654ac83941bb8476022c06682431a3e05ec58a909d095a404c74a911b2256384c0d385650072543c572874b08d2539472c853b0d390336070808b0476347c0bd90131d2a446c89580cd26f63e02066c417037611a40664247a912384a121c08b047605ec2e7911a847f1bc43e6423b8d56022a066d35f0199022e885817b0476022c8878d171a3608fc12181c724f618440c1424381a607760ee8dfc847f37f468d8d17267a3a048ec880d0486435411f852103c614544b88c490be63f2c30880a909a21fec4309660847f4354740809f047e43ea121cdfd29ce4cf474090fb23b2204c8be88150b9a41843248243211e1d540d3896f0cd213d42fb84750889090e23a8d1b1a2e105c71a824303b909162b286490eae0034ae241dda1f63bec0ee9060848300ac36d84c9241e1e542e280cb0fc5052658a895d029107ae3b28e34819b090c71a408b847605ec8878dfd08fe022c02c80d31df603340f5937d21a907ae16f9060819b37f403281eb21f5022e23f8dfd267a0b9c74091d9102a204442d80cd011611d48f28253048a3dac2fb9657211d022e4048dfd1d0200f486a842100d6122c045846922ba3dac0289060819b4cf487d82410aca37f474091d9102645f468b82e7052611d4122908f056a069c3aa8b330b3208240ff80e109ea34dc2b087270199091668d8d17082e38d40708243a9ca548429a8764848337f474091d9101a027c86a823fab06271a11dc17b01b6) (ReplayFast.packedGroup 6 0x11c426a80070d5a060c26a800727c217dc05994890135060e78a903d125641ea08bc1b50d4a060a026c1b9009a1a940ee81b5030621b423884d5000e045c0db404d83721a940ee81df08e2135400381eb009a045eb678116809b3b74753804d09fe0694ae788bd1e1507ae23884d5000e08d40599075125611fa0efc1b50305077626a8007223906e635281b501a6060e26a8182836b003c26a8007013a06d4238803f23b220348a98811101206e40dbc6a5036d06d60da8471264617dc3308061162a135400386ad075616720dac0ad09aa06d407041b984ce28ea0dbc4d5000e3c420dac03f08e2135400381b50d4a06dc2568ae50b9e44720dbc4d5000e44920dac07f099613540038c5703e614dc2e48467281a471a0c4c579036e16d2048c1c7242650c437e8573014e13342de91d7012218920c1c0071d2d05f64529434822f4b147c1404f822e013a0bdc1c91fa505ce0f6818c82cb14549be847504a618e430686130a2a0f249ff937e82c3017ca6192450a86110a0afc2710595046e32d929b08a500661c180188223044408d415d8c9e5a9a08bc45f0c26045a07bc38d0e8a03da0abcc3724a9048e23a842e823711d44809269002e020c9578442822f4c7408d4115a33653d2088c4cd022211d422f41139d4626c4759411188ea3964264853724d20c0c3178163046621fa045c4c9014e11d48c393e508be07f438092710116043e23a93e5230e029c93487711999042e9d392ba8207208cafb40fd83aa4f62075ce551cbe3a442708e46817f3b3c15d8f1081470394051811302fa089c05f87f681a338ac72a40cd85720b0472b40c5a37e1f8205dc0eb0c5502de38c847e801302dc0a38008816f002435680090d52442a059c6a51e21013675b8ea70cd63b72004c00927220132029c59902260e7c059404d809a003c0298007013902ce2b580e524fe489c2cc810f022646ac1a688811066507a03cc1ed11d901d6209840d0689019e0ce949f0006148a029c04d00124e440f586ab0099013e2309195070d013606d804c8097012c0ef404d9d020134004804f0326014ca978573211e1d3405b4053809e0134003800901ae014c78091010346067403c8fd080a703140c98775082e58dcb4b87e30f2e05840629391082e064c06b805303da297a029c007032a014c033819d020642aa029d0ff033a02ca027c04d0012035c029804f0882001c07e404f8882035ca978773255615cc3a681c3211e541c2b9800727221ba42858067009e01043b99637000e21cc406915300ea18a40ee931c80a7013400380d700a63c0405d911480a7014c026800901ae1dd420b96370fc61e5c066939102c233f463392c3198d0336066800900a6013406b93911df6001c886877501a20a94188867881a303444069153127a4352068d42d27fa3ffa05dc00120cd014e0268009019a423c00380d7272202ec0298555241212042fb923709ea034408080b5101a454c085893d1d7a06d474e410b82023d7c0da900c81a3040480f81b51edd02ee9c8908f000e035c0278349101a454c05d8074819b49bc0049391009a001c06b80cd258201d2066d39101ae03440664103a1a2236c77b40d1a722035c77d88db21a903360038110818b08444d881d0816f066c0d08fd113623dc2059cfcf13623dba03cc9b11ede000479f4075a1660334851404d8012035c9c8804d00f201d434f8efd0002418a03cce830d3e3a1203ad11121b23bfc5a2906480cf3f3c7dd8eaf11b63ec2027cf6f1ebe3a7446d8f52809b00249c880d7099a1b7c026807500f21e6c027946906a20f82027d0fd21a23bdc25b81b8809b002436f84cd2722035c02780750f36013420b92ff2c8e1c8c3a5807901660f8403383590706243c18181930ac615248ea80b70189032625b8218818b388c73786b11c5902de924881322fa166427f90b1208e428c5a28ee081671284048d58b241d01e667e8d1f18ce316c5a28cc6809b002406b939100ea490c02780fb0b0e074c0264075a226436c7439067168a3c02026c2b1211e161c004807522263a1c3c2804c80eb035c266879b00ce128448a84a50b0e081c288406787c2032c1c18a5e809f00249c880d7009e3db47188f5f1d3a2d1479f404f8b0e49bc00495950dbe13349c8817301ae019c3cd804f082e070452f8a23006e07d490783e0809f002406b939100ce26c40b985ab010e0844158804f03fe082c48a84a30a21019e08a90da809f2d3458d80c90bb100de18682c68013036c0044001858212f432785eb125a206c00040098056002401b80070b3a443a01bc48124de035c2208173000e1984ad6806709a600dc0278061001e34b47388e211c5e39cc73c8e3f05825152027d26f0882001c7118c5b1d0a0b046968116806f001c2698053090248dc27a926f088219840278061001e34b40b280b3101a00dc37c90e480cf12040b995ad00a648dc90486130c1a1b542aa94b300f244e4232953b0a8a126424d96330db61d8433a810b0fcd013e68b800709a649bc69685f28013002474c802b01ae001c865912d1e2634a483b4009809e00ac0338009000e28aa033c02b009e00240038067082e1dd43f387e30e461c9c95880b70206035c0c981af15ea0574a16880d0d4a057a033c02b009e0024330806108f605cc00380670ee6177439092ab01ae))) (q (ReplayFast.packedGroup 6 0x12dc5a287cf274a224415f82bd027200fc20f827b114611b49719235264652543708d2105122a7a23dc0dd1c6d0ff620e80dd18c231941a78e9107fa3952238c08711f90d3e26180ab25564fc41f685c5069d11962398de508e611c42328df116d23732212c4c32a320b962348ad68123071c04882e5084911de234885288e7037c0044471a956116a237c0dd1ad1119622d845d81be03746b943fd8572192420f83fd1c8d116e004827088b306e4495824e88a7499c12742df85be093a222d1532cb2093a21ecdd1042a4e5221cc6d10e6e57c2217c1fb2be100c6591803102090e661cc80ca885706ac09344279fb254a207ac62f01e902e63aa837717a602e45b14287848e00241434425814e16f2211c2b903dd1076354802a88370c5c3ab8254850f07f4659826682f3005c0118287269503068c0915305722b040bc80c0882b12dc21080a110a21904429441380120c42207c75706a1063e826818f217d10367bd91db1e41102ea8c84a11f25101601f81c1061252a40b584f502963302081c4c30f36040a1f6c0ab0af2129a1f2c3ed07c9100e152943e879f195c8b883cf0ce10dee00384c30cae100c1bd868a88072c8c018940487ff109c8704189898606221fec4bb0ade5a049e041df8642077c118404b8096099a1fcc273056e32cc14641df84c232cc0ef43f781564e6a161d0e51d222d14837416f8b8a05ba081ce2d1dbe128445481030b9504b632f812c8317206c8b7413f836603bc0c5813f1949001625e82c3000a34920aec47f02ba37321f9c5810b0654a49f943f182422f221dcc3b908fd0fbe103955104ad0fae560826687b729ec01540a3808e028a0b0c71702c106960d283da82df017c0b7415d897a05720bfc19b02fd03d625080f487d321b466240f18af603c21f2c3c32785006e014801a87c351cc00343db809212ca11fc1ab047d002e2c3800a87b33594983849487af11a426f43d58d3e381a1e9c69f06750f46b2d8350879b49640fe43c9a9125ae21e3c69f218d0f0e2618006877f00f4032828526010ee6aa88254876f1a1440d43ad8d46089a108c2c72baa0bda007c00f0421074600781d085cf003c1734101801e04020d4c00f03510eae00783f8874f003c61143a5801e59fa1d1c00f18550e860078c2c8737003c8884397801e44321c7c00f18610e360078ca08713003c6914387801e423a1c2c00f18b50e0e0078e848703003c7414371801e34421b7c00f19fd0dae0078cfc86d3003c63f4367801e331a1b2c00f1a4d0d7e0078cb486b3003c6b64353801e39021a8c00f1ca10d360078f6a8693003c6954343801e344a1a0c00f0bb10cf6007910a8677003c6ff4339801e435a19bc00f20c50cc60079104865f003c7b64323801e39f2190c00f21f90c6e0078d0e862f003c87d4315801e39fa188c00f1bf50c360078dde8617003c8584307801e428a180c00f21550bfe00790ac85f7003c85742f9801e3d4a17bc00f1e7d0bce0078f6885db003c7b742e3801e3d9a170c00f1b2d0b760078c8085b7003c63e42d7801e42ca16ac00f220d0b4e0078e0085a3003c87f42c9801e3f2a163c00f1e390ade0078f9a8567003c757429b801e3f32148c00f1f9d0a360078f8e8517003c64f4283801e3f2213fc00f1b5509ce0078fba84e3003c6fe426f801e440a135c00f221d099e0078dc684c3003c82e425d801e415212dc00f208d095e007905e84ab003c8304253801e419a128c00f1d95093e00790648497003c86c4249801e3d7a123c00f1bd50906007900c8473003c86a4233801e39ba118c00f21a108a60078df8844f003c7014221801e30ba10cc00f1ffd081e007901883fb003c6dd41eb801e3fba0efc00f202d07760078f2e8373003c80f41b7801e32da0dac00f1cc9060e0078e8082cb003c74e4137801e3bfa092c00f1df5045e5958b86821f0bd40e6400f801e1354004409d8b9617242bd809c81db11d49348111230e18bc364861c813b15f40b0404d8eae3952007c6ab001e013487684d5000e003c026809c80c337a4027c0011b8901360268e1309aa001c09b404d809a03b4027806108ea0494264845f021e045a092d013009f0134819804f09aa013400382cd29120a4c23a8125017e13645d2412589aa001c1499489059a02fc5d140ed809e2a3a05fc0bf058202ce15c9074809f013c0598116809f013403084d5000e03b402c804e81db013426a800700c203b402f804e81db1354003804d00c203b40b2868081db0a4ca4480b3009a1354003807f09962c540308475009e31eca728535023603b428d8d590a8e10f426a80070d5a4c6c338859d05560f1c1e781ba809f11d4a72853526f601fc26580a9009e110a076c0a9230610fc959937f0b8a2d0a059c9d1009b0134863804d09aa001c57a404d8d560134709804d022e02cc02680ed0d565b3ca8e84f52862060c00781251ced060e032847104c10496b67951d09ea50c48ee81d5289a206c96d8e9481db02cc02686a50d56003c87684d51a3e5b3ca8e84f5085a14dc0c191290606566488d8d4d02c648a42ad81bf00aa049409380ed06c60d120c1d6cf2a3a446c6a38d4b1d2a13fcb0040b38d5602ca08bc4d50d5a00aa059c3bf009b1354003804d026d026e6948dcc809b013426a8007001e0272026c1b9022e1a9402681c72662) (q (ReplayFast.packedGroup 6 0x570c69c84f51d1603f40b4860305de008c0ad8309119e070401b80df098611e422f84631cb225cc03a816b041e2c4414a40fd883e35cc01f8e911cea12ec2b2846d0866225c9d38e548023004472a40c1a92208fcb0489651119012e0848183000e0cf40258387002a4e7c00489b1062e09c412a82c906ee004425b82390d524f1c29b80fd04d5012e17d8007067a072c00a939f037e00244d8800705ce187c149947b177a2d0418b858d009605b444b82c90182095210dc1eb048212dc93341cb839600520cbc0bd07750426003833d020f001c20e404b809607f2061c00901a902662fb827d0131029624380108123090c44b408d883e493a01dc49304cd005601d8f57002a001c061809115ae11a45e7861b0076130c32b8195046e024400a800701862f3c56b84690c360294046803b2a5e041c822907d23fa108c4064107a78a20348fe4091802a001c06e8090818700ec00a800701ba0f845e784690122030c7ab808d0076005400384c30cae453c05283ed046d030e01d90be814b00ec7d94091807639a2046c015011a186c2d5803b000e130c32b8ad7179e11a42418ddd1b26369c429880d01ba35a4020924910e6175c6f0408d80760054003808d01be364a046c03b002a001c2618657011a037c1f08bcf08d23774048885305323782048c3ed179e3fd46d381951bba112c6f1408d8076005400380df08dd00ee00a80a50076001c2618657179e030c0468f931ec1023640691d88077005401d80a50122186c0ca942d1022202432b8007098620347c9803f00ca2b5c5e78469104a4cd4730808d0bee13d408486710e96437c0038ad708d22f3c30d952f2a9e113c82d90a12ada3f12048c015007602940038ad7179e11a406e821b000e03745e786570b7a39d40038ad708d200fc0488103100a08ac74c403b820e00ec00a800707c22f3c23480070986195ca358f60820f00ec00a80c388f6001a01dc0a5032e0054003803b07c22f3c234882521be001c261865710a6030c4068897020e50b201dc0070986195c1f68bcf007643948a78fbe832f029401f8015000e03741f08bcf08d2065c10dce75000e130c32b8853112e56ba0cbce75000e130c32b8853100a523474880070986195c1f694891c8e01b41e284291cbd030e00384c30cae0fd2052c0a5002a030c00384c30cae037c1f08bcf08d251ac6ca40c3802a001c06f80dd1abd029600a80070986195c052861b15ae037c23480c3032a2094a16880d10a6065c23c8dec832f001c56b84690986195ca16880d10a6398427a80df2a9e001c5e7844f1bed030e22e8006814b005405280c3000e037c5e783e108d220941348dec8187001c261865709be0fb423480df032a50b4406885308f237bc49a8da8814b107c00a80070986195c05280070986195c06f80dd179e0f846b78d6b08d211aa052c3ed01be03746b08d7101ca076c5e784bb1ad652bc06185051036065c6b39561054a35940528d62831f398423483e08077001c261865709be0fb4234819510a6517200ac015218e00547ab84650436063c00a82fb007652ac852403b807602c44068243899a109456b84a108ed063e00a818f043508de85290b910a60a6210dc21b002a0c6210dc2fb002b00547c0824304360054232823704c6209488d8263046e2f3c46890ec84c7037474a4237979e08da121c0151f02086c00a846501ba3a54891914f097635346a48fe3069e446c1219248846f11b4876421b802a0cf20ebc46d097600fc032894481231334236840a802b024400a846508f6075ca558f6083af00fc25b846d0162321c64585e681230d3400ac09103ae0054412814f88d251ca00ac091002a075c2328bcf05ca053c15e90de829f133401f80650ae623448eb8a571a0634141a79057100e02c40ca8fbf1b7a0ae4a4a932323a620340a6814f2b02140c27d85f905020dfa0ebc4650122005426682bd043608e441285372b320c0c0eb421b807e019415e8317047202c4ae791dd101a065416481d522a6454455e4091812200542328bcf01ba028c73a81030d523a62051c46d01ba39d2048c015099a024405185372b32573c18181d7258a22748be84ff059215ac0cc88870b3207543a793d904d5075eae785370b0e11a422f950b06260b240b1934b0ad606642ac855f2dc2557c393836304d64d4c3a7947b0d1d028e2328015012208e426680a281230c5c266857323ae060c1898090814711b496288971146224429584b70dc22284405889d105a00fc03280a1083e09ec8a8915309fe16aca8c93a522b23cd4a468237205a158c0ec81d704c6053c07281990c921914051832704364a7a11bd3a522b24cdc507948c802b00547bd8015057e11947ba80650eae3d0a00ac2bf083e1194032823707fa445c27f9249212e20940d18015102617f42fc846908da45f48728d3f1a7a1aa4893840d0e961d544658e34881b166c2cc83410ad2159c9c343fd846e0ff406e8e9087eb3e4c1fa4237857e12ec2068665046d10361fe80dd08ca0afc745806500990ff613782bf08ca019420d42bf88ca00fc1fe82bf090202c440691531ef612ec0aa829d03aa11c42064481857e11941fe82bd09022f3c87244818976453c0aa829d03aa3e7c238d49d19a20d3a15fc3fd015a11c423242bd807e02c44088809101a228c8a980650142) (ReplayFast.packedGroup 6 0xa40338316805f00cc16440198016110400c95d3005215cc266851502f600cc045936b069a0b24072880d22a2454c7e981932aee001c13880652ad207543e886fb087e11a401b40198016145401980bd009a01740b4919303864c34aec91eb19f6125c250802f2262006484a404d805200cc02683870592015c137408b812e4764170404d806600a400584410116013428a83a903921dac8f3857529860b24080834d032a02d4406893504dd022e1c7838d0686453c16e404d86d20dc4995828a8053001c0058009020e060ca3880290a3a05a40df92470292389c093923305ce0c5c5a183cb022900a608381830012022c005800701da51c418b804d005215ac1438065043608e489f82548117041c0c1800b28e20c5c0538771099a00cc0038531070e0e940b78391059202e412a404d801600cc003828b01160fe2019c0bd006602b400480e0806f546411c4033801625c40038037099a0dd4ae781ed0afe510c2e585330f4200240c181ad030e00cc0b0843705ce0a4c156851b077a2d0c0ef4037801602ac003804d006e0e2468f83810672016426484751cb2048c9f2851b241e484461b862f032d00de0268091000e00dc3d7802a806f002c01b8475047100de005897127ca143428d803704ba132422f8367015d00de0058007006e132422f80af2caa0dc418d80630ead02be055921101ea30da048c009001625c418a832306b20194207404d800e0cf4005826f00de25c420d4033899a15fc8eb85ae8063108425b810a8053092417b8cb303b90046411808c80170044a55800a8023004417d4027a722016c979853702d25144934950b0abe468c28f897302f21c9c15881848023002ca558010802b2b4c1a74011800e0044056800911f9002e0058cef0016429400580c10066195c00384c3002200541f0846910a62034013861b298e00a401c812a8053186c6f0835702b1009e01980070986195c00880c100160f842348853101a0054a4880bd004e02ec6f093fd1b720134aa98dd4801700cc00384c30cae02f400583350db218ec1dd400b81aa03040198657000e130ca488011002a02f40b483e108d2002caca94c70062016c0429459292a204427a889b1cf617dc338843900521db436d82a30f3601cc31880cb14fe1f942a493d8805310e40fd89f10f0657c409486f30052156c2e084a6806337c4057847e801700cc00383e108d2130c00a816901aa00440608657292202f4013800b0062437c37790e500e237c468295748063195c3ba8f510ce1002e1f08469015a005407590df0062002c04890e48063001c26186570156485c0188105085e19c2048c0070986195ca168e61266a203440984f50bee45f4338874b087202444f8842a81d72a1c073402782d2070c48e85190ada0a84b2689bf154a0b3c918844d0aea156c10f805b004d039e32b837b22e219c41e7959081ab00cc00883e108d2001c261865728d5030601980df000d00ce01990a5002200cc23980c11bce00e45af904e818300441aa80338022005423980c1006616a487640778a32531c03b88c701fa17ea03bc169298e34e4097403381ce03546f890df00ca476440a880d102222248a99151101203ac4d88fbf033a053c03b9495006636f48e984f52b8604cc84382fd0eaa073a075cdf123b22034872824520ad039e06a8519298e231c05e8df121ca2b140aa40d5898602b4a2c880d22a6228c12193a507ae1054a6b85b70585030600880ad01a902eeb5291d8812358348f78fc4809755f403b828523d900de20e83388023012c01b801108f22b5a008c011009600dc06f80dd01220f84234825f017635cc01f948d100a090c73a40bb8632012a048c04b0022037c06e8d731cd2037c12f94af2942039a008c01500b600dc02580df01ba05a436f801108f214dc43f8e5924d20f84a8583030abe147c4b992f302f2468c1b6920a802300dc02586df002a531c4d880df01ba130c00883e108d2021404880bb007e39a205dc0dd01be26c4a6383e108d2024473a83e108d2195ca6380dd098605a4121812d02062014a46827d00da19c494489f129b502466b38d6b1ac235bc6b2819f0486040c1bb8885108235d2042c05b03820a9418482131822501c52780ba80230054025803701ba39a4a6389b101ba02147458e75096e3a540088e5e810b037c06e95c309ea35cc73a803f08da024421940118022391a01bc04b01be03742618037010a097c0608e6b1ad2392c32b83e1007a2f3c234948d13da398a060c0850096037c06e825f0986030432b83e1179e11a46b9803f291a20147c98e748183012c06e80371d29021600a80370096037c06e84c304c62f3c0268169017a03ac02d80ab010a195ca48805b035603bc90b80c12bfa4c9c07b83f3060a4e7461b8297047a48f431881e72471013610992e706f500de02580df01ba198401b815b1ad2013415a8e4b050a187c1498cbb1735056e01b86610096037c06e804d056a187c14994a104be2e6a026c0370096005406e80bd025e3a2c026845c825f016c2618169038614640c4856d261a4fbcab3802f0732006410740378096037473480150096037c06e803701fa3a2c6b9804d80ca013474840e781ce39d207ec1c102d2247428c8aa5212a04bc16785750ab615840a284790a8100de00a86610096037c06e8169017a)))) (q (q (ReplayFast.packedGroup 6 0x20c1c1836506920e6c02e809903724ae430b929b2035026600082df0705020e061833d00b30164400838724b2206c42f8083030e0b2404bd5d504a9020e15383b8810302040008e688103037417d4067835a46143ec404b93024cc40d6825b074e5062005c47924d100160e083092afe1794272952880030204239800b1b3a00045e78099010611cc00289b108e637c4239804b1c0a0d5c0334083800219b42398de48003025c2398005298e0c5c005834d08e6020c13380010095020e01c804b08e6001492c80011036203c66789b1056d020601c88f30097006402584731c29012e04080610016012c864408181362f3c03040278a6e05a42af94512a160204041802726a607d40909593059d026e01c800b013603047b1409b813243bc01c8473000a2d7c1ff809b13623e8204dcd4f1aa6035204cc473298e001204bc00b0699012e3368f82800b001401c806522aa012a027c565247d001602782670016013c1708311009600140ed827f286e025a002c0050676002c170934f03fa426c04bcd290619013e027809b0095013e04b804b0cda013a04bc00b1b39012e00c804b223a006489280970032032429284bb23b2055440681db22a659647d0404b8032032400c83970032038405c84bb0132012c0578fe88097025c00c80cb01c202e404c80eb007203b4058856509762054406885b009640e49718bcf21e5012e0d58169083e4e9c0258ff881db025c00c80cb01c202e404c80eb23b203bc0d5805b00ca203440891531012226c421920303aa11a4900849709bd03ae01c8565219a3edc0b480eb2012016c33e9145210613d40d388d881d706ac03291d9101a454c42181d52402125c1eb92fc81332f3c00c90ef012e019405c84bb01c2161c06580191a9e03ac076846d01e632acaba816903262a6c2f28099080503ce2368d4f16d23354aba867d034e410a076c0bd17c624ba075d0c925c62da47fc40e1812e006401c806503f2449206ac039199e2044404880d22a6002c25b8f3513ea4bc2065c019019219b41cb40c980163e0a060cb5f1e8d02fe9c18460817701040d192d0816711f456b40918e1a1c3c22b836e809b4a9c19b400b809a019402091550016018600c839680bb092c16a83650221002e026801900c2002c02e8091249220348a980b326064492059c05d003202ca05cc0192249024600c911c8017002c56b406180162b5c030801900ba4492030c09115a60174030409180ba0242057c29d1f4101862d58019009a01042bc92ab03624fc44b880f309ea145c28580bb00c206f43b987670f4e02fc0d080af101a454c42181d50f1202e459640bf99c6420c98e83f72116075c92e40bba7e215e40d880f3255612ec2d58019009a4f3414e880d22a6210c0ea818d0f124ac439e80b9165a2e2c0d083bd208502e6011850b0e2e540400d893107da17bc25f4091809a453c00c8fe480c30064894405d808223cc026400b88fa0174030800b078e432202ec061009a0174216800b22520af423c90ee80bb11a425e805c80c301840268469097a024402ec2c100b90246030847908fa11a4048804d008233c48528cef24b20f2440e95bb114e50cc3138073021a4204057c1a123f90246030847d009a42e4add924880c311e423e801921920064234804d017a43bc25b80bf00bb01048c68a931036203c44c960f2859013622d80df00ba01340058060809b013422d80192d8a0242053c1a30d9d02460ae8e14809b024400c804c8123024400c805d0172037c6f4847d008202c440a87f5015e029c7e080ba815f037c05740bb887a3702048c0b901be024205cc69f00ba037c6f3847d0172029c924880d22a624f45e78df281731a7c02e8de712e206547e08dbf2592373a057c0410162203400c80af1c2209146e840af808202c44069153003201746f48c43022237d49568dd0814f0f5400c8e08812f006470a409180323862045c56b0aca09fcae7831080bb0174239809a80cf594449e405d80ba10b400580df072d0176216800b1c29015e00482d2809b00241e982d28087069cb5b403b87360cdc14d8181067100de05a917f0aa100ce0d1819d058d00c6054827480070aec4258003155100be142803d101221649dc4013807212e42b2930b0162004c9634019801600b400c402988fa137a00cc007067a002c01b802f288e00a40188387006602b400c800f00120b2401d91d9102a20343fa9151062e029412a403b8452091c2b58421096e00ea017c029008600bc0058033003200dc0048031070e022c18b856b102a1fd4056800f101a454405283670222015a021c02f006600a40048031070e022c40a87f5015a0064007880d22a20c5c05282668063002c01b8009003200a4019804d00ba511c18b82c9033a15ac02b81fd048e099c021803080bb00dc0058029009a0c4c0888019062e0024019808b059215ac0ce80570ad6203440b83950142091c02e8421096e1e6c45a864101910176409917d101a454440b80a103fa08a41d1822105c2091c113819d0ad6489c93f8421096e44fc3a788b50b32076432286470a0213e4441404d809a002c00c8037005e00a418b819d0ad6015c189811080af00e411c803104a901360058167005e00dc004801900520e8411482e1022206742b58041048e00c4133403784de00bc0ed84bb0032) (q (ReplayFast.packedGroup 6 0x35da041c0011da902060008f1080df00046c1406d80023b92033c0011b1101960008c6c80c30004634405d800231aa02ccaa926ce05fa02bc23303020d4a02ac6c70a5a0c3c07c4053823a001c354833c80a30004128404f80020492026c06b26aa201c40791d90305012e0f9816928d9011e0008f1280770004712401980023c3a008c0011e110036781800180320004008800d1d2d0046006801901ba0e5a006c69f001a0374008400d80023a5400c80011d2e004406f80011ae6004401d8047001a07243bf85a5092e0f5cb69400d8022037c00c803b001a00047468d6f076e4962023c03b044a02f400880df0032000412f8293019a0b341558b928023030c01d800d00960c5c0e3822500220e1c3bf886d055206f42d28577023e320a008c019044a02f40238057049e0044032803d050a085417682f5045a21548a991810eb5011e05e82250022036c0e38047075a496440d86a310be554412940478ee6593490992ab09ea011c40d804c808f024c42f955104220adc023810e809b496402883108097006401d839b066e012c40d885f2aa1012e06d833b003201341cd403b807611fc000804b070200341909555070e00641cd80db0676496419b881b0c9e217c55895d506e60a6c0b983da8097030ca6f800d062d00ee01d847e80931b4c783403b81ba012c00680011d16000400c8e97000201b46308721007500461f4834a801b004406e800c80230124008804b80023a52024c00100321a7c74b40118032000400880491d2100ee00086a31d310046006803b2d8a00040088e68807711cc2b280af097a000405e82c10526097c16689d701a211fa008c4730aca02bc0068001179e00441ec8d6a8023107c25e80010142496440d8c5310e90036061808300760034004804900c2016400881b3266221b41608055097a00640b494372bfa16ccab8832b06ba04fc0ea80c71036207c42f88dd00a6013c0dd82528023018425e80a1066e0ceca1b864f24b20044185403b809600ec0068061009201661988413046a49648a683ee8077012c03084bd0076095c0d4841300ca499a025c061097a1594028881b0096016414d9393056d016602585ab00c2014440f88dd097a076c027802a80970184025805185824964994800904fd012e030800d10da0e1c2d582c1003202f440d883b10be012c0ed819f0ca2038c4368055037e05a411a9319059a2c4408b404b846a0a3492982b6801b020c19e80610582002402e838700960034032806f05c2091c01d808b082651fc13f81ad266207f40a1826680970204030916f10360b04004805d070e012c03380508097018402e838722de206c42f8097010201848b7881b10be208c00484bd014209fc15b803b0c9e0a0c046805900950146028828c810301848b7881b10be002402e8387035a4cc401d83ef00ce07f40f5805900a5019e42f885701260184929826705ee0a1402c81a504b50176033808300c20b0402e832f053600eca2a833080bb071403382a91302095471380610c9e00ec03082c1097a02840d4805d058e0bcc17c80112651019e03084bd0142002404882a91302019c040818705e60bdc17c80530c9e218c0464091803200ec1ed408180c212f4154898100ce061c02e848d0aca104c103825700ca194a02ec00900c212f402e881b079a49648b78267001a38aa02ec061097a028442f889907de014c12d841f247621d42fb86410ce5014e03084bd0142193caa883cd00220862028c1dd00765154103404980760204061403b810200641cb8049007614dc263808100ba107c05084bd0582496440d88211216014c23492690c4e014443a864f04a9014e029804900ba020400c809880a7012492c88211216206c44c82c1097a017401f803b2b9e14dc2638081083e028427f92c508d249a4a8586270d3e014443a864f066e005c07d883b012623544008387074a166415b81cd073e4892028c4910ac6589c34340498102116a01dc4730102017400c803b05a6091c037805105c2062c16982c110be012413f81ad086e0dcc02983eb0675014e0d6933103fa1fc413340499076024c46a804909fe15ac0728199244e4c1c0294051810211cc00c805d0076091c03782d3136209fc2b5818b260e099a01dc41f00a2026c25e9259103600ec2368249136209cc341864f04b900ee032809b097a496440e88a70122206c44c885f058200fc20f96d3086a10cc27e84f7014600ec4d881ad05b60bdc21b95b906e60a7a01dd259103600ec12482f7058e15ac983403b807e5ae413e92591036226421a85f7080a08d41c3869f0075028e0ee835f136256e4341828c81370bb412589b1096e11b422c82910ad6019411a845307350146028824b096e11b49628445112d0146032841f24b2206c40e8899258a11b404d8241077e0a14028825c8137217c04d869f1371026e9988981035a0e1c12e95d504e5026601f841f072e12f492c83c910360d344d8823505920cf432186828103037404d805d010200fc00c85ab0002026440d881d1132202445380b91cea028ca6b8f352d7210cc962813505121c7205cc0190102026440d809b000212f402e841f2b9e391c6298682815f000474b409b8002006474b408181be00046b9405d810202cc02e409980020e2a02ec08108b60174041c69f00c1017600c85ab0002) (ReplayFast.packedGroup 6 0x7c06c93d101ae3cc401080a900621c8c09e80330ab214a48a493590ce100ce13884690472013423f4031aa86156c2af848508764a640af85f48047007c06c81f327a217243cf84cf0b8e15f4a2180212b921ebc06b85ab02d205d40678393242a034c104820d00660b9c59b8b3f166a2cf4593834107be04e447188470199008606c805700b2008401880550a8e008c27381f32b92007c06b84cf0152034c29c854500be09c4294803500b6018c3b086db00e601d47cc811902a218f203ac4110832301c0674063803e008c02a80d30062008427380590a8a017c06b8271006a14e40f995c9099e1f743f3823b0f2e106436d80cf180e01ca02fc5730ee60ecc3f34059804200c402a854701a6015c374851f00b2035c0118e3309ea060c73082fa80b300cc03c81d080af008c03a40558a6e00c2011c0210062139c0f995c9099e0c4c04e879702c100860f995c9099e00840788313013a1e5ca61402181a601d4a8380d7004201fc0318023006214ac112801f00ae0bec138805506460b441188261096a11b42f5817c80af07cc2bf81f703222bc44b2405580aa0e0c1a9823306a212d42b5846d260e05f202ac03f0cc202c440688111146202444d8239007e11b41928455091610cc21a826522d900d61ba836505160c6c09d838506d615ac20f805e8043035c17d80692a0e09c4010805906350086018801f01a60bec03495070a7214dc07895d103e6572406b84cf0152040401a857f094e557498e87230eda008407b87e70416508a01ac0350596100431e80730db61c8c3b680c4806b54a4054826d04ee087403986db0e461db402a80210e0e00d4007824d061e074c071403183e6572400f80d7099e510c9e885c70b92158c2be857b0f3e015c08894c30062034cae880d900f6016c01982cb242a09dc2338e33090a1564104820d06c101ee0f993d1099e035cae485c70b921e7c02b94430ac604442bd857d298600c406c95d1015201ec19f832d04ee16e423380f902d21c2a03dc01f03e64f4426795c90b8e17243cf80570ac6044401882cb2ba100c6011801700fa01ec018811382c646ba088c01f01ae036413883650636016403f80d306d60e14210805f896a4c2c1b340598db20cd400f80a901a6176c9c6838500be016c1b5813b020e0da202bc1f3099e171c2bd93d10152044402b86c90bb6017c02d852880af007c0f993d10222036406b95d101a617243cf84cf0b8e15ec2be8f312886572402b805911fa0bec922929913a2550cac64059854a54a43394057899e0e1c02c838306460b2c1a8832d04ee5a1c02b405984e2003c2678039070e02d44069151102a1fd412a8059059104460f984cf0b8e17243cf807b00fa01fc00b857b0afa3cc4ae4801f01ae03640888113054a109c339411382260d9434f8d1e8227105c1a281630e4e157c80e84850c7a1d9421d958c822307cc2e4879f099e510c00f95c927a2171c2be80d30782036403d807d070e044c8df816302223e64158919707e2074a089c36505160e141b38003063504460f993d1099e171c2e4879f01a601ec03e807f0af615f4a2195c901ae46fc1a281631f321c9c0e984310abd007e06980d9003e0346029826a803f045400f867b03e6133c2d580d90f36001cae4811302220274068411581b2001c03ac06905f500ce1d5819500660b8a00fc0d9000e01a417d81f32b92007c07880d9000e57441628cc301a619ec2d5811302c6045403a924501a1045608981f32b92007c07895d1058a047c922822280eb16ac0f9867b01a6036400395c90226330cae882c502c6034400f811501ae02a401a81170562059c03a84a10afe111c0a092990b921a34ac6407583e6572426785c7076a050403a81af1f31047e2d581f30cf6034c06c80072b92044c66195d1058a058c068801f043e4a646244117893e096208ac0070cf616ac02f80d1855e0342089c1030625044603d8017004607ccae484cf02ea0444189803082230c0c2a5969a81a30024173829317022e6458e813100a60d04471893b108e1e4c06680d1173a0f9c0bb8b9507ba0f02020c04105762aa2087c0d900dd040e06c805c814b11f4036402982060294014806c814b037c03094ab0209019604980bd014a0242030c82500de028c0308065011a47649918169246a20544068811292a17dc2fe85f928f609f414482811112454440484f50b1616242c684f700b6536c79a91452b860bc405e809307620ebc074840706f1041634f80808207041408184c50986020406f84c500de03cc01d810d80260242045d2490115042e06f806e820704142628103002104160858103020a00aa085c255001209c4081804f01a6060c1e18397002609ba017d357138611a42fb802e820f11b441241058206174413785d1098a0042081c4cf0982013a080c4cf09c903f606980f2812f001c04b40f581464b1403640f381ba013a077c0df009d03b636b951081d7130c5c740e39c66085a000c001022502de00080b681c3000435040db8002532206ac0011d71034600081e0819b00040f240cb80023aa2064c0011db9031e0008eaa8187000475b40c180020aca05ec0011d6502e60008c6e815f000476440a380023a8a050c00102c9026e0008f14813300047694097800204da049c0011db502460008ece811b0004779408b8002))) (q (ReplayFast.packedGroup 6 0x3400880050125005e027800d001651cc00b874b002a05a4330800d009e19b423480a500521fbc60f80db119e02f200bc00323b220543fa880d22a2005c00a804f0cda1984006858723fe1e340b48001001602b4158801b232e1e1c2b086ff08d2029492080db0fdd006e02784c30cbe1e541cc87e4802f00343308587002a1c8c3c38cb90e7658240708064801b0054027800d002e01dc0824017802e003400a891d03861464167964d0031005e0068015009e070c552857502d2000428c855b0ac211e400d8541261a051402d9094802b0004027801f002a03cc01d802d002e021c010402d81e600ec0278479002a00b400b805d00da004405184ff0aca0f84a3180190ba2029c023874b0eaa38d40b880928063037c0054015802a003200bc017005b013c00a80df0016003200bc02d009d005600a804f08fa0054051804f1c9e00ec4b881950882145421f800328c211fc2fb82852c62205442d822f05ea013c26f91610392024a00ac06d002e006400a8104804f007c0274015802e007400c80010029007e06f8002802b02b402780ef0006476440680110172005405e80eb179e11a404693230cc61fea00ec0f30075005e0778003014603cc01d8071008a027c330841f002e01ac23692e323b248d492594952646205440682810512053407f84fb0a061fd445187e90bc6181447791a110064d843869135068e24441be9418802f02345e7804e8017000c04080f3007604340008010800b15940214003821e09c2000c017009201b401380170146002c00e800307c211a436f8657007a009c00b80f300760114260801f179e01bc000808d0ad606740c7942f25c64cd4406881108fe17dc8a88809010a19c479a809301221d2c07482fd2ad9000e00b8081003a040c013801701e600ec00f8001014650bc0b49595102a1fd400b80b9001603cc01d801d0982007c04880b7000600140494027803e005c00580f30076068c27f80fb008a012400e84c10b0e037ca168825102211a441583e100de041c04685372b9e02fc05e80ed01ca497c2ac400b802e002c019803b1362012400e801f01be573c010c06d0042228440b91d90115008607a806f08da0232005c00b002e02f2005c04b002e01240368017003a00c406e803b00424764408889b0072021c00f819d0016023423692e324ba018423f84f5006e570c049400b802e02e40b4801d0206037401d80490a6e002c23c94512a16157c27a851f04f23c64b2f8973004e11fa018c0170032007c2b58049002e16ac025804d01ca00cc01d91d918ba246c40883e7105601b465f80bb0d5200c44268340809b005c051404b803a005c08540498166007201ec0df0039007e00e8017003e00d606e803a803f005c00e810b007a005c00c801d0166007c00b806c803f4764408889b003a00d400b804909ea3f4c34f8081006a007c0ff889480930b94a8d403d806a15cc00f80170e9a54bc0d881c3007a030404b838701420104028403d806a007c2b9874d0ee6541c260820b03fe46c43f34035802e003200fc017001a005c00f803b0067037400e40318262033200fc01f002e009635480468047011401c8de4803f007c010c0170031007e00e8573002e54bc0118173003e020c06380af0812066c0128021013216b401983e5132a26241008a728043005c00f86a30105007e00e84c10ae6475c010801f2a5e15cc00b8031214200d40644031803a005ca97802302e6037c01880d500ce2b7c1bb819b041647f452d880d05b207ba018c01d002e54bc0118173003e00c42b980358066255c2d2403387c207fc10590e70a92167a018c09b0186102456f83770416296a012c01d098215cc8eb80218c120082011c4c1012a03dc1fd954c803f007433d952f098215cc8eb80170206037ca6386e9003e008401180d50196010485040238112255c394918b040900863748103098215cc25380490e35007e2b991d7015606c48f9401d809e005e06c80d1003a005c17582e90042007c06c80d306ca06dc1b3838505560abc96484170eea328a00ec01706520cd401080d7051e0ccc00f82cb01b20d941d081b72cc60d9a00bc0d701b2009401185370b5607cc3d785470a86151401082e7052600c4719851b2b92133c078801f01524524080935902361b6c2218017003a5744aa185f480632ed45c28b1f17660d6c098834111ca238c4918833108e4e3c5bf8153019a2e9c5db80fb07c6259c5d64025804614dc06c80210f5e035c0f985ab004a00c41738293090a38cc5da8b8517662ec41a088e511c6248c42394cb063a0c7c066403181b2008406b8025004614dc173803108d2034c11c827100d611fc01e8183011e516c40340318ac24f9421f814b0bee09c40c1944908fd0096011853701e2036401081f32b921ebc00f80d70b5615242a682e70526009471984cf015210fc9ac9148804b2e1458f8bb3176204c41a088e511c620cc423940b019a2e9c18e89532959008e00f81f30b921e7c011916300fe133c23394270c660b2a011c02303e617243cf84cf0b8e15f400f80d91e62572406b80312ba2033c012807d02261c9c2af863d090a10ec2fa9298806307ccae484cf0046034c2e4879f0b8e15f400f80d901ae3cc40108033009600c48a4813d05563062019c1f32b92133c01180d30b921e7c2e3857b0afa) (q (ReplayFast.packedGroup 4 0x1072008c00721360b5a007c005003605a400c842d000a03f40008449000e21ec004800308da00fc00a805b00d64b9c1c38011228a003c24285590a561144452880f016a0c8c1a9838303020d42008c005002a006407e80010892001c43d8009000611b401f84f50a3e10cc44b88a32d5600440c98e61062a0c8c1e88382802300143138073001210b407e92e702d2016c60884852b5a00440078e610305006600a81c300320bec002801d0a32593200cc01903c50076002801b828e09aa00cc2ef05d252f200ac01505f6002400180fd08fe4b8c0c14015802a005e07e8182802b0024001806b26ae11fc23492fc802300440ab400580d20012008c1e9000900360f8800480170364002c04f006a002c00c80170102013c0028047002a19b4036800d00020044948809302d22f3c1f080e708d22a1a00bc04f001a19ec018400b804a001600a804f0cda01b40058005009e003400c809301e62f3c01d808d034e50b440688111146202400b867b09860f847fa846900064b8c99a8e61091600043768281002244d41ce4017809e00c4006400b804e0074002800d010e002c01f801907c211a432b8775264900160278035009e037c027800d001651cc00b8001009e003433080150cda008c2348029000a070420b901d2b86187c06d8590800b) (ReplayFast.packedGroup 3 0x580170006002400080070055000e002800280130004005811d00160422002c00b00a60014005800100550016005801b000e00143bf800d0002080ca5b8f1b0aa615dc3f180090f59003620b8005801a002c00380fd070e0e5c0c1800525560b240208254801b002c3b9801a801300342834005869a007407e8183000a001c001c0090006000418b839704de004c12a40058022003c07e82330012000c1b58015000a0c1c8ec81e3102200bc120401580121802008d1e50a320bec00281c32c9a006a007c00f0032005400480030002007407e909b00220c0417f81b50026096a00ec33d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40162 : (runProg 6 (evenMask 217) (s40162,get4 s40162 0) p40162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h24 h38 h52 h56 h72 h80 h85 h102 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40162 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3341,Z7525,(R u1 Z3 1)⟩,⟨(R u80 Z806 80),(R Z4320 u22 22),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u91 Z1597 91),(R Z5735 u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2561,Z6861,Z2561,Z2561⟩⟩,⟨⟨(R u65 Z129 65),Z3593,(R (R Z7693 u52 52) u116 116),(R u65 Z129 65)⟩,⟨(R u24 Z995 24),Z4520,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u108 Z1859 108),Z6204,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u56 Z2813 56),(R (R Z7012 u52 52) u116 116),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z466,Z3805,Z7807,Z466⟩,⟨Z1344,Z4684,Z1344,Z1344⟩,⟨Z2136,Z6578,Z2136,Z2136⟩,⟨(R u121 Z2980 121),Z7151,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z643,Z4134,Z643,Z643⟩,⟨Z1469,(R Z5193 u22 22),Z1469,Z1469⟩,⟨(R u101 Z2320 101),Z6742,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3206,(R (R Z7287 u52 52) u116 116),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3388,Z7545,(R u65 Z24 65)⟩,⟨(R u65 Z872 65),Z4380,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5978 u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2591 u116 116),Z6892,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3641,(R (R Z7729 u52 52) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1067 u22 22),Z4556,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u101 Z1901 101),Z6264,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2867 56),Z7048,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z504,Z3859,Z7840,Z504⟩,⟨(R u27 Z1367 27),(R Z4956 u22 22),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2160,Z6619,Z2160,Z2160⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7184 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z688,Z4180,Z688,Z688⟩,⟨Z1510,Z5328,Z1510,Z1510⟩,⟨(R (R Z2376 u102 102) u112 112),Z6762,(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3251,(R Z7330 u85 85),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3447,(R (R (R Z7584 u52 52) u85 85) u116 116),(R u1 Z40 1)⟩,⟨Z918,Z4436,Z918,Z918⟩,⟨(R Z1760 u102 102),Z6020,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2700,Z6924,Z2700,Z2700⟩⟩,⟨⟨(R Z321 u8 8),Z3697,Z7760,(R Z321 u8 8)⟩,⟨(R u24 Z1158 24),(R Z4594 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z1986 101),(R (R Z6388 u52 52) u116 116),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2929 57),(R (R Z7091 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z554 91),Z3883,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),Z5082,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2222,(R (R Z6676 u52 52) u116 116),Z2222,Z2222⟩,⟨(R u121 Z3143 121),(R Z7222 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4228 u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1538,(R Z5402 u112 112),Z1538,Z1538⟩,⟨Z2420,Z6804,Z2420,Z2420⟩,⟨(R u56 Z3275 56),Z7367,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z87,Z3524,(R (R (R Z7608 u52 52) u85 85) u116 116),Z87⟩,⟨Z936,Z4476,Z936,Z936⟩,⟨Z1813,(R (R Z6086 u52 52) u116 116),Z1813,Z1813⟩,⟨Z2753,Z6991,Z2753,Z2753⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3757,Z7785,(R (R u72 Z402 72) u88 88)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4642,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u57 Z2067 57),(R (R Z6518 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2948 57),Z7129,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4086,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1423 91),Z5128,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R u108 Z2275 108) u112 112),Z6715,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3186,(R (R Z7261 u52 52) u116 116),Z3186,Z3186⟩⟩,⟨⟨(R Z746 u16 16),Z4272,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u27 Z1558 27),(R (R Z5481 u22 22) u112 112),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2493 57),Z6842,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3313 u112 112),Z7390,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3353,Z7529,(R u1 Z9 1)⟩,⟨(R u80 (R u72 Z814 72) 80),(R Z4328 u22 22),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u24 Z1621 24),(R Z5796 u112 112),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2565 u52 52),Z6872,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z161,Z3603,Z7702,Z161⟩,⟨(R u24 Z1006 24),(R Z4528 u112 112),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1880 37),(R (R Z6218 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2847,Z7022,Z2847,Z2847⟩⟩,⟨⟨Z475,Z3823,Z7811,Z475⟩,⟨Z1350,Z4692,Z1350,Z1350⟩,⟨(R Z2143 u44 44),Z6598,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7163 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z665,Z4146,Z665,Z665⟩,⟨Z1489,(R Z5211 u22 22),Z1489,Z1489⟩,⟨Z2330,Z6747,Z2330,Z2330⟩,⟨Z3210,Z7291,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,Z7555,(R u65 Z28 65)⟩,⟨Z887,Z4390,Z887,Z887⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5994,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2606,Z6901,Z2606,Z2606⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3651,Z7740,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1141,Z4566,Z1141,Z1141⟩,⟨Z1958,(R (R Z6280 u52 52) u116 116),Z1958,Z1958⟩,⟨(R u56 (R u24 Z2874 24) 56),Z7052,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨Z509,Z3863,(R (R Z7849 u52 52) u116 116),Z509⟩,⟨(R u91 Z1378 91),(R Z5058 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2168,Z6623,Z2168,Z2168⟩,⟨(R Z3100 u116 116),Z7204,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z694 u16 16),Z4198,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1521 u22 22),Z5353,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2381 u102 102) u112 112),Z6770,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3259,(R (R Z7349 u52 52) u116 116),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R Z7591 u85 85),(R u1 Z44 1)⟩,⟨Z924,Z4446,Z924,Z924⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u37 Z2710 37),Z6931,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z326,Z3716,(R (R Z7764 u52 52) u116 116),Z326⟩,⟨(R (R Z1195 u85 85) u88 88),Z4604,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1996 101),(R Z6425 u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2934 121),(R Z7096 u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z560,Z4052,Z560,Z560⟩,⟨(R u27 Z1395 27),(R Z5091 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2257 108),(R (R Z6690 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3155,(R Z7226 u85 85),Z3155,Z3155⟩⟩,⟨⟨(R u80 Z713 80),Z4236,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1543,(R Z5441 u22 22),Z1543,Z1543⟩,⟨(R Z2431 u112 112),(R Z6812 u85 85),(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨(R u56 Z3279 56),Z7372,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3563,(R (R (R Z7619 u52 52) u85 85) u116 116),(R u1 Z91 1)⟩,⟨(R u27 Z954 27),(R Z4486 u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,(R (R Z6153 u52 52) u116 116),Z1818,Z1818⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6997 u52 52) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z417 1),Z3762,Z7789,(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4650 u112 112),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2096 121),Z6550,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2952 57),Z7135,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z4096 u112 112),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u91 Z1427 91),Z5154,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2284 37),Z6721,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3193,Z7267,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z752 80),(R Z4286 u112 112),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1566 27),(R Z5507 u22 22),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),Z6846,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3317,Z7395,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R (R Z7535 u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z830,(R (R Z4344 u22 22) u112 112),Z830,Z830⟩,⟨(R u80 Z1642 80),(R (R Z5939 u52 52) u116 116),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2577,Z6876,Z2577,Z2577⟩⟩,⟨⟨(R Z166 u8 8),Z3616,(R (R Z7719 u52 52) u116 116),(R Z166 u8 8)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4536,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u37 Z1885 37),Z6229,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2853 u120 120),(R (R Z7027 u52 52) u116 116),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z483,Z3833,Z7815,Z483⟩,⟨Z1354,Z4722,Z1354,Z1354⟩,⟨Z2150,Z6610,Z2150,Z2150⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7168 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z670,Z4156,Z670,Z670⟩,⟨(R Z1498 u85 85),Z5266,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2348,Z6753,Z2348,Z2348⟩,⟨Z3234,Z7315,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,Z7560,(R u65 Z32 65)⟩,⟨(R Z906 u22 22),Z4416,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1733 u38 38),Z6000,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2633,Z6909,Z2633,Z2633⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3666,Z7745,(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4578,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z1962 37),(R Z6349 u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2915 57),Z7062,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z518 27),Z3873,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),Z5072,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2193 u44 44),(R (R Z6658 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3112 57),Z7209,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4206,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R Z1526 u22 22),Z5373,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2389,(R (R Z6775 u52 52) u116 116),Z2389,Z2389⟩,⟨(R u56 Z3266 56),Z7354,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3479,(R Z7595 u85 85),(R u65 Z64 65)⟩,⟨Z928,Z4460,Z928,Z928⟩,⟨Z1787,(R Z6050 u85 85),Z1787,Z1787⟩,⟨(R u37 Z2719 37),(R Z6963 u85 85),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u72 Z380 72),Z3724,Z7770,(R u72 Z380 72)⟩,⟨(R Z1199 u88 88),Z4616,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2000 101),(R (R (R Z6436 u52 52) u85 85) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2939 121),(R Z7104 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4068,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1399 27),(R Z5101 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2264 108),(R (R Z6694 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3174,Z7247,Z3174,Z3174⟩⟩,⟨⟨Z717,Z4250,Z717,Z717⟩,⟨Z1547,(R Z5451 u22 22),Z1547,Z1547⟩,⟨Z2438,(R Z6816 u85 85),Z2438,Z2438⟩,⟨Z3283,Z7376,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z113,Z3570,(R Z7626 u85 85),Z113⟩,⟨(R u91 Z973 91),Z4496,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1831,Z6160,Z1831,Z1831⟩,⟨(R (R Z2800 u102 102) u120 120),Z7003,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3776,(R (R Z7793 u52 52) u116 116),(R u65 Z441 65)⟩,⟨Z1307,(R Z4662 u112 112),Z1307,Z1307⟩,⟨(R u121 Z2109 121),(R (R Z6556 u52 52) u116 116),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2956 57),Z7140,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4110,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1446,(R Z5165 u112 112),Z1446,Z1446⟩,⟨(R u37 Z2296 37),Z6726,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3197,Z7271,Z3197,Z3197⟩⟩,⟨⟨(R u80 Z758 80),Z4302,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1580 91),Z5606,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),(R (R Z6852 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3323,(R Z7495 u85 85),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3382,Z7541,(R u65 Z20 65)⟩,⟨(R u1 Z842 1),(R Z4360 u22 22),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u80 Z1651 80),Z5965,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2587,Z6881,Z2587,Z2587⟩⟩,⟨⟨(R u72 Z185 72),Z3633,(R (R Z7723 u52 52) u116 116),(R u72 Z185 72)⟩,⟨Z1060,Z4548,Z1060,Z1060⟩,⟨(R u101 Z1896 101),(R Z6241 u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2857 u120 120),(R (R Z7033 u52 52) u116 116),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z492,Z3840,Z7834,Z492⟩,⟨Z1358,Z4732,Z1358,Z1358⟩,⟨(R u108 Z2156 108),(R (R Z6615 u52 52) u116 116),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z3052,Z7177,Z3052,Z3052⟩⟩,⟨⟨Z678,Z4166,Z678,Z678⟩,⟨Z1503,(R (R Z5320 u22 22) u112 112),Z1503,Z1503⟩,⟨(R Z2354 u38 38),Z6758,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3241,(R Z7323 u85 85),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,Z7564,(R u1 Z36 1)⟩,⟨Z911,Z4428,Z911,Z911⟩,⟨(R Z1737 u38 38),(R (R Z6014 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2642 u116 116),Z6916,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u72 Z287 72),Z3690,(R (R Z7755 u52 52) u116 116),(R u72 Z287 72)⟩,⟨(R u24 Z1151 24),Z4586,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u37 Z1972 37),Z6377,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2923 57),Z7067,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z531 27),Z3879,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z5078,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2203 108),Z6669,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3136 121),Z7213,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z705,Z4216,Z705,Z705⟩,⟨Z1531,(R Z5383 u112 112),Z1531,Z1531⟩,⟨Z2401,Z6796,Z2401,Z2401⟩,⟨Z3270,Z7361,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,(R Z7602 u85 85),(R u65 Z68 65)⟩,⟨Z932,Z4468,Z932,Z932⟩,⟨Z1799,Z6068,Z1799,Z1799⟩,⟨(R u101 Z2732 101),Z6982,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3749,Z7774,(R u80 (R u72 Z388 72) 80)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4628,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u56 Z2028 56),Z6494,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u121 Z2943 121),Z7122,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4078,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u27 Z1403 27),(R Z5120 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6698 u52 52) u116 116),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3180,Z7254,Z3180,Z3180⟩⟩,⟨⟨Z738,Z4263,Z738,Z738⟩,⟨Z1551,(R Z5462 u22 22),Z1551,Z1551⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6835 u52 52) u116 116),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3297,Z7386,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R Z7631 u85 85),(R u65 Z118 65)⟩,⟨(R u91 Z982 91),Z4512,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z1849 108),Z6189,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7007,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z455,Z3786,Z7803,Z455⟩,⟨Z1329,(R Z4670 u112 112),Z1329,Z1329⟩,⟨Z2124,Z6566,Z2124,Z2124⟩,⟨(R u121 Z2976 121),Z7147,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z621,Z4127,Z621,Z621⟩,⟨Z1457,(R Z5176 u112 112),Z1457,Z1457⟩,⟨(R u101 Z2311 101),Z6732,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3201,Z7282,Z3201,Z3201⟩⟩,⟨⟨Z768,Z4312,Z768,Z768⟩,⟨(R u91 Z1590 91),Z5670,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2547,Z6857,Z2547,Z2547⟩,⟨Z3331,(R Z7499 u85 85),Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3343,Z7526,(R u1 Z5 1)⟩,⟨(R u80 (R u72 Z808 72) 80),(R Z4322 u22 22),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u91 Z1598 91),(R Z5736 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2562 u52 52),Z6862,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u65 Z130 65),Z3596,Z7695,(R u65 Z130 65)⟩,⟨(R u24 Z1000 24),Z4522,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u108 Z1862 108),Z6209,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u56 Z2815 56),Z7013,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z469,Z3809,(R (R Z7808 u52 52) u116 116),Z469⟩,⟨Z1345,Z4686,Z1345,Z1345⟩,⟨Z2137,(R (R Z6586 u52 52) u116 116),Z2137,Z2137⟩,⟨(R u121 Z2981 121),(R (R Z7159 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z644,Z4140,Z644,Z644⟩,⟨Z1470,Z5196,Z1470,Z1470⟩,⟨(R u101 Z2322 101),(R (R Z6744 u52 52) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3207,(R (R Z7288 u52 52) u116 116),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3390,Z7552,(R u65 Z25 65)⟩,⟨(R Z878 u85 85),Z4382,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5986,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2592,Z6893,Z2592,Z2592⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3642,Z7733,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1138,Z4560,Z1138,Z1138⟩,⟨(R u101 Z1902 101),Z6269,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 (R u24 Z2868 24) 56),(R (R Z7049 u52 52) u116 116),(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨Z506,Z3860,(R (R Z7843 u52 52) u116 116),Z506⟩,⟨(R u27 Z1368 27),(R Z4965 u22 22),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2161,Z6620,Z2161,Z2161⟩,⟨(R u108 Z3090 108),Z7185,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z689,Z4184,Z689,Z689⟩,⟨Z1512,Z5330,Z1512,Z1512⟩,⟨(R (R Z2377 u102 102) u112 112),Z6763,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3252,(R Z7331 u85 85),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3449,(R Z7586 u85 85),(R u1 Z41 1)⟩,⟨Z920,Z4438,Z920,Z920⟩,⟨(R Z1761 u102 102),Z6022,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u37 Z2703 37),Z6926,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3708,Z7761,(R Z322 u8 8)⟩,⟨Z1164,(R Z4596 u112 112),Z1164,Z1164⟩,⟨(R u101 Z1987 101),(R Z6405 u85 85),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2931 121),Z7092,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z555 91),Z3885,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1392 91),Z5086,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2251 108),Z6684,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z3144 121),(R (R (R Z7223 u52 52) u85 85) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z710 80),Z4230,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1539,(R Z5431 u22 22),Z1539,Z1539⟩,⟨Z2427,Z6805,Z2427,Z2427⟩,⟨Z3276,Z7368,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z88,Z3525,(R Z7609 u85 85),Z88⟩,⟨(R u27 Z941 27),Z4480,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1814,(R (R Z6087 u52 52) u116 116),Z1814,Z1814⟩,⟨(R u56 Z2754 56),Z6992,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z406,Z3758,Z7786,Z406⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4644,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u57 Z2076 57),Z6528,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2949 57),Z7131,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4088,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1424 91),Z5136,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2276,Z6717,Z2276,Z2276⟩,⟨Z3187,Z7263,Z3187,Z3187⟩⟩,⟨⟨(R Z747 u16 16),Z4276,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u27 Z1559 27),(R Z5487 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2497 57),Z6843,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R (R Z3314 u112 112) u120 120),(R (R Z7392 u52 52) u116 116),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3359,Z7530,(R u1 Z10 1)⟩,⟨(R u80 (R u72 Z817 72) 80),(R Z4332 u22 22),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1629 u16 16),Z5805,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2567 u52 52),Z6873,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R Z162 u8 8),Z3613,Z7703,(R Z162 u8 8)⟩,⟨Z1018,Z4530,Z1018,Z1018⟩,⟨(R u37 Z1881 37),(R (R Z6219 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2849,(R (R Z7023 u52 52) u116 116),Z2849,Z2849⟩⟩,⟨⟨Z477,Z3824,(R (R Z7812 u52 52) u116 116),Z477⟩,⟨Z1351,Z4700,Z1351,Z1351⟩,⟨(R u108 Z2144 108),Z6600,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7165,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z666,Z4148,Z666,Z666⟩,⟨(R Z1494 u85 85),(R Z5214 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2341,Z6748,Z2341,Z2341⟩,⟨Z3211,(R Z7307 u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,Z7556,(R u65 Z29 65)⟩,⟨Z898,Z4398,Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5997,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2613,Z6906,Z2613,Z2613⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3652,Z7742,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4568,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u37 Z1959 37),Z6287,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 (R u24 Z2875 24) 56),(R Z7055 u85 85),(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨Z510,Z3864,(R (R Z7850 u52 52) u116 116),Z510⟩,⟨(R u91 Z1379 91),Z5059,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2170,Z6624,Z2170,Z2170⟩,⟨Z3105,Z7205,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z698 80),Z4200,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R Z1522 u22 22),(R Z5356 u112 112),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2382,Z6771,Z2382,Z2382⟩,⟨Z3260,Z7350,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R Z7592 u85 85),(R u1 Z45 1)⟩,⟨Z925,Z4448,Z925,Z925⟩,⟨Z1773,Z6034,Z1773,Z1773⟩,⟨(R u37 Z2712 37),Z6949,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u72 Z334 72),Z3718,(R (R Z7765 u52 52) u116 116),(R u72 Z334 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4610,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1997 101),(R Z6429 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2935 121),(R Z7099 u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,⟨(R u27 Z1396 27),(R Z5092 u22 22),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2258 108),(R (R Z6691 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3158,Z7238,Z3158,Z3158⟩⟩,⟨⟨Z714,Z4242,Z714,Z714⟩,⟨Z1544,(R Z5442 u22 22),Z1544,Z1544⟩,⟨(R Z2432 u112 112),(R Z6813 u85 85),(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3280,(R (R Z7373 u52 52) u116 116),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R Z7620 u85 85),(R u1 Z92 1)⟩,⟨(R u91 Z964 91),(R Z4488 u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1819,(R (R Z6154 u52 52) u116 116),Z1819,Z1819⟩,⟨Z2784,Z6998,Z2784,Z2784⟩⟩,⟨⟨Z429,Z3763,Z7790,Z429⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4652 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u121 Z2100 121),Z6552,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2953 57),Z7136,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z605,Z4098,Z605,Z605⟩,⟨(R u91 Z1428 91),Z5155,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2285 37),Z6722,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3194,(R (R Z7268 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u80 Z753 80),(R Z4288 u112 112),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1570 27),Z5588,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2519 121),Z6848,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3319,Z7396,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3376,Z7536,(R u1 Z17 1)⟩,⟨(R u1 Z833 1),(R Z4346 u22 22),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u80 Z1644 80),Z5954,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2584,(R (R Z6878 u52 52) u116 116),Z2584,Z2584⟩⟩,⟨⟨(R Z167 u8 8),Z3619,Z7720,(R Z167 u8 8)⟩,⟨(R (R Z1038 u88 88) u116 116),Z4542,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6230,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2854 u120 120),Z7030,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z484,Z3835,Z7816,Z484⟩,⟨Z1355,Z4724,Z1355,Z1355⟩,⟨Z2152,Z6612,Z2152,Z2152⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7169 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z671,Z4160,Z671,Z671⟩,⟨(R Z1499 u85 85),(R Z5313 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2350 u38 38),Z6754,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3236,(R (R Z7316 u52 52) u116 116),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3434,(R (R Z7561 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R Z908 u22 22),Z4420,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1734 u38 38),Z6005,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2636,Z6911,Z2636,Z2636⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3668,Z7746,(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R Z1146 u85 85),Z4580,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1969 37),Z6366,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2916 57),(R (R Z7064 u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z520 27),Z3874,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1383 91),(R Z5073 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2197 108),(R (R Z6659 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3118 57),Z7210,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z702,Z4208,Z702,Z702⟩,⟨Z1527,(R Z5375 u112 112),Z1527,Z1527⟩,⟨Z2391,Z6776,Z2391,Z2391⟩,⟨Z3267,(R (R Z7358 u52 52) u116 116),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3483,(R Z7596 u85 85),(R u65 Z65 65)⟩,⟨Z929,Z4462,Z929,Z929⟩,⟨Z1788,(R Z6052 u85 85),Z1788,Z1788⟩,⟨(R u37 Z2720 37),(R Z6965 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3742,Z7771,(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1200 u85 85),(R Z4622 u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2009,(R Z6440 u85 85),Z2009,Z2009⟩,⟨(R u121 Z2940 121),(R Z7105 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4070,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1400 27),Z5115,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2265 108),(R (R Z6695 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3177,Z7249,Z3177,Z3177⟩⟩,⟨⟨Z722,Z4252,Z722,Z722⟩,⟨Z1548,(R Z5452 u22 22),Z1548,Z1548⟩,⟨Z2443,(R Z6817 u85 85),Z2443,Z2443⟩,⟨(R u56 Z3284 56),Z7383,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R (R (R Z7627 u52 52) u85 85) u116 116),(R u65 Z115 65)⟩,⟨(R u91 Z977 91),Z4502,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6168,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7004,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3780,Z7794,(R u65 Z443 65)⟩,⟨Z1321,(R Z4664 u112 112),Z1321,Z1321⟩,⟨Z2112,Z6558,Z2112,Z2112⟩,⟨(R u121 Z2973 121),(R (R Z7141 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4114,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1447,Z5171,Z1447,Z1447⟩,⟨(R u101 Z2304 101),(R (R Z6727 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3198,Z7278,Z3198,Z3198⟩⟩,⟨⟨(R u80 Z759 80),Z4304,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1584 91),Z5615,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),Z6853,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3325,(R Z7496 u85 85),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R (R Z7542 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z852,(R Z4362 u22 22),Z852,Z852⟩,⟨(R Z1654 u88 88),Z5966,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2588 u116 116),Z6882,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R u72 Z186 72),Z3635,Z7726,(R u72 Z186 72)⟩,⟨(R Z1063 u22 22),Z4550,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u101 Z1897 101),Z6249,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2858,Z7044,Z2858,Z2858⟩⟩,⟨⟨Z495,Z3841,(R (R Z7837 u52 52) u116 116),Z495⟩,⟨(R u27 Z1362 27),(R Z4906 u22 22),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2157 108),(R (R Z6616 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7178,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z679,Z4168,Z679,Z679⟩,⟨Z1504,(R Z5321 u22 22),Z1504,Z1504⟩,⟨(R Z2355 u38 38),Z6759,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3245,(R Z7324 u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3443,Z7565,(R u1 Z37 1)⟩,⟨Z913,Z4430,Z913,Z913⟩,⟨Z1752,(R (R Z6016 u52 52) u116 116),Z1752,Z1752⟩,⟨(R Z2644 u116 116),Z6921,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z298 u102 102),Z3691,Z7756,(R Z298 u102 102)⟩,⟨(R u24 Z1152 24),Z4588,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u37 Z1973 37),(R (R Z6385 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2924 57),(R Z7082 u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z544 91),Z3880,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z5079,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2205 108),(R (R Z6673 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z3137 121),Z7214,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z706,Z4220,Z706,Z706⟩,⟨Z1534,Z5388,Z1534,Z1534⟩,⟨Z2403,Z6798,Z2403,Z2403⟩,⟨(R u56 Z3272 56),Z7362,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R Z7604 u85 85),(R u65 Z69 65)⟩,⟨Z933,Z4470,Z933,Z933⟩,⟨Z1801,Z6070,Z1801,Z1801⟩,⟨(R u101 Z2734 101),Z6983,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3750,Z7775,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4630,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6496,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2945 121),(R (R Z7124 u52 52) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4080,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u27 Z1404 27),Z5124,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6699 u52 52) u116 116),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3181,Z7255,Z3181,Z3181⟩⟩,⟨⟨Z739,Z4264,Z739,Z739⟩,⟨Z1552,(R Z5464 u22 22),Z1552,Z1552⟩,⟨(R (R Z2461 u16 16) u44 44),Z6837,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3303,Z7387,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,(R Z7632 u85 85),(R u65 Z125 65)⟩,⟨Z985,Z4514,Z985,Z985⟩,⟨(R u108 Z1853 108),Z6198,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2806,Z7008,Z2806,Z2806⟩⟩,⟨⟨Z459,Z3787,(R (R Z7804 u52 52) u116 116),Z459⟩,⟨Z1330,(R Z4672 u112 112),Z1330,Z1330⟩,⟨Z2126,Z6568,Z2126,Z2126⟩,⟨(R u121 Z2977 121),(R (R Z7148 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z639,Z4128,Z639,Z639⟩,⟨Z1461,(R Z5177 u112 112),Z1461,Z1461⟩,⟨(R u101 Z2313 101),Z6737,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3202,(R (R Z7283 u52 52) u116 116),Z3202,Z3202⟩⟩,⟨⟨Z770,(R Z4314 u22 22),Z770,Z770⟩,⟨(R u91 Z1591 91),(R Z5691 u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2551,Z6858,Z2551,Z2551⟩,⟨Z3337,Z7512,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,(R (R Z7527 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u80 Z809 80),(R Z4324 u22 22),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1606,(R Z5737 u112 112),Z1606,Z1606⟩,⟨(R Z2563 u52 52),(R (R Z6870 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z139,Z3598,Z7699,Z139⟩,⟨(R u24 Z1001 24),Z4524,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1867 u116 116),Z6214,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2824,Z7014,Z2824,Z2824⟩⟩,⟨⟨Z471,Z3813,Z7809,Z471⟩,⟨Z1347,Z4688,Z1347,Z1347⟩,⟨(R Z2140 u44 44),(R (R Z6587 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2982 121),Z7160,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z651,Z4142,Z651,Z651⟩,⟨Z1476,Z5198,Z1476,Z1476⟩,⟨Z2325,Z6745,Z2325,Z2325⟩,⟨Z3208,(R (R Z7289 u52 52) u116 116),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3403,(R (R Z7553 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z883,Z4384,Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5990,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2593 u116 116),(R (R Z6897 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3644,(R (R Z7737 u52 52) u116 116),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1139,(R Z4562 u112 112),Z1139,Z1139⟩,⟨(R u101 Z1903 101),(R (R Z6277 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 (R u24 Z2869 24) 56),Z7050,(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨Z507,Z3861,(R (R Z7844 u52 52) u116 116),Z507⟩,⟨(R u27 Z1369 27),Z5010,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2162,Z6621,Z2162,Z2162⟩,⟨(R u108 Z3094 108),Z7187,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z690,Z4188,Z690,Z690⟩,⟨Z1513,(R Z5333 u112 112),Z1513,Z1513⟩,⟨(R (R Z2379 u102 102) u112 112),(R Z6766 u85 85),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3257,Z7343,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3454,(R Z7588 u85 85),(R u1 Z42 1)⟩,⟨Z921,(R Z4442 u112 112),Z921,Z921⟩,⟨Z1762,Z6026,Z1762,Z1762⟩,⟨(R u37 Z2706 37),Z6927,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3712,Z7762,(R Z323 u8 8)⟩,⟨Z1193,Z4598,Z1193,Z1193⟩,⟨(R u101 Z1988 101),(R Z6417 u85 85),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2932 121),Z7093,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3886,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),(R Z5089 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2252 108),Z6688,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3149 121),(R Z7224 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4232,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1540,(R Z5432 u22 22),Z1540,Z1540⟩,⟨(R Z2429 u112 112),(R Z6808 u85 85),(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3277,Z7369,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R Z7610 u85 85),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),Z4482,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1815,(R (R Z6088 u52 52) u116 116),Z1815,Z1815⟩,⟨Z2758,Z6993,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z411 1),Z3760,(R (R Z7787 u52 52) u116 116),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4646,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2086,Z6536,Z2086,Z2086⟩,⟨(R u57 Z2950 57),(R (R Z7133 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z602 80),Z4090,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u91 Z1425 91),Z5138,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z2278 37),(R Z6718 u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3188,Z7264,Z3188,Z3188⟩⟩,⟨⟨(R Z749 u16 16),Z4280,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u27 Z1560 27),(R (R Z5491 u22 22) u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2499 57),(R (R Z6844 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R (R Z3315 u112 112) u120 120),(R (R Z7393 u52 52) u116 116),(R (R Z3315 u112 112) u120 120),(R (R Z3315 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,Z7531,(R u1 Z11 1)⟩,⟨(R u80 (R u72 Z820 72) 80),(R Z4336 u22 22),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u80 Z1635 80),(R Z5841 u112 112),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2573,(R (R Z6874 u52 52) u116 116),Z2573,Z2573⟩⟩,⟨⟨(R Z163 u8 8),Z3614,Z7704,(R Z163 u8 8)⟩,⟨Z1029,Z4532,Z1029,Z1029⟩,⟨(R u37 Z1882 37),(R (R Z6220 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2850,Z7025,Z2850,Z2850⟩⟩,⟨⟨Z478,Z3829,(R (R Z7813 u52 52) u116 116),Z478⟩,⟨Z1352,Z4704,Z1352,Z1352⟩,⟨(R u108 Z2145 108),Z6605,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7166,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z668,Z4150,Z668,Z668⟩,⟨(R Z1495 u85 85),(R (R Z5215 u22 22) u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2342,Z6750,Z2342,Z2342⟩,⟨Z3219,Z7310,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R (R Z7557 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R Z904 u22 22),Z4400,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨(R Z2616 u52 52),Z6907,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z247,Z3661,Z7743,Z247⟩,⟨(R (R Z1143 u85 85) u88 88),Z4570,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u37 Z1960 37),Z6289,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u24 Z2879 24) 56),Z7057,(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨Z511,Z3866,(R (R Z7851 u52 52) u116 116),Z511⟩,⟨(R u91 Z1380 91),Z5065,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2181,Z6626,Z2181,Z2181⟩,⟨(R u57 Z3106 57),Z7206,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z699 80),Z4202,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R Z1524 u22 22),Z5363,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2383,Z6773,Z2383,Z2383⟩,⟨Z3263,Z7351,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R (R (R Z7593 u52 52) u85 85) u116 116),(R u65 Z62 65)⟩,⟨Z926,Z4452,Z926,Z926⟩,⟨Z1774,Z6038,Z1774,Z1774⟩,⟨(R u37 Z2714 37),Z6951,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 Z335 72),Z3719,Z7766,(R u72 Z335 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4612,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z1998 101),(R (R (R Z6433 u52 52) u85 85) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2936 121),(R Z7101 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z567,(R Z4062 u22 22),Z567,Z567⟩,⟨(R u27 Z1397 27),(R (R Z5095 u22 22) u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2259 108),(R (R Z6692 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3168,Z7242,Z3168,Z3168⟩⟩,⟨⟨Z715,Z4244,Z715,Z715⟩,⟨Z1545,(R Z5443 u22 22),Z1545,Z1545⟩,⟨(R Z2433 u112 112),(R (R (R Z6814 u52 52) u85 85) u116 116),(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨(R u56 Z3281 56),Z7374,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3566,(R Z7621 u85 85),(R u1 Z100 1)⟩,⟨(R u91 Z967 91),Z4490,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1822,(R (R Z6155 u52 52) u116 116),Z1822,Z1822⟩,⟨Z2788,Z7000,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z434 65),Z3764,(R (R Z7791 u52 52) u116 116),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4654 u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2102 121),(R (R Z6553 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2954 57),Z7137,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4100,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1429 91),(R Z5158 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2290 37),Z6723,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3195,Z7269,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z754 80),Z4290,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u27 Z1571 27),(R Z5591 u112 112),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2523 121),Z6850,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3321,(R Z7491 u85 85),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,Z7538,(R u1 Z18 1)⟩,⟨(R u1 Z836 1),(R Z4348 u22 22),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1645,Z5962,Z1645,Z1645⟩,⟨Z2585,(R (R Z6879 u52 52) u116 116),Z2585,Z2585⟩⟩,⟨⟨(R u72 Z174 72),Z3620,Z7721,(R u72 Z174 72)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4544,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u101 Z1894 101),Z6232,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2855 u120 120),(R (R Z7031 u52 52) u116 116),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z488,Z3837,Z7817,Z488⟩,⟨Z1356,Z4726,Z1356,Z1356⟩,⟨(R u108 Z2154 108),(R (R Z6613 u52 52) u116 116),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7172,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z676,(R Z4162 u112 112),Z676,Z676⟩,⟨Z1500,(R Z5315 u22 22),Z1500,Z1500⟩,⟨(R Z2351 u38 38),Z6755,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3239,Z7319,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R (R Z7562 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R Z909 u22 22),Z4424,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1735 u38 38),Z6006,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2639,Z6912,Z2639,Z2639⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3670,Z7747,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1147 u88 88),Z4582,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z1970 37),Z6369,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2917 57),Z7065,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z522 27),Z3875,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z5076,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2198 108),(R (R Z6660 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z3123 57),(R (R Z7211 u52 52) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z703,Z4212,Z703,Z703⟩,⟨Z1528,Z5379,Z1528,Z1528⟩,⟨Z2392,Z6777,Z2392,Z2392⟩,⟨Z3268,Z7359,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,(R Z7597 u85 85),(R u65 Z66 65)⟩,⟨Z930,Z4464,Z930,Z930⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨Z2722,(R (R (R Z6967 u52 52) u85 85) u116 116),Z2722,Z2722⟩⟩,⟨⟨(R u72 Z383 72),Z3743,(R (R Z7772 u52 52) u116 116),(R u72 Z383 72)⟩,⟨(R u24 Z1206 24),(R Z4624 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2011,(R Z6443 u85 85),Z2011,Z2011⟩,⟨(R u121 Z2941 121),(R Z7106 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4072,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1401 27),Z5116,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2269 108),(R (R Z6696 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3178,Z7251,Z3178,Z3178⟩⟩,⟨⟨Z724,(R Z4256 u22 22),Z724,Z724⟩,⟨Z1549,(R Z5454 u22 22),Z1549,Z1549⟩,⟨Z2449,Z6829,Z2449,Z2449⟩,⟨Z3291,(R (R Z7384 u52 52) u116 116),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,(R (R (R Z7628 u52 52) u85 85) u116 116),(R u65 Z116 65)⟩,⟨(R u91 Z979 91),Z4508,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1846 108),(R Z6181 u85 85),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7005 u52 52) u116 116),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3782,Z7795,(R u65 Z447 65)⟩,⟨Z1324,(R Z4666 u112 112),Z1324,Z1324⟩,⟨Z2117,Z6562,Z2117,Z2117⟩,⟨(R u121 Z2974 121),Z7144,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4116,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1450,(R Z5172 u112 112),Z1450,Z1450⟩,⟨(R u101 Z2307 101),Z6730,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3199,(R (R Z7279 u52 52) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u80 Z760 80),Z4306,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1585 91),(R Z5636 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,Z6854,Z2537,Z2537⟩,⟨Z3326,(R (R (R Z7497 u52 52) u85 85) u116 116),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,Z7543,(R u65 Z22 65)⟩,⟨(R u65 Z859 65),(R Z4364 u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1659,Z5973,Z1659,Z1659⟩,⟨(R Z2589 u116 116),Z6883,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z191,Z3637,(R (R Z7727 u52 52) u116 116),Z191⟩,⟨(R Z1065 u22 22),Z4552,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u101 Z1898 101),Z6261,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2862 56),Z7045,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z497,Z3854,(R (R Z7838 u52 52) u116 116),Z497⟩,⟨(R u27 Z1363 27),(R Z4937 u22 22),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2158 108),Z6617,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z3074 u52 52),Z7180,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z680,Z4172,Z680,Z680⟩,⟨Z1506,(R Z5326 u22 22),Z1506,Z1506⟩,⟨Z2361,(R (R Z6760 u52 52) u116 116),Z2361,Z2361⟩,⟨Z3246,(R Z7326 u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,Z7566,(R u1 Z38 1)⟩,⟨Z914,Z4432,Z914,Z914⟩,⟨Z1758,Z6017,Z1758,Z1758⟩,⟨(R Z2645 u116 116),Z6922,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z300,Z3692,Z7758,Z300⟩,⟨(R u24 Z1154 24),Z4590,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u37 Z1974 37),(R (R Z6386 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2925 57),Z7087,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),Z5080,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2207,(R (R Z6674 u52 52) u116 116),Z2207,Z2207⟩,⟨(R u121 Z3138 121),(R Z7217 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z707,Z4224,Z707,Z707⟩,⟨Z1535,(R Z5397 u112 112),Z1535,Z1535⟩,⟨Z2404,(R (R Z6802 u52 52) u116 116),Z2404,Z2404⟩,⟨(R u56 Z3273 56),Z7364,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R Z7606 u85 85),(R u65 Z70 65)⟩,⟨Z934,Z4472,Z934,Z934⟩,⟨Z1808,Z6082,Z1808,Z1808⟩,⟨(R u101 Z2738 101),Z6986,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3754,Z7782,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z4632,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u72 Z2044 72),Z6509,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2946,Z7126,Z2946,Z2946⟩⟩,⟨⟨Z593,Z4082,Z593,Z593⟩,⟨(R u91 Z1421 91),Z5125,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2273 108),(R (R Z6700 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3182,Z7256,Z3182,Z3182⟩⟩,⟨⟨Z742,Z4268,Z742,Z742⟩,⟨Z1553,(R (R Z5466 u22 22) u112 112),Z1553,Z1553⟩,⟨Z2488,Z6839,Z2488,Z2488⟩,⟨(R (R Z3311 u112 112) u120 120),(R (R Z7388 u52 52) u116 116),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7688,(R u65 Z126 65)⟩,⟨Z989,Z4516,Z989,Z989⟩,⟨(R u108 Z1855 108),Z6201,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 Z2807 56),Z7010,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z462,Z3789,Z7805,Z462⟩,⟨Z1331,Z4676,Z1331,Z1331⟩,⟨Z2134,Z6570,Z2134,Z2134⟩,⟨(R u121 Z2978 121),Z7149,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z640,(R Z4130 u22 22),Z640,Z640⟩,⟨Z1462,Z5181,Z1462,Z1462⟩,⟨(R u101 Z2316 101),Z6738,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3203,Z7284,Z3203,Z3203⟩⟩,⟨⟨Z776,(R Z4316 u22 22),Z776,Z776⟩,⟨(R u91 Z1592 91),(R Z5710 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2558,(R (R Z6859 u52 52) u116 116),Z2558,Z2558⟩,⟨Z3339,(R (R Z7518 u52 52) u116 116),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3352,Z7528,(R u1 Z8 1)⟩,⟨(R u80 (R u72 Z811 72) 80),(R Z4326 u22 22),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u24 Z1608 24),Z5751,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R Z2564 u52 52),Z6871,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z141,Z3602,(R (R Z7701 u52 52) u116 116),Z141⟩,⟨Z1003,(R Z4526 u112 112),Z1003,Z1003⟩,⟨(R u37 Z1879 37),(R (R Z6217 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2832,Z7015,Z2832,Z2832⟩⟩,⟨⟨Z472,Z3816,Z7810,Z472⟩,⟨Z1349,Z4690,Z1349,Z1349⟩,⟨(R Z2141 u44 44),(R (R Z6588 u52 52) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2998,Z7162,Z2998,Z2998⟩⟩,⟨⟨Z660,Z4144,Z660,Z660⟩,⟨Z1483,(R Z5208 u22 22),Z1483,Z1483⟩,⟨Z2329,Z6746,Z2329,Z2329⟩,⟨Z3209,Z7290,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3408,Z7554,(R u65 Z27 65)⟩,⟨Z885,Z4388,Z885,Z885⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5992,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2594,Z6900,Z2594,Z2594⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3645,Z7738,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1140,(R Z4564 u112 112),Z1140,Z1140⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z6278 u52 52) u116 116),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u56 Z2873 56),Z7051,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z508,Z3862,(R (R Z7845 u52 52) u116 116),Z508⟩,⟨(R u27 Z1377 27),Z5057,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2163,Z6622,Z2163,Z2163⟩,⟨(R u108 Z3097 108),(R Z7202 u85 85),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z691,Z4192,Z691,Z691⟩,⟨Z1519,Z5342,Z1519,Z1519⟩,⟨(R Z2380 u102 102),Z6769,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3258,Z7344,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R Z7589 u85 85),(R u1 Z43 1)⟩,⟨Z922,(R Z4444 u112 112),Z922,Z922⟩,⟨(R Z1763 u102 102),Z6028,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u37 Z2708 37),(R (R Z6928 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3713,(R (R Z7763 u52 52) u116 116),(R Z324 u8 8)⟩,⟨Z1194,Z4600,Z1194,Z1194⟩,⟨(R u101 Z1995 101),(R Z6418 u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2933 121),Z7094,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4050,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1394,(R Z5090 u22 22),Z1394,Z1394⟩,⟨(R u108 Z2253 108),(R (R Z6689 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3150 121),(R Z7225 u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4234,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1541,(R Z5433 u22 22),Z1541,Z1541⟩,⟨(R Z2430 u112 112),(R Z6810 u85 85),(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨(R u56 Z3278 56),Z7371,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,(R Z7611 u85 85),(R u1 Z90 1)⟩,⟨(R u27 Z951 27),Z4484,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1817,Z6138,Z1817,Z1817⟩,⟨(R u56 Z2764 56),Z6995,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3761,Z7788,(R u1 Z415 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4648,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u121 Z2093 121),Z6538,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2951 57),Z7134,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4094 u112 112),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u91 Z1426 91),Z5146,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2281 37),Z6720,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3192,Z7266,Z3192,Z3192⟩⟩,⟨⟨(R u80 Z751 80),Z4284,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1565 27),(R (R Z5493 u22 22) u112 112),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2506 57),Z6845,(R u57 Z2506 57),(R u57 Z2506 57)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7394 u52 52) u116 116),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3373,Z7534,(R u1 Z15 1)⟩,⟨(R (R u80 Z826 80) u112 112),(R (R Z4342 u22 22) u112 112),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨Z1636,(R Z5851 u112 112),Z1636,Z1636⟩,⟨Z2574,Z6875,Z2574,Z2574⟩⟩,⟨⟨(R Z164 u8 8),Z3615,(R (R Z7708 u52 52) u116 116),(R Z164 u8 8)⟩,⟨(R Z1036 u88 88),Z4534,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1883 37),Z6225,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2852,Z7026,Z2852,Z2852⟩⟩,⟨⟨Z481,Z3830,(R (R Z7814 u52 52) u116 116),Z481⟩,⟨Z1353,Z4708,Z1353,Z1353⟩,⟨(R u108 Z2147 108),Z6606,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7167 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z669,Z4152,Z669,Z669⟩,⟨Z1496,(R Z5221 u22 22),Z1496,Z1496⟩,⟨Z2345,(R Z6751 u85 85),Z2345,Z2345⟩,⟨Z3233,Z7312,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,Z7558,(R u65 Z31 65)⟩,⟨(R Z905 u22 22),Z4404,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1726,Z5999,Z1726,Z1726⟩,⟨Z2632,Z6908,Z2632,Z2632⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3663,(R (R Z7744 u52 52) u116 116),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4572,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z1961 37),Z6291,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 (R Z2880 u52 52) 56),Z7060,(R u56 (R Z2880 u52 52) 56),(R u56 (R Z2880 u52 52) 56)⟩⟩,⟨⟨(R u27 Z515 27),Z3868,Z7852,(R u27 Z515 27)⟩,⟨(R u91 Z1381 91),(R Z5066 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2188,Z6628,Z2188,Z2188⟩,⟨(R u57 Z3110 57),Z7207,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4204,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1525 u22 22),(R Z5366 u112 112),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2388,Z6774,Z2388,Z2388⟩,⟨Z3264,Z7352,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3477,(R Z7594 u85 85),(R u65 Z63 65)⟩,⟨Z927,Z4458,Z927,Z927⟩,⟨Z1786,Z6046,Z1786,Z1786⟩,⟨(R u37 Z2716 37),(R (R Z6955 u52 52) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z352,Z3721,Z7767,Z352⟩,⟨(R (R Z1198 u85 85) u88 88),Z4614,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z1999 101),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2938 121),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z579,(R Z4064 u22 22),Z579,Z579⟩,⟨(R u27 Z1398 27),(R Z5100 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2263 108),(R (R Z6693 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3172,(R (R Z7244 u52 52) u116 116),Z3172,Z3172⟩⟩,⟨⟨Z716,Z4248,Z716,Z716⟩,⟨Z1546,(R (R Z5447 u22 22) u112 112),Z1546,Z1546⟩,⟨Z2437,(R Z6815 u85 85),Z2437,Z2437⟩,⟨(R u56 Z3282 56),Z7375,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,(R (R (R Z7623 u52 52) u85 85) u116 116),(R u1 Z101 1)⟩,⟨(R u91 Z971 91),Z4492,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1825,(R (R Z6156 u52 52) u116 116),Z1825,Z1825⟩,⟨Z2797,Z7001,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z437 65),Z3775,(R (R Z7792 u52 52) u116 116),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4656 u112 112),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2106 121),(R (R Z6554 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),Z7139,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z607 108),Z4102,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1430 91),Z5159,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2291 37),Z6725,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3196,Z7270,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z755 80),Z4292,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1572 27),(R Z5601 u112 112),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),Z6851,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3322,(R Z7493 u85 85),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7540,(R u65 Z19 65)⟩,⟨(R u1 Z840 1),(R Z4358 u22 22),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u80 Z1648 80),Z5963,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2586,(R (R Z6880 u52 52) u116 116),Z2586,Z2586⟩⟩,⟨⟨(R u72 Z184 72),Z3632,Z7722,(R u72 Z184 72)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4546,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u101 Z1895 101),Z6237,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2856 u120 120),(R (R Z7032 u52 52) u116 116),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z491,Z3839,(R (R Z7833 u52 52) u116 116),Z491⟩,⟨Z1357,Z4728,Z1357,Z1357⟩,⟨(R u108 Z2155 108),(R (R Z6614 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7175 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z677,(R Z4164 u112 112),Z677,Z677⟩,⟨Z1501,(R Z5317 u22 22),Z1501,Z1501⟩,⟨(R Z2353 u38 38),Z6756,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3240,(R Z7322 u85 85),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z35,Z3439,(R (R Z7563 u52 52) u116 116),Z35⟩,⟨Z910,Z4426,Z910,Z910⟩,⟨Z1736,(R (R Z6013 u52 52) u116 116),Z1736,Z1736⟩,⟨(R Z2641 u116 116),(R (R Z6913 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u72 Z285 72),Z3689,Z7754,(R u72 Z285 72)⟩,⟨Z1148,Z4584,Z1148,Z1148⟩,⟨(R u37 Z1971 37),Z6370,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2918 57),Z7066,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z528 27),Z3876,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1385 91),Z5077,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2201 108),Z6665,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3132 121),Z7212,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z704,Z4214,Z704,Z704⟩,⟨Z1530,Z5380,Z1530,Z1530⟩,⟨Z2395,Z6778,Z2395,Z2395⟩,⟨(R u56 Z3269 56),Z7360,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,(R (R (R Z7601 u52 52) u85 85) u116 116),(R u65 Z67 65)⟩,⟨Z931,Z4466,Z931,Z931⟩,⟨Z1791,Z6066,Z1791,Z1791⟩,⟨(R u101 Z2729 101),(R Z6969 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3746,Z7773,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4626,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u56 Z2019 56),(R Z6445 u85 85),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2942 121),Z7118,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4074,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u27 Z1402 27),Z5117,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z6697 u52 52) u116 116),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨Z3179,(R (R Z7253 u52 52) u116 116),Z3179,Z3179⟩⟩,⟨⟨Z735,Z4259,Z735,Z735⟩,⟨Z1550,(R (R Z5457 u22 22) u112 112),Z1550,Z1550⟩,⟨(R (R Z2458 u16 16) u44 44),Z6833,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3294,Z7385,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R (R (R Z7629 u52 52) u85 85) u116 116),(R u65 Z117 65)⟩,⟨(R u91 Z980 91),Z4510,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1848,(R Z6182 u85 85),Z1848,Z1848⟩,⟨(R Z2804 u102 102),Z7006,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3784,Z7796,(R u65 Z450 65)⟩,⟨Z1328,(R Z4668 u112 112),Z1328,Z1328⟩,⟨Z2122,Z6564,Z2122,Z2122⟩,⟨(R u121 Z2975 121),Z7146,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,⟨Z1455,(R Z5175 u112 112),Z1455,Z1455⟩,⟨(R u101 Z2310 101),Z6731,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3200,Z7280,Z3200,Z3200⟩⟩,⟨⟨Z765,Z4308,Z765,Z765⟩,⟨(R u91 Z1586 91),(R Z5656 u112 112),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6855,Z2541,Z2541⟩,⟨Z3327,(R Z7498 u85 85),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,Z7544,(R u65 Z23 65)⟩,⟨(R u65 Z866 65),(R Z4368 u22 22),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5977 u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2590 u116 116),Z6884,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3639,(R (R Z7728 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1066 u22 22),Z4554,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u101 Z1899 101),Z6262,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 (R u24 Z2863 24) 56),Z7047,(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨Z499,Z3858,(R (R Z7839 u52 52) u116 116),Z499⟩,⟨(R u27 Z1365 27),Z4942,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2159 108),Z6618,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7182,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z681,Z4178,Z681,Z681⟩,⟨Z1507,Z5327,Z1507,Z1507⟩,⟨Z2374,Z6761,Z2374,Z2374⟩,⟨Z3247,(R (R (R Z7328 u52 52) u85 85) u116 116),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3446,(R Z7582 u85 85),(R u1 Z39 1)⟩,⟨Z916,Z4434,Z916,Z916⟩,⟨(R Z1759 u102 102),Z6019,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2646,Z6923,Z2646,Z2646⟩⟩,⟨⟨Z317,Z3696,(R (R Z7759 u52 52) u116 116),Z317⟩,⟨(R u24 Z1156 24),Z4592,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u101 Z1985 101),(R (R Z6387 u52 52) u116 116),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2926 57),Z7089,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z550 91),Z3882,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),(R Z5081 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2211,(R (R Z6675 u52 52) u116 116),Z2211,Z2211⟩,⟨(R u121 Z3142 121),(R Z7219 u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4226 u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1537,(R Z5401 u112 112),Z1537,Z1537⟩,⟨Z2406,Z6803,Z2406,Z2406⟩,⟨Z3274,(R (R Z7366 u52 52) u116 116),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3519,(R Z7607 u85 85),(R u65 Z71 65)⟩,⟨Z935,Z4474,Z935,Z935⟩,⟨Z1812,(R (R Z6085 u52 52) u116 116),Z1812,Z1812⟩,⟨(R u101 Z2740 101),(R (R Z6988 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3756,(R (R Z7783 u52 52) u116 116),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1254,Z4638,Z1254,Z1254⟩,⟨(R (R (R Z2058 u102 102) u112 112) u120 120),(R (R Z6517 u52 52) u116 116),(R (R (R Z2058 u102 102) u112 112) u120 120),(R (R (R Z2058 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z2947 57),Z7127,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4084,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1422 91),Z5127,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z6714,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3184,Z7257,Z3184,Z3184⟩⟩,⟨⟨Z744,Z4270,Z744,Z744⟩,⟨(R u27 Z1554 27),(R Z5473 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),Z6840,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3312 u120 120),Z7389,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7691,(R u65 Z127 65)⟩,⟨Z992,Z4518,Z992,Z992⟩,⟨Z1857,Z6202,Z1857,Z1857⟩,⟨(R u56 Z2811 56),Z7011,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z463,Z3792,Z7806,Z463⟩,⟨Z1332,Z4682,Z1332,Z1332⟩,⟨Z2135,Z6571,Z2135,Z2135⟩,⟨(R u121 Z2979 121),Z7150,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z642,(R Z4132 u22 22),Z642,Z642⟩,⟨Z1467,Z5190,Z1467,Z1467⟩,⟨(R u101 Z2317 101),Z6740,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3204,Z7286,Z3204,Z3204⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4318 u22 22),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u91 Z1596 91),Z5723,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2560,Z6860,Z2560,Z2560⟩,⟨Z3340,Z7523,Z3340,Z3340⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40162 ok40162)
