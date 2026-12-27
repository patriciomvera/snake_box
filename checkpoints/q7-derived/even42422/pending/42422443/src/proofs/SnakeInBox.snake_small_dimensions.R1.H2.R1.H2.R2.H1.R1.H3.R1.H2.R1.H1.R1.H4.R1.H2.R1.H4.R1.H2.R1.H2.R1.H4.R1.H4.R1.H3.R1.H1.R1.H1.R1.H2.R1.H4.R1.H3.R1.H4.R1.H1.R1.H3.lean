import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s20447 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144039662764933220) (lf 57349) (lf 57349)) (node (lf 62126769446957) (lf 13154803780) (lf 62126769446957) (lf 62126769446957)) (node (lf 68725718556701) (lf 130850474541148) (lf 68725718556701) (lf 68725718556701)) (lf 3490077)) (node (node (lf 17985536004) (lf 109963645616186) (lf 17985536004) (lf 17985536004)) (node (lf 12953526453) (lf 103363220307976) (lf 12953526453) (lf 12953526453)) (lf 13429788193594314407980) (lf 3506547)) (node (node (lf 10404369013426501156891) (lf 8855301941074556616748) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 792714904452071444) (lf 4228341791) (lf 4228341791)) (lf 132507124990128) (lf 774704902311346204)) (node (node (lf 15503581351) (lf 98415418146824) (lf 15503581351) (lf 15503581351)) (node (lf 1925259) (lf 11811930160) (lf 1925259) (lf 1925259)) (lf 70926889361469) (lf 1116999922052169780))) (node (node (node (lf 1138823) (lf 1144052856904466556) (lf 1138823) (lf 1138823)) (node (lf 1080969475564880044) (lf 2023518) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15906676963) (lf 3424567)) (node (node (lf 82814444134824463330082835) (lf 138551887888456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1126004373065261234) (lf 9127854088) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 9298240007368016167116) (lf 13087522846)) (node (node (lf 6241624093) (lf 8855337980866691924032) (lf 6241624093) (lf 6241624093)) (node (lf 11806492703664705601592) (lf 9933160468) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 2056371) (lf 954870333990141982)) (node (node (lf 3959808045) (lf 78071500005390) (lf 3959808045) (lf 3959808045)) (node (lf 184725470322760) (lf 12617236540) (lf 184725470322760) (lf 184725470322760)) (lf 140204511772862) (lf 1035933476740448320))) (node (node (node (lf 4630683653) (lf 131951999451166) (lf 4630683653) (lf 4630683653)) (node (lf 12685090997) (lf 130849870561360) (lf 12685090997) (lf 12685090997)) (lf 8121098343) (lf 3162443)) (node (node (lf 7822230218758660702340) (lf 8412471988117571960860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738221912093) (lf 666610816350584846) (lf 35738221912093) (lf 35738221912093)) (lf 132507192058031) (lf 13423370312)) (node (node (lf 87421577519247) (lf 9298239987019668127816) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940559313576148996) (lf 846761398515499034) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980549861) (lf 1080971124227833896)) (node (node (lf 7315365933) (lf 1071938083161489428) (lf 7315365933) (lf 7315365933)) (node (lf 1098995421161226388) (lf 1071964470836330564) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3252619) (lf 1080973871060746312))) (node (node (node (lf 9740205143286557491204) (lf 126455380754476) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1466535) (lf 7231790284410349322248) (lf 1466535) (lf 1466535)) (lf 13282196226605658701896) (lf 3195229)) (node (node (lf 1261038683667202056) (lf 8486529186987256873000) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 139101174472885) (lf 9530507278) (lf 139101174472885) (lf 139101174472885)) (lf 70926084202577) (lf 878287699444989976)) (node (node (lf 15369412777) (lf 135801497608240) (lf 15369412777) (lf 15369412777)) (node (lf 876611) (lf 1071941381092147226) (lf 876611) (lf 876611)) (lf 136905708437688) (lf 954858787842981934)) (node (node (lf 131403519221903) (lf 1112496871911751728) (lf 131403519221903) (lf 131403519221903)) (node (lf 1646745) (lf 1048668) (lf 1646745) (lf 1646745)) (lf 3162383) (lf 1117009268907638868)))) (node (node (node (node (lf 155655) (lf 1135033563021803622) (lf 155655) (lf 155655)) (node (lf 11216124835161333661736) (lf 107764152778820) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 12839492372788973043740) (lf 3195179)) (node (node (lf 1216014782356905990) (lf 136351925076026) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 16711688377) (lf 107761266884616) (lf 16711688377) (lf 16711688377)) (lf 139104127639781) (lf 3187075)) (node (node (lf 8043492070650799079562) (lf 9150620983040286703660) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575599) (lf 846758099980615700) (lf 12953575599) (lf 12953575599)) (lf 958515) (lf 900805696709787676)) (node (node (lf 2751782921) (lf 135798813605896) (lf 2751782921) (lf 2751782921)) (node (lf 6376005711) (lf 96763197915184) (lf 6376005711) (lf 6376005711)) (lf 139105067180221) (lf 878307492936286266))) (node (node (node (lf 1204363) (lf 138548666662936) (lf 1204363) (lf 1204363)) (node (lf 434227) (lf 15972884590) (lf 434227) (lf 434227)) (lf 1099008066820260036) (lf 3277117)) (node (node (lf 10403111059) (lf 131956697071716) (lf 10403111059) (lf 10403111059)) (node (lf 35738222026805) (lf 1071931485487497224) (lf 35738222026805) (lf 35738222026805)) (lf 9298226494919463764140) (lf 11543273516)) (node (node (lf 103914386186389) (lf 9372026958916594040896) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559225) (lf 1071938082557263892) (lf 12953559225) (lf 12953559225)) (lf 2007157) (lf 1116999920575774750)) (node (node (lf 1342130966965370924) (lf 693635709898276884) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14295916691) (lf 1062952873400959036) (lf 14295916691) (lf 14295916691)) (lf 70927023841345) (lf 1116998270033264704))) (node (node (node (lf 1220741) (lf 105564391079976) (lf 1220741) (lf 1220741)) (node (lf 16443220149) (lf 130853897093212) (lf 16443220149) (lf 16443220149)) (lf 8121016361) (lf 3293515)) (node (node (lf 2080579607) (lf 9150611967044938924060) (lf 2080579607) (lf 2080579607)) (node (lf 68723570810925) (lf 96766553096206) (lf 68723570810925) (lf 68723570810925)) (lf 9372026984762366017742) (lf 15301959780)) (node (node (lf 1581215) (lf 9372026971011221946454) (lf 1581215) (lf 1581215)) (node (lf 8412670170696942895236) (lf 882790195668746266) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443547829) (lf 1144006673658003496)) (node (node (lf 15906349229) (lf 846775146571595802) (lf 15906349229) (lf 15906349229)) (node (lf 1761493) (lf 1062957271447486532) (lf 1761493) (lf 1761493)) (lf 3547567) (lf 1135017066589290568))) (node (node (node (lf 92919001325703) (lf 139649520484396) (lf 92919001325703) (lf 92919001325703)) (node (lf 1368215) (lf 666607517949919240) (lf 1368215) (lf 1368215)) (lf 893035) (lf 3514795)) (node (node (lf 12416393365) (lf 9150620980841263448104) (lf 12416393365) (lf 12416393365)) (node (lf 103915996946589) (lf 78073916276750) (lf 103915996946589) (lf 103915996946589)) (lf 7584194641) (lf 878307490654584856)) (node (node (lf 1026915284316078212) (lf 135805658841139) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1679555) (lf 84670986027034) (lf 1679555) (lf 1679555)) (lf 16980599019) (lf 1116999921649516590)) (node (node (lf 1071961176731410598) (lf 98418102501424) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1794139) (lf 130857722298476) (lf 1794139) (lf 1794139)) (lf 3326223) (lf 1026938375871692886)))) (node (node (node (node (lf 548883) (lf 1135039055815114819) (lf 548883) (lf 548883)) (node (lf 132504104607919) (lf 655411) (lf 132504104607919) (lf 132504104607919)) (lf 15504023779) (lf 3178801)) (node (node (lf 113811198697607) (lf 131954281152576) (lf 113811198697607) (lf 113811198697607)) (node (lf 9150449853405299277976) (lf 8707745983091911983112) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132507057823917) (lf 3539325)) (node (node (lf 1286173) (lf 9297996781644673400884) (lf 1286173) (lf 1286173)) (node (lf 12819325087) (lf 882786897133862932) (lf 12819325087) (lf 12819325087)) (lf 2056437) (lf 1026927927893983260)) (node (node (lf 11879653543) (lf 806229005224329230) (lf 11879653543) (lf 11879653543)) (node (lf 6375989263) (lf 1062946276331192368) (lf 6375989263) (lf 6375989263)) (lf 139105000128700) (lf 1116994971498381370))) (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (node (lf 1482931) (lf 12013240400) (lf 1482931) (lf 1482931)) (lf 1108016365720846502) (lf 3440961)) (node (node (lf 29139004497941) (lf 136355548954736) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 1071931485487595528) (lf 33539064504349) (lf 33539064504349)) (lf 69826438291503) (lf 12080734260)) (node (node (lf 34636696870927) (lf 8486529204579442917448) (lf 34636696870927) (lf 34636696870927)) (node (lf 565315) (lf 1071938082557378580) (lf 565315) (lf 565315)) (lf 8389566565) (lf 878307491728326696)) (node (node (lf 4094042157) (lf 882803943187972116) (lf 4094042157) (lf 4094042157)) (node (lf 51132995510293) (lf 13154091076) (lf 51132995510293) (lf 51132995510293)) (lf 70926889590897) (lf 1144019867797536832))) (node (node (node (lf 1006706695) (lf 136350717116456) (lf 1006706695) (lf 1006706695)) (node (lf 417815) (lf 130850474614894) (lf 417815) (lf 417815)) (lf 7584129065) (lf 3244369)) (node (node (lf 10671546515) (lf 7084333443002902364200) (lf 10671546515) (lf 10671546515)) (node (lf 95509714816837451367415836) (lf 8707745986390446866446) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 9372026984762097385646) (lf 16107266160)) (node (node (lf 105563720745112) (lf 9150666050922397696102) (lf 105563720745112) (lf 105563720745112)) (node (lf 44535120437257) (lf 10335420442) (lf 44535120437257) (lf 44535120437257)) (lf 974951) (lf 1035935128222482476)) (node (node (lf 3288719375) (lf 84667764465690) (lf 3288719375) (lf 3288719375)) (node (lf 1761433) (lf 753744) (lf 1761433) (lf 1761433)) (lf 3227913) (lf 963886877818667092))) (node (node (node (lf 900803497552822404) (lf 102266661453876) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362543157) (lf 693629114774667272) (lf 4362543157) (lf 4362543157)) (lf 15906726115) (lf 3195245)) (node (node (lf 12416393353) (lf 7379508371979579588652) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808194401697964) (lf 7231817312605183361044) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 62129722499121) (lf 1026927927625547800)) (node (node (lf 1368103) (lf 693629112828510216) (lf 1368103) (lf 1368103)) (node (lf 1695939) (lf 107763951239216) (lf 1695939) (lf 1695939)) (lf 17114816731) (lf 900827139937992756)) (node (node (lf 1450033) (lf 12616958003) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 129749620588624) (lf 6376087579) (lf 6376087579)) (lf 3408153) (lf 1035953267949748324)))) (node (node (node (node (lf 1138821) (lf 1135043458626453624) (lf 1138821) (lf 1138821)) (node (lf 132504104607913) (lf 1466460) (lf 132504104607913) (lf 132504104607913)) (lf 6778806341) (lf 3375413)) (node (node (lf 927837190347636870) (lf 125357748158536) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 94905178124558541550665754) (lf 9127559176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 139104127590605) (lf 13087473688)) (node (node (lf 6241361947) (lf 9298023806540972556346) (lf 6241361947) (lf 6241361947)) (node (lf 17114325151) (lf 9932865556) (lf 17114325151) (lf 17114325151)) (lf 2056439) (lf 878300893987373086)) (node (node (lf 11879653513) (lf 9529876494) (lf 11879653513) (lf 11879653513)) (node (lf 1513271052884099144) (lf 8707746011679214305340) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2089087) (lf 954868683447631936))) (node (node (node (lf 73733) (lf 138548935098396) (lf 73733) (lf 73733)) (node (lf 1482805) (lf 16576659536) (lf 1482805) (lf 1482805)) (lf 7584145509) (lf 3195205)) (node (node (lf 83418980840616371454885892) (lf 139654620758136) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570860061) (lf 1071931486695702536) (lf 68723570860061) (lf 68723570860061)) (lf 110621361578709332299202606) (lf 12886040640)) (node (node (lf 10671579279) (lf 9371972920119112007752) (lf 10671579279) (lf 10671579279)) (node (lf 1613893) (lf 792718202181648410) (lf 1613893) (lf 1613893)) (lf 16980582645) (lf 1026927928699289640)) (node (node (lf 7315365933) (lf 135799618797588) (lf 7315365933) (lf 7315365933)) (node (lf 16443416773) (lf 13154385988) (lf 16443416773) (lf 16443416773)) (lf 14167680482238421467248) (lf 963880280748900424))) (node (node (node (lf 10134610055) (lf 98967589650476) (lf 10134610055) (lf 10134610055)) (node (lf 1515687) (lf 639585920051429384) (lf 1515687) (lf 1515687)) (lf 8121098313) (lf 3391829)) (node (node (lf 1261021641035644936) (lf 8412616109902717845544) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 139100906021037) (lf 9530212366) (lf 139100906021037) (lf 139100906021037)) (lf 62129856946257) (lf 16912572540)) (node (node (lf 12148088995) (lf 9372081028500401651824) (lf 12148088995) (lf 12148088995)) (node (lf 13490487432) (lf 130852219371546) (lf 13490487432) (lf 13490487432)) (lf 2023655) (lf 1116999921515298860)) (node (node (lf 97318524477583) (lf 1071941381091909658) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711852233) (lf 1048656) (lf 16711852233) (lf 16711852233)) (lf 3244301) (lf 1035944475614822484))) (node (node (node (lf 900812294652502148) (lf 131953475846196) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 4362543129) (lf 7231916385199915925512) (lf 4362543129) (lf 4362543129)) (lf 59930565189677) (lf 3211631)) (node (node (lf 32437673631771) (lf 7379535393577343860780) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 8781343814799604269076) (lf 4362592315) (lf 4362592315)) (lf 70926083956785) (lf 1134990678310223896)) (node (node (lf 11745435815) (lf 9127223304) (lf 11745435815) (lf 11745435815)) (node (lf 1794243) (lf 8707746005082144538672) (lf 1794243) (lf 1794243)) (lf 2072701) (lf 1026927929504596020)) (node (node (lf 62125695688745) (lf 103366106251324) (lf 62125695688745) (lf 62125695688745)) (node (lf 16846119067) (lf 130849266450512) (lf 16846119067) (lf 16846119067)) (lf 3162395) (lf 1117018061242564708))))) (node (node (node (node (node (lf 155653) (lf 1080990367493259366) (lf 155653) (lf 155653)) (node (lf 62126769446953) (lf 16577495108) (lf 62126769446953) (lf 62126769446953)) (node (lf 1567320846287716436) (lf 130850474541150) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3408159)) (node (node (lf 17985536028) (lf 125356808634426) (lf 17985536028) (lf 17985536028)) (node (lf 12416622761) (lf 846751502910849032) (lf 12416622761) (lf 12416622761)) (lf 13429788191944845590572) (lf 3539315)) (node (node (lf 10404369013426366930962) (lf 9298023798844391161900) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228243487) (lf 792714904586289172) (lf 4228243487) (lf 4228243487)) (lf 132507124990128) (lf 878296495806578716)) (node (node (lf 15503515783) (lf 74772965122056) (lf 15503515783) (lf 15503515783)) (node (lf 8634058124478226382986) (lf 129754184122416) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 68726792364093) (lf 1135014320561684532))) (node (node (node (lf 1204359) (lf 92369177608216) (lf 1204359) (lf 1204359)) (node (lf 1080969475564880040) (lf 15839158380) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15369789637) (lf 3359035)) (node (node (lf 10134659219) (lf 139651399532616) (lf 10134659219) (lf 10134659219)) (node (lf 1126003273486450842) (lf 74772965359624) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 9298240007368016167084) (lf 11275427880)) (node (node (lf 10478164998020038606868) (lf 8855464081656258527296) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575613) (lf 81370035126292) (lf 12953575613) (lf 12953575613)) (lf 1859795) (lf 1026927928028200990)) (node (node (lf 7181033517) (lf 98415820898318) (lf 7181033517) (lf 7181033517)) (node (lf 5839167571) (lf 129754989428796) (lf 5839167571) (lf 5839167571)) (lf 140204243271870) (lf 1035935129564659776))) (node (node (node (lf 10000343173) (lf 94569274638376) (lf 10000343173) (lf 10000343173)) (node (lf 103916265447573) (lf 135805658841168) (lf 103916265447573) (lf 103916265447573)) (lf 7584145481) (lf 3195211)) (node (node (lf 7822230220957683957892) (lf 8855193845887406506012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723839311917) (lf 666610818766503950) (lf 68723839311917) (lf 68723839311917)) (lf 140203907735759) (lf 14228217940)) (node (node (lf 105014032031887) (lf 9372026963314640552008) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953940565910645915652) (lf 8707709964190497603610) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16980549845) (lf 1116999921246863400)) (node (node (lf 12685025453) (lf 81372450807828) (lf 12685025453) (lf 12685025453)) (node (lf 12618104422856248672278) (lf 107760730112068) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3318163) (lf 1080973874818842696))) (node (node (node (lf 9740205152082650513412) (lf 131952938975276) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564839) (lf 81372987424776) (lf 1564839) (lf 1564839)) (lf 13282196226605658472488) (lf 3277149)) (node (node (lf 10268893321) (lf 8855464068462118993960) (lf 10268893321) (lf 10268893321)) (node (lf 106115557073053) (lf 78073916162062) (lf 106115557073053) (lf 106115557073053)) (lf 70926084202545) (lf 774702703288090648)) (node (node (lf 15369314437) (lf 135802302988339) (lf 15369314437) (lf 15369314437)) (node (lf 876635) (lf 84670985928730) (lf 876635) (lf 876635)) (lf 8523849851) (lf 1026927929101942830)) (node (node (lf 131403384938639) (lf 12013928496) (lf 131403384938639) (lf 131403384938639)) (node (lf 2039961) (lf 15838576734) (lf 2039961) (lf 2039961)) (lf 3211535) (lf 1135023667417153620)))) (node (node (node (node (lf 286727) (lf 1144040762276560998) (lf 286727) (lf 286727)) (node (lf 97318524526761) (lf 1062957276212330564) (lf 97318524526761) (lf 97318524526761)) (lf 1567320846287667228) (lf 3244331)) (node (node (lf 1216014783430647814) (lf 138550948364346) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 12416524441) (lf 882780299124572168) (lf 12416524441) (lf 12416524441)) (lf 139104127639725) (lf 3219847)) (node (node (lf 8043618172539944263818) (lf 9298239971626505338924) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575583) (lf 107762072190996) (lf 12953575583) (lf 12953575583)) (lf 1007667) (lf 900827138327379996)) (node (node (lf 3288670217) (lf 666610813599121422) (lf 3288670217) (lf 3288670217)) (node (lf 7449747535) (lf 96763332132912) (lf 7449747535) (lf 7449747535)) (lf 139104664527037) (lf 954865384912748602))) (node (node (node (lf 1335435) (lf 92369446043676) (lf 1335435) (lf 1335435)) (node (lf 483379) (lf 16577839214) (lf 483379) (lf 483379)) (lf 1892455) (lf 3309885)) (node (node (lf 14161207443) (lf 136354743648356) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026797) (lf 74775381278728) (lf 35738222026797) (lf 35738222026797)) (lf 9298240007367613317292) (lf 13087637548)) (node (node (lf 12684861589) (lf 9298276011418640646208) (lf 12684861589) (lf 12684861589)) (node (lf 12953559217) (lf 81372451045396) (lf 12953559217) (lf 12953559217)) (lf 8389599349) (lf 1144001176099864606)) (node (node (lf 1342130966965354530) (lf 792714901700608020) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14698602707) (lf 1071960072789917756) (lf 14698602707) (lf 14698602707)) (lf 70927023808625) (lf 1116999922857476160))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (node (lf 9002857885867424759956) (lf 130849870561372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6912811049) (lf 3342667)) (node (node (lf 5838675991) (lf 9150666010240467468316) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810909) (lf 792711605111881742) (lf 68723570810909) (lf 68723570810909)) (lf 9372026984762366017710) (lf 15302418532)) (node (node (lf 1286297) (lf 8855473108646722584676) (lf 1286297) (lf 1286297)) (node (lf 8412670172895966150788) (lf 8707745992987516633114) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443416757) (lf 1144021519011135528)) (node (node (lf 129754989985965) (lf 882803943590625306) (lf 129754989985965) (lf 129754989985965)) (node (lf 14430150857) (lf 1071964470836445252) (lf 14430150857) (lf 14430150857)) (lf 3383707) (lf 1135017070347386952))) (node (node (node (lf 110512261111943) (lf 98967723868206) (lf 110512261111943) (lf 110512261111943)) (node (lf 2023591) (lf 8781316786604770230280) (lf 2023591) (lf 2023591)) (lf 8255299691) (lf 3539301)) (node (node (lf 1253525) (lf 9150666016837537234984) (lf 1253525) (lf 1253525)) (node (lf 139100905971869) (lf 1071934785230585870) (lf 139100905971869) (lf 139100905971869)) (lf 7584194609) (lf 900827138058944536)) (node (node (lf 1026919682362589316) (lf 806222407751811080) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1794253) (lf 1071941381092261914) (lf 1794253) (lf 1794253)) (lf 16980599003) (lf 1135014320159031342)) (node (node (lf 1071953480082833550) (lf 135801497845808) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6376104027) (lf 15838740588) (lf 6376104027) (lf 6376104027)) (lf 3358995) (lf 1080981571400237142)))) (node (node (node (node (lf 548899) (lf 1135039060579942512) (lf 548899) (lf 548899)) (node (lf 106114751766697) (lf 1466448) (lf 106114751766697) (lf 106114751766697)) (lf 15504007331) (lf 3211569)) (node (node (lf 113811198828687) (lf 136352327729216) (lf 113811198828687) (lf 113811198828687)) (node (lf 1531963) (lf 8781532959386884407304) (lf 1531963) (lf 1531963)) (lf 139104396091597) (lf 3383707)) (node (node (lf 1946378261) (lf 9298023803242437673012) (lf 1946378261) (lf 1946378261)) (node (lf 17114325179) (lf 8707745989688981749780) (lf 17114325179) (lf 17114325179)) (lf 2007267) (lf 1116978478823964700)) (node (node (lf 11342766217) (lf 792711603165724686) (lf 11342766217) (lf 11342766217)) (node (lf 7449731087) (lf 1071953475720151088) (lf 7449731087) (lf 7449731087)) (lf 139105000063164) (lf 1116999922454822970))) (node (node (node (lf 1597603) (lf 126454307012636) (lf 1597603) (lf 1597603)) (node (lf 1532083) (lf 16576643152) (lf 1532083) (lf 1532083)) (lf 135255434215590) (lf 3522881)) (node (node (lf 46731190542357) (lf 138554572243056) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860085) (lf 74775381377032) (lf 68723570860085) (lf 68723570860085)) (lf 110621361578709332567834702) (lf 13087703092)) (node (node (lf 52228882915343) (lf 8855464086054305038408) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 1071938083765469204) (lf 1614019) (lf 1614019)) (lf 8389566549) (lf 900827139132686376)) (node (node (lf 401453) (lf 9932529684) (lf 401453) (lf 401453)) (node (lf 12544308438262509879316) (lf 13154107460) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 70926889590849) (lf 1144021520621748288))) (node (node (node (lf 9597689991) (lf 138549740404776) (lf 9597689991) (lf 9597689991)) (node (lf 93696104730989123072213014) (lf 5460875831733246869512) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 8121000009) (lf 3260753)) (node (node (lf 10671546503) (lf 7379508369780556333096) (lf 10671546503) (lf 10671546503)) (node (lf 106115557187765) (lf 8781532962685419290638) (lf 106115557187765) (lf 106115557187765)) (lf 9372022478413690945710) (lf 16107724912)) (node (node (lf 1335331) (lf 9372026979807314968678) (lf 1335331) (lf 1335331)) (node (lf 4899512329) (lf 10335518746) (lf 4899512329) (lf 4899512329)) (lf 974935) (lf 1080958477897957420)) (node (node (lf 7449485359) (lf 135800021450778) (lf 7449485359) (lf 7449485359)) (node (lf 1745097) (lf 770128) (lf 1745097) (lf 1745097)) (lf 3326217) (lf 963886881576763476))) (node (node (node (lf 900812293645844612) (lf 105565196386356) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3825639465) (lf 693629115579973640) (lf 3825639465) (lf 3825639465)) (lf 16846266603) (lf 3244397)) (node (node (lf 1253513) (lf 8855247897879028072492) (lf 1253513) (lf 1253513)) (node (lf 9298023808194401632412) (lf 84672327663636) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8657969233) (lf 1080971123154092056)) (node (node (lf 3154452519) (lf 846751500763291656) (lf 3154452519) (lf 3154452519)) (node (lf 1794255) (lf 882802289357127728) (lf 1794255) (lf 1794255)) (lf 17114816699) (lf 954870335466537012)) (node (node (lf 26941189365801) (lf 12617441340) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107586587) (lf 130849266434128) (lf 6107586587) (lf 6107586587)) (lf 3424537) (lf 1035953271707844708)))) (node (node (node (node (lf 1204357) (lf 1144050654123114616) (lf 1204357) (lf 1204357)) (node (lf 864788446912544936) (lf 2023516) (lf 864788446912544936) (lf 864788446912544936)) (lf 7315693637) (lf 3391797)) (node (node (lf 927837191354310794) (lf 126457259802696) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 105016045559963) (lf 9127575560) (lf 105016045559963) (lf 105016045559963)) (lf 139104127590573) (lf 10470121500)) (node (node (lf 51131384569883) (lf 8486403096093294919738) (lf 51131384569883) (lf 51131384569883)) (node (lf 1581121) (lf 9932881940) (lf 1581121) (lf 1581121)) (lf 2023651) (lf 878307491057238046)) (node (node (lf 12416524425) (lf 12013649934) (lf 12416524425) (lf 12416524425)) (node (lf 184723389923400) (lf 8781532987974186729532) (lf 184723389923400) (lf 184723389923400)) (lf 70927023726687) (lf 954870336271843392))) (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (node (lf 11363716799950966136882) (lf 129754385449040) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 8121016421) (lf 3227973)) (node (node (lf 6641530511650192507012) (lf 139654889193596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738221977645) (lf 7231790287708884205582) (lf 35738221977645) (lf 35738221977645)) (lf 140203907735787) (lf 13087801408)) (node (node (lf 12819095707) (lf 8855473093253559795784) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 792718202986954778) (lf 55531042054213) (lf 55531042054213)) (lf 16712114405) (lf 1035920282600914984)) (node (node (lf 892973) (lf 81370034888724) (lf 892973) (lf 892973)) (node (lf 14295802005) (lf 107758314192964) (lf 14295802005) (lf 14295802005)) (lf 14167680482238421401664) (lf 963880284506996808))) (node (node (node (lf 11208351879) (lf 102266124582956) (lf 11208351879) (lf 11208351879)) (node (lf 1515671) (lf 5682263782215928414216) (lf 1515671) (lf 1515671)) (lf 8121098281) (lf 3490133)) (node (node (lf 1261038683667218452) (lf 8486403086197690269736) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139100906021021) (lf 9530228750) (lf 139100906021021) (lf 139100906021021)) (lf 8657969263) (lf 16913031292)) (node (node (lf 15369314467) (lf 9372081032898448162936) (lf 15369314467) (lf 15369314467)) (node (lf 745551) (lf 84668570009626) (lf 745551) (lf 745551)) (lf 2023639) (lf 1144021519279570988)) (node (node (lf 131403519221927) (lf 84670985691162) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295834777) (lf 770140) (lf 14295834777) (lf 14295834777)) (lf 3260685) (lf 1080980468130512980))) (node (node (node (lf 1171595) (lf 138550545711156) (lf 1171595) (lf 1171595)) (node (lf 8120705081) (lf 96766150443016) (lf 8120705081) (lf 8120705081)) (lf 68727060930605) (lf 3285391)) (node (node (lf 50031738724379) (lf 8855274919476792344620) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592303) (lf 693635715065659412) (lf 4362592303) (lf 4362592303)) (lf 132507192107185) (lf 1135014318682636312)) (node (node (lf 15503532199) (lf 12013600776) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 8781532981377116962864) (lf 1925315) (lf 1925315)) (lf 70926889607277) (lf 1035926879670681652)) (node (node (lf 62126769446959) (lf 1062952874139287612) (lf 62126769446959) (lf 62126769446959)) (node (lf 137453652033690) (lf 1071986461069115472) (lf 137453652033690) (lf 137453652033690)) (lf 3277083) (lf 1117018065000661092))))) (node (node (node (node (node (lf 286725) (lf 1117019160754192486) (lf 286725) (lf 286725)) (node (lf 11216124826914795126824) (lf 107764152664132) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1567303803656110108) (lf 3506473)) (node (node (lf 147337511141380) (lf 126456320278586) (lf 147337511141380) (lf 147337511141380)) (node (lf 16711622837) (lf 8707709954294892953608) (lf 16711622837) (lf 16711622837)) (lf 13429788193594314358828) (lf 3252619)) (node (node (lf 10404369013426501148690) (lf 9150485875051465343020) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8523341855) (lf 8781442893991406600212) (lf 8523341855) (lf 8523341855)) (lf 16175186096) (lf 878300893853155356)) (node (node (lf 8486285992611741450374) (lf 98415418245128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480325) (lf 130853695766576) (lf 15906480325) (lf 15906480325)) (lf 114852675792889672658419804) (lf 1144013270727770164))) (node (node (node (lf 1335431) (lf 105563317338136) (lf 1335431) (lf 1335431)) (node (lf 1080969475564863656) (lf 15972810803) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 16443613413) (lf 3440955)) (node (node (lf 10403094675) (lf 131955623329876) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998078618) (lf 74773099577352) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 8855504637150434525356) (lf 13087604776)) (node (node (lf 10537361557) (lf 9150666030031676768320) (lf 10537361557) (lf 10537361557)) (node (lf 12953575601) (lf 81370169344020) (lf 12953575601) (lf 12953575601)) (lf 1859763) (lf 1080971123556745246)) (node (node (lf 1342104577880981538) (lf 78071634223118) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5704933395) (lf 130854501072956) (lf 5704933395) (lf 5704933395)) (lf 70927023841401) (lf 1080969473014235200))) (node (node (node (lf 1122437) (lf 95668786282536) (lf 1122437) (lf 1122437)) (node (lf 12416622741) (lf 12013535312) (lf 12416622741) (lf 12416622741)) (lf 7584145449) (lf 3244363)) (node (node (lf 7822230220957885309060) (lf 9150341751067296202780) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 68723839311901) (lf 7231817309306648477710) (lf 68723839311901) (lf 68723839311901)) (lf 140203907735727) (lf 14228676692)) (node (node (lf 855771350710796430) (lf 9372026969911710318676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7822338331541218279556) (lf 8781496940485470027802) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16980549813) (lf 1134999474403246120)) (node (node (lf 15906250925) (lf 792718200235491354) (lf 15906250925) (lf 15906250925)) (node (lf 1540295949585891350) (lf 107758448508996) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3416479) (lf 1117002668079775816))) (node (node (node (lf 9740205152083657170950) (lf 136350985551916) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1564823) (lf 666607517010395144) (lf 1564823) (lf 1564823)) (lf 1925227) (lf 3342685)) (node (node (lf 1253527) (lf 9150611973642008690728) (lf 1253527) (lf 1253527)) (node (lf 139101174472877) (lf 1071934784022478862) (lf 139101174472877) (lf 139101174472877)) (lf 62129856716849) (lf 810731505138958360)) (node (node (lf 810742502202294404) (lf 2023475) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 1486246157188972610) (lf 84668704325658) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 8389615675) (lf 1080959577409585198)) (node (node (lf 131404458745999) (lf 16577331248) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711753881) (lf 15972810846) (lf 16711753881) (lf 16711753881)) (lf 3244303) (lf 1144030862913814612)))) (node (node (node (node (lf 548871) (lf 1117024662070427760) (lf 548871) (lf 548871)) (node (lf 106114751783081) (lf 1071964470836232243) (lf 106114751783081) (lf 106114751783081)) (lf 69825364418591) (lf 3309867)) (node (node (lf 1216014783430770703) (lf 139650460008506) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622825) (lf 882780299929878536) (lf 16711622825) (lf 16711622825)) (lf 139104396091621) (lf 3391869)) (node (node (lf 8043618171440365453450) (lf 7084387492795500675124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114341567) (lf 882786896194338836) (lf 17114341567) (lf 17114341567)) (lf 111830139851395718072385586) (lf 954870333855924252)) (node (node (lf 3825541129) (lf 806225706689396750) (lf 3825541129) (lf 3825541129)) (node (lf 5436465167) (lf 1071953475720052784) (lf 5436465167) (lf 5436465167)) (lf 139105000128748) (lf 1080966174479351866))) (node (node (node (lf 1597579) (lf 94568469331996) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 2023552) (lf 417827) (lf 417827)) (lf 7449927779) (lf 3350935)) (node (node (lf 14161240211) (lf 131956831289446) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 74773099675656) (lf 68723839311931) (lf 68723839311931)) (lf 1957999) (lf 11678081070)) (node (node (lf 103364630364308) (lf 9372062987713613070400) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953526449) (lf 81370169442324) (lf 12953526449) (lf 12953526449)) (lf 8121131093) (lf 878296496611885096)) (node (node (lf 1342130966965370914) (lf 846758097833058324) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8043744303020015894674) (lf 1062952873400975420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70927023808577) (lf 1135012668542779456))) (node (node (node (lf 1613957) (lf 125355600674856) (lf 1613957) (lf 1613957)) (node (lf 466967) (lf 8590688307) (lf 466967) (lf 466967)) (lf 8121098341) (lf 3178833)) (node (node (lf 5838725143) (lf 6420241649148895789096) (lf 5838725143) (lf 5838725143)) (node (lf 68723570745373) (lf 103363622961166) (lf 68723570745373) (lf 68723570745373)) (lf 8855513644349823500462) (lf 15436177510)) (node (node (lf 1581213) (lf 9150621013826612281444) (lf 1581213) (lf 1581213)) (node (lf 1646665) (lf 8781532969282489057306) (lf 1646665) (lf 1646665)) (lf 991351) (lf 864785690951942188)) (node (node (lf 1433647) (lf 10335182874) (lf 1433647) (lf 1433647)) (node (lf 1761481) (lf 107760730226756) (lf 1761481) (lf 1761481)) (lf 3178761) (lf 1144024265844047944))) (node (node (node (lf 92919001325701) (lf 105564793733166) (lf 92919001325701) (lf 92919001325701)) (node (lf 9076653869361316282518) (lf 7231817306008113594376) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 909419) (lf 3309929)) (node (node (lf 101715094446217) (lf 6862999537914772619308) (lf 101715094446217) (lf 101715094446217)) (node (lf 139100905906333) (lf 6493947549655459119124) (lf 139100905906333) (lf 139100905906333)) (lf 70926084186193) (lf 954870333587488792)) (node (node (lf 1026919682631024772) (lf 666607515064238088) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1925325) (lf 1071941382300352538) (lf 1925325) (lf 1925325)) (lf 16980598971) (lf 878307492533633076)) (node (node (lf 1071961176731410574) (lf 96763197677616) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6241869851) (lf 15972958318) (lf 6241869851) (lf 6241869851)) (lf 3227925) (lf 1117010368419266646)))) (node (node (node (node (lf 9518817198302440767492) (lf 1144046259834699888) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 132503030833321) (lf 2023504) (lf 132503030833321) (lf 132503030833321)) (lf 8634112179769926238370) (lf 3244337)) (node (node (lf 783713206178758790) (lf 138551351017536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094124059) (lf 882780302345797640) (lf 4094124059) (lf 4094124059)) (lf 139104396091565) (lf 3309953)) (node (node (lf 51129237069845) (lf 8486403092794760036404) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 882786899415564308) (lf 12819226783) (lf 12819226783)) (lf 2007251) (lf 1144000076588236828)) (node (node (lf 97318121824393) (lf 846754799298174990) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040714383) (lf 1071953475720167472) (lf 16040714383) (lf 16040714383)) (lf 1139548161054703804) (lf 900825487919087680))) (node (node (node (lf 7158066364012550996100) (lf 131951865233436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 6308888627) (lf 1466531) (lf 1466531)) (lf 135255904018598) (lf 3547567)) (node (node (lf 46732801155093) (lf 139654083887216) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064438813) (lf 1071931485487611912) (lf 33539064438813) (lf 33539064438813)) (lf 110620845065368920025317422) (lf 12483387450)) (node (node (lf 10551960982613777367054) (lf 9150611991234194735176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1728707) (lf 6936768489915630878746) (lf 1728707) (lf 1728707)) (lf 8389566517) (lf 954870334661230632)) (node (node (lf 7315267629) (lf 16577101844) (lf 7315267629) (lf 7315267629)) (node (lf 14295916741) (lf 129755526299716) (lf 14295916741) (lf 14295916741)) (lf 70926889525313) (lf 954873081494143048))) (node (node (node (lf 10134560903) (lf 139649252048936) (lf 10134560903) (lf 10134560903)) (node (lf 1515699) (lf 7231763262812585050120) (lf 1515699) (lf 1515699)) (lf 8120999977) (lf 3293521)) (node (node (lf 7895918115861830975622) (lf 7379562412976084877352) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472891) (lf 882783600880680974) (lf 139101174472891) (lf 139101174472891)) (lf 1974385) (lf 16644137080)) (node (node (lf 1368227) (lf 9298276037806919712880) (lf 1368227) (lf 1368227)) (node (lf 5436416009) (lf 10335535130) (lf 5436416009) (lf 5436416009)) (lf 2040055) (lf 1080958476085649452)) (node (node (lf 61026184060943) (lf 84668569772058) (lf 61026184060943) (lf 61026184060943)) (node (lf 2040021) (lf 15838576720) (lf 2040021) (lf 2040021)) (lf 3178765) (lf 1026937276360065108))) (node (node (node (lf 7379454317793297612932) (lf 109963242962996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825639449) (lf 693629115714191368) (lf 3825639449) (lf 3825639449)) (lf 1941613) (lf 3309933)) (node (node (lf 1515673) (lf 9297969755648862617644) (lf 1515673) (lf 1515673)) (node (lf 9298010295745849426076) (lf 693635711844433940) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8657969201) (lf 1116976279800709144)) (node (node (lf 6912548903) (lf 882803942382665736) (lf 6912548903) (lf 6912548903)) (node (lf 1925327) (lf 882802290162434096) (lf 1925327) (lf 1925327)) (lf 16846250171) (lf 963869285632622644)) (node (node (lf 62125695688749) (lf 103359462211635) (lf 62125695688749) (lf 62125695688749)) (node (lf 8255135771) (lf 8590688336) (lf 8255135771) (lf 8255135771)) (lf 3490073) (lf 1080989264223535204)))) (node (node (node (node (lf 1335429) (lf 1144050657881211000) (lf 1335429) (lf 1335429)) (node (lf 8855301943827497320616) (lf 770099) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 7852564549) (lf 3522869)) (node (node (lf 7600842271574514024582) (lf 131954818023496) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 138001394393243) (lf 129751499767816) (lf 138001394393243) (lf 138001394393243)) (lf 130307497500845) (lf 13087506460)) (node (node (lf 4093878293) (lf 8855337977568157040698) (lf 4093878293) (lf 4093878293)) (node (lf 70922862567473) (lf 129752305074196) (lf 70922862567473) (lf 70922862567473)) (lf 2023635) (lf 900806796221415454)) (node (node (lf 101716705222793) (lf 78070694699022) (lf 101716705222793) (lf 101716705222793)) (node (lf 1513271052884099144) (lf 12617121852) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 140204511772910) (lf 1026926277485690944))) (node (node (node (lf 172037) (lf 92369580261406) (lf 172037) (lf 172037)) (node (lf 93091568025198314593337364) (lf 135805524607056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6913040457) (lf 3260741)) (node (node (lf 7822122132367603810436) (lf 9298239960631389061144) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738221977629) (lf 81373390077966) (lf 35738221977629) (lf 35738221977629)) (lf 140203907735783) (lf 13422911560)) (node (node (lf 10671546511) (lf 9150620998433449492552) (lf 10671546511) (lf 10671546511)) (node (lf 11953940565910847266882) (lf 792718203121172506) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 16712114389) (lf 1035935127954047016)) (node (node (lf 4094042157) (lf 1071938082557026324) (lf 4094042157) (lf 4094042157)) (node (lf 16443416725) (lf 107758448410692) (lf 16443416725) (lf 16443416725)) (lf 3162371) (lf 1026930679290298440))) (node (node (node (lf 1122313) (lf 105564659515436) (lf 1122313) (lf 1122313)) (node (lf 2023609) (lf 6493920521460625080328) (lf 2023609) (lf 2023609)) (lf 7583899689) (lf 3359063)) (node (node (lf 10330428896601853558792) (lf 8855337967672552390696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557138605) (lf 129751902421006) (lf 106115557138605) (lf 106115557138605)) (lf 7584211025) (lf 17046790270)) (node (node (lf 12148121769) (lf 135799215906830) (lf 12148121769) (lf 12148121769)) (node (lf 876623) (lf 84668704227354) (lf 876623) (lf 876623)) (lf 2039929) (lf 878307492130979886)) (node (node (lf 105015240155279) (lf 846773490995847216) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711852185) (lf 15838576732) (lf 16711852185) (lf 16711852185)) (lf 3293453) (lf 1080980471888609364))) (node (node (node (lf 1269899) (lf 139650057355316) (lf 1269899) (lf 1269899)) (node (lf 3825541145) (lf 792708307382304776) (lf 3825541145) (lf 3825541145)) (lf 68726792429613) (lf 3309935)) (node (node (lf 10404224882845128286226) (lf 9297996777246626889772) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362592287) (lf 96766955749396) (lf 4362592287) (lf 4362592287)) (lf 16175186156) (lf 1143997877564981272)) (node (node (lf 15503515811) (lf 16577003528) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 11811815472) (lf 1925339) (lf 1925339)) (lf 70926889492573) (lf 1080971125033140276)) (node (node (lf 35737416605737) (lf 1071960072789655603) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133398294557) (lf 130850474541136) (lf 51133398294557) (lf 51133398294557)) (lf 3293467) (lf 1135032463510175844))))) (node (node (node (node (node (lf 548869) (lf 1117019164512288870) (lf 548869) (lf 548869)) (node (lf 11216124835161333678124) (lf 135802840023108) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 1567320846287716380) (lf 3162411)) (node (node (lf 1171471) (lf 131953878499386) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 8781496930589865377800) (lf 12953526441) (lf 12953526441)) (lf 132507057873125) (lf 3449251)) (node (node (lf 6862900449933387776138) (lf 9371846803936382615596) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 103364025614356) (lf 12953575611) (lf 12953575611)) (lf 16175169712) (lf 878307490923020316)) (node (node (lf 1384489) (lf 74773099339784) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 11812208688) (lf 1695823) (lf 1695823)) (lf 114852675792889672658419772) (lf 1144021519816441908))) (node (node (node (lf 1597575) (lf 131951596797976) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 15973376110) (lf 1466419) (lf 1466419)) (lf 15906676933) (lf 3506491)) (node (node (lf 14161191059) (lf 131955757547606) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 1062924286098538504) (lf 1548349) (lf 1548349)) (lf 9298240007368015970476) (lf 11543863340)) (node (node (lf 12684861595) (lf 9298239982621621616704) (lf 12684861595) (lf 12684861595)) (node (lf 106115557171377) (lf 1062930883168305172) (lf 106115557171377) (lf 106115557171377)) (lf 9224480056518695862450) (lf 1116979578335592478)) (node (node (lf 1342130966160048162) (lf 98415821193230) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14698586323) (lf 12617515068) (lf 14698586323) (lf 14698586323)) (lf 70927023841393) (lf 1080971125838446656))) (node (node (node (lf 13221568645) (lf 102265856147496) (lf 13221568645) (lf 13221568645)) (node (lf 12685058197) (lf 130849266434099) (lf 12685058197) (lf 12685058197)) (lf 8121016393) (lf 3260747)) (node (node (lf 1677910035) (lf 8855464061865049227292) (lf 1677910035) (lf 1677910035)) (node (lf 33538661785629) (lf 7231916388498450808846) (lf 33538661785629) (lf 33538661785629)) (lf 140203773452463) (lf 14362894422)) (node (node (lf 1302685) (lf 9150621006130030886998) (lf 1302685) (lf 1302685)) (node (lf 8412634141899923931268) (lf 882790194729222170) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443547861) (lf 1135014319756378152)) (node (node (lf 130304812916909) (lf 846761396367941658) (lf 130304812916909) (lf 130304812916909)) (node (lf 135254360342678) (lf 107760730210372) (lf 135254360342678) (lf 135254360342678)) (lf 3514795) (lf 1117002671837872200))) (node (node (node (lf 9740205152083657170948) (lf 138550008840236) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 2023615) (lf 666607517815701512) (lf 2023615) (lf 2023615)) (lf 7449976939) (lf 3318163)) (node (node (lf 10268876937) (lf 8855473075661373751336) (lf 10268876937) (lf 10268876937)) (node (lf 139101174472861) (lf 78073916260366) (lf 139101174472861) (lf 139101174472861)) (lf 8657969261) (lf 878300893584719896)) (node (node (lf 1026919682631073954) (lf 16576544819) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1695949) (lf 1071941381092245530) (lf 1695949) (lf 1695949)) (lf 17114833147) (lf 1080971124630487086)) (node (node (lf 855780697969049742) (lf 96762392371248) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1117010369560772760) (lf 1048670) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3293455) (lf 1144030866671910996)))) (node (node (node (node (lf 286739) (lf 1135039056821846128) (lf 286739) (lf 286739)) (node (lf 132503030849705) (lf 1071964471440556100) (lf 132503030849705) (lf 132503030849705)) (lf 6913040483) (lf 3326251)) (node (node (lf 96217938911367) (lf 109964048269376) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622809) (lf 882780300064096264) (lf 16711622809) (lf 16711622809)) (lf 132507057823949) (lf 3416479)) (node (node (lf 8043618172539877081226) (lf 8855274923874838855732) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 882786896999645204) (lf 12819325103) (lf 12819325103)) (lf 2023669) (lf 963877533110681628)) (node (node (lf 10920724719606218145800) (lf 693632411363393550) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7449862223) (lf 96763332231216) (lf 7449862223) (lf 7449862223)) (lf 1139548161054703804) (lf 1080971125435793466))) (node (node (node (lf 1335443) (lf 105563585773596) (lf 1335443) (lf 1335443)) (node (lf 417811) (lf 6174670899) (lf 417811) (lf 417811)) (lf 135255904018658) (lf 3375425)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 1062924286098636808) (lf 33539064504365) (lf 33539064504365)) (lf 69826572574823) (lf 13087653934)) (node (node (lf 1302559) (lf 9372081002112122585152) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 81372451143700) (lf 869299194305118384) (lf 869299194305118384)) (lf 8121131061) (lf 864783496760524840)) (node (node (lf 1417261) (lf 846775146168942612) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 13153992772) (lf 1744981) (lf 1744981)) (lf 70927023743041) (lf 1135014321366990912))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (node (lf 516147) (lf 12013535324) (lf 516147) (lf 516147)) (lf 7584129097) (lf 3211601)) (node (node (lf 10268893331) (lf 7379472340983537303592) (lf 10268893331) (lf 10268893331)) (node (lf 95507501207548606221221916) (lf 107761669537806) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 9372026984762365821102) (lf 15436636262)) (node (node (lf 1581209) (lf 9150666049822886068324) (lf 1581209) (lf 1581209)) (node (lf 5436416069) (lf 882790197950447642) (lf 5436416069) (lf 5436416069)) (lf 1040503) (lf 1026927928967725100)) (node (node (lf 4228259887) (lf 12013748250) (lf 4228259887) (lf 4228259887)) (node (lf 2040023) (lf 1071964472044535876) (lf 2040023) (lf 2040023)) (lf 3211529) (lf 1144024269602144328))) (node (node (node (lf 756688309476966532) (lf 131953073193006) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515577) (lf 84671522357256) (lf 1515577) (lf 1515577)) (lf 16040960235) (lf 3178861)) (node (node (lf 10268876937) (lf 7084360466799689891884) (lf 10268876937) (lf 10268876937)) (node (lf 7084401006900703232156) (lf 6936669407425293664276) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 70926084186161) (lf 963853892469833752)) (node (node (lf 1026919682631073924) (lf 806225706286743560) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1679499) (lf 103365904662576) (lf 1679499) (lf 1679499)) (lf 17114816747) (lf 900818890849321012)) (node (node (lf 1071961176664227982) (lf 96763331895344) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8255168603) (lf 6308986960) (lf 8255168603) (lf 8255168603)) (lf 3375385) (lf 1135024766928781398)))) (node (node (node (node (lf 1106053) (lf 1135043454868357240) (lf 1106053) (lf 1106053)) (node (lf 132504104607917) (lf 753715) (lf 132504104607917) (lf 132504104607917)) (lf 1876069) (lf 3309873)) (node (node (lf 927828394254614662) (lf 139650862661696) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 67624193450011) (lf 9127460872) (lf 67624193450011) (lf 67624193450011)) (lf 132507057627309) (lf 10201686040)) (node (node (lf 4093878299) (lf 9298239976024551850036) (lf 4093878299) (lf 4093878299)) (node (lf 17114325167) (lf 9932767252) (lf 17114325167) (lf 17114325167)) (lf 2007219) (lf 774706001822973982)) (node (node (lf 12416589993) (lf 846775145766289422) (lf 12416589993) (lf 12416589993)) (node (lf 15973605518) (lf 107764756545596) (lf 15973605518) (lf 15973605518)) (lf 139104597409980) (lf 900827140743299136))) (node (node (node (lf 1089541) (lf 136349911810076) (lf 1089541) (lf 1089541)) (node (lf 1466515) (lf 12013256784) (lf 1466515) (lf 1466515)) (lf 1108016365720846502) (lf 3178821)) (node (node (lf 46732801187861) (lf 138555109113976) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860077) (lf 74775381393416) (lf 68723570860077) (lf 68723570860077)) (lf 110621361578709332567638062) (lf 13087752250)) (node (node (lf 10671579287) (lf 9298185943824139583560) (lf 10671579287) (lf 10671579287)) (node (lf 1859779) (lf 96767358402586) (lf 1859779) (lf 1859779)) (lf 7852433461) (lf 1026913083346157608)) (node (node (lf 499757) (lf 81369229582356) (lf 499757) (lf 499757)) (node (lf 117112149942421) (lf 130855037943876) (lf 117112149942421) (lf 117112149942421)) (lf 70926621089857) (lf 954873085252239432))) (node (node (node (lf 11208302727) (lf 95669054717996) (lf 11208302727) (lf 11208302727)) (node (lf 1564857) (lf 78074452492296) (lf 1564857) (lf 1564857)) (lf 6778593321) (lf 3342673)) (node (node (lf 1253401) (lf 8855301938875533361192) (lf 1253401) (lf 1253401)) (node (lf 139100906021045) (lf 9530114062) (lf 139100906021045) (lf 139100906021045)) (lf 7584211053) (lf 16644595832)) (node (node (lf 1859747) (lf 9372063014101892137072) (lf 1859747) (lf 1859747)) (node (lf 13490495625) (lf 129752707727386) (lf 13490495625) (lf 13490495625)) (lf 2089207) (lf 1080971124496269356)) (node (node (lf 7449468943) (lf 98416626204698) (lf 7449468943) (lf 7449468943)) (node (lf 1745049) (lf 15972810832) (lf 1745049) (lf 1745049)) (lf 3195149) (lf 1035944471856726100))) (node (node (node (lf 900812294652502150) (lf 126455917625396) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362543145) (lf 8707556831907562078216) (lf 4362543145) (lf 4362543145)) (lf 68727060930667) (lf 3342701)) (node (node (lf 12416393353) (lf 7084387488397454164012) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808193998979228) (lf 693635712649740308) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 7583965233) (lf 1116999920173121560)) (node (node (lf 6912598055) (lf 1112496869227397128) (lf 6912598055) (lf 6912598055)) (node (lf 1695883) (lf 882802290296651824) (lf 1695883) (lf 1695883)) (lf 9372081034554964132026) (lf 1026919680415924276)) (node (node (lf 35737416622121) (lf 103360267518003) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698569883) (lf 129749620605008) (lf 14698569883) (lf 14698569883)) (lf 3522841) (lf 1080989267981631588)))) (node (node (node (node (lf 1597573) (lf 1144052853146370172) (lf 1597573) (lf 1597573)) (node (lf 1080961229026328744) (lf 1466462) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 13134604257418382426180) (lf 3359031)) (node (node (lf 1812111379) (lf 136352864600136) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844221082) (lf 130851011411976) (lf 855787295844221082) (lf 855787295844221082)) (lf 139104127393965) (lf 10604339230)) (node (node (lf 6241361941) (lf 8412616123096857378880) (lf 6241361941) (lf 6241361941)) (node (lf 11806208975238779568176) (lf 130851816718356) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 2056419) (lf 900827138461597726)) (node (node (lf 828759099802173576) (lf 98415820800014) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 184725470322766) (lf 12617220156) (lf 184725470322766) (lf 184725470322766)) (lf 1148555360443678910) (lf 1026927930309902400))) (node (node (node (lf 565253) (lf 105563719991326) (lf 565253) (lf 565253)) (node (lf 11363716797751741530132) (lf 130853897093200) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 6913040425) (lf 3342661)) (node (node (lf 7822230220957885309074) (lf 9372026936926361485336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723839311925) (lf 666610815545278478) (lf 68723839311925) (lf 68723839311925)) (lf 132507192058063) (lf 13422362691)) (node (node (lf 12819095695) (lf 9150666034429723279432) (lf 12819095695) (lf 12819095695)) (node (lf 11953868501719538221060) (lf 103364428267546) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16712114357) (lf 1080956278874701864)) (node (node (lf 7315267629) (lf 1071955127537877012) (lf 7315267629) (lf 7315267629)) (node (lf 134704470204565) (lf 1062957271447371844) (lf 134704470204565) (lf 134704470204565)) (lf 3227907) (lf 1035937878545055816))) (node (node (node (lf 40134926082057) (lf 109962706092076) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564851) (lf 6936642379230459625480) (lf 1564851) (lf 1564851)) (lf 8120770601) (lf 3178845)) (node (node (lf 1261038683667218440) (lf 9150485872852442087464) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557138589) (lf 130851414065166) (lf 106115557138589) (lf 106115557138589)) (lf 7584210993) (lf 17047249022)) (node (node (lf 15369347241) (lf 98416223772692) (lf 15369347241) (lf 15369347241)) (node (lf 745539) (lf 1062934181703188506) (lf 745539) (lf 745539)) (lf 16712114361) (lf 900827139535339566)) (node (node (lf 131404458762415) (lf 882803945067020336) (lf 131404458762415) (lf 131404458762415)) (node (lf 2040009) (lf 15972810844) (lf 2040009) (lf 2040009)) (lf 3326221) (lf 1117009265149542484))) (node (node (node (lf 17985404932) (lf 105565599039546) (lf 17985404932) (lf 17985404932)) (node (lf 8120639513) (lf 7231970428395444469768) (lf 8120639513) (lf 8120639513)) (lf 13429734148749317144620) (lf 3359091)) (node (node (lf 10404368998033204142098) (lf 7379562415175108132908) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523358271) (lf 792714903646765076) (lf 8523358271) (lf 8523358271)) (lf 132507124990128) (lf 878288799225069596)) (node (node (lf 11745419399) (lf 74772159815688) (lf 11745419399) (lf 11745419399)) (node (lf 1794187) (lf 11811913776) (lf 1794187) (lf 1794187)) (lf 70926889492541) (lf 1116991672963498036)) (node (node (lf 62125695672361) (lf 1071960077420576828) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725718605853) (lf 130849266450524) (lf 68725718605853) (lf 68725718605853)) (lf 3326235) (lf 1144039659006836836))))))
set_option maxRecDepth 524288 in
private def p20447 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5ec3e285910b1a0f0c3edc1c909491f163e28541089e1fe23ebc7c5088620123b7c5670aae0e041bb876e8fa3155c2d08265078d1f3605887c998a206123e0c5af0b6e05143c2881a8f5b05e410681e68f4b03cc03847a18aaa31323ccc527091a10523c8c541091a16323c6c17903cd1e162aa8775851a31323b7c5a10cb21d4e18b84cc8e9313343a2c17b07851cfe1318257033d1cbe143830d04320cba37cc6f90a0d15862aa828d0ac11c262aa85608dfb03ac05d46f9891a12540b6467f89f61632317c785016e1f9211ec229054e08f405b86c28c3b0c4c3eb45c98b9218720c2c229047905160c283e10c5e051232cc5570ace1672317c6a308be1af2182c68f0cb106160a28185060a19fc31785a50db118be3178749103e16cc3d8872f0fca1be4059814d0e291be60a687e5103e01f403d871508022bdc5608149165a04cc395467f828a06141828029003219fc3a4881f0b661ec439786f88cff051418285ad0b4a1eb401480190cfe1be60a680bc8cff1d141e9845f0f9118be37c85a50df90c1634b873f029a06140a2854d0c5e19fc38e81490d6214bc351869b0dba1a7c05883050ee919fe39f814d0052006405d862f0e7e06140a280290032053405e83d30cfe1d4c02f86a28c5f1cfc01080190e120ebc0a6806f0c5d1c7611882e10502151412547098d461cfc0c281450e121c743f285ab0fb51c761e9871c8ecb16ac36e47538f9a16ac3e0471d88b62bba384c021003201bc0a4814d0052117c36183d30cfe1dbc38e8709017602c440b473f830a051435c873b8b5a1b7239bc55907851cbe1e9845f0f9906160a281850e6e159c2ab866d0b420c4c18b873b0e5e16dc39f473b8e7615042c6849b0f2216dc3c687530ec91e4622d87a48e77116c22a87f48e6f159c2ab85a10b3a097c25e87910a821e6439d843b0e6d1e662a087988f231e441c0837f005a00ac014858d091a105429383ad079a1af435184570d911e461e986bd0d46112c3664185830a1e423a9c1a10ea51e460a287910f4216cc2d887a48f43203c2db87ac8f231b640a285b30e5e155c3e884490a3e1e8425e843104c6168a0c2c1850d4e05145298a5b0f221ab2577c45f0f81296e18687d703421ad23ebc07d05bb08cc2b982a4830b1a5c3eb8145030a1b4422d86a2830b0b7417186a3003200a405d830d0aae008419481490b42168c0378521030a09b434d86b10d3e03540588817079a31223ebc145061a1f5c140832f042e294a3ebca53042e1f5c0e54a538db216c436847d7805600643c547d18aae112422a87a10f3a12f4208843104c6167a3c8c07b04221e420c2c02b004212f426281848f6b1ed42c947b98a8216423bac0c90ee91ed624681688f3311543644791898a07aa14fc07d04660a7a3c5c49102d51dfe2a0848d0852147c2c646f58e261dfc03e86f505960ac43c846f58e261dfc03e802900321bd405d80b10ef72bbc08c8b088eef15142c8476181d602f2377c0f300dd17ce2f980de853f0c1c14f467f8056006433f4145828a1b5233fc2e10b26123424a8168828b0514351823907be1dbc225877b0c3e115c3bb461f8aaa14ec1e182590ac108e62aa853f050a15820a2c5550056006411c814518a615822e5c0b501b505161ef81448b2f172c33f850c898f165c2f7427384e617c20a2c3d502890f0e2088432828b1bbc0108019051e01d414486a30472155401480c1028a1a5a139c68f0c35051612c825704e608a42a980cb028a1ed43cc805f0786037c2f785cb0c3e094c17f82f90fca1e2c21ac5730b410f0e0ba81730fae1d8421a8631098e1f6c2d787e4828b032c12d825704e6154c03e807b0a6e02d462787950786051438e82fd0eeb09cc1148189184608fa32ec5cb0c3e094a1e1c0cb04b6095c2a9807d00f603745298a5b0bde172c32e83c30266051438e46ef8aaa1a8c0148021003231542b0828f050a0f541e783df01821f443ba86ef0f7201d405a8c4e98ab00ac29f801918a714ec0b54c518c3617142f880da989f017c5314c2181b6094c61085ee8c63060426084348be717cc3438630989b14e42b0462f8d861a5c01480190d3602f40598149102e1a7a18fc62f063d205e03e807b14a629a40998a5a8beb155c18b85a10b4614840ed826c8b8f171c2fa4791902e0a8c3c84c4b8466155c2b985269893017c35e4c47837611a424045978d2619720f6c5670b3d07ae0f5826303d9164e2cb85110b250a8e119856d05453116119829e988715640be84130861255649289550b52255a2a3c547085119b618685a08b87170c33646738ce618ee342863a98830a1c0cf8c3f84c60cba61ec17b086930ee03d8098987306042088430986f02041028c358bae1a2c3094c3389d630b2618c6890c0d30be198841b00760d022e0c0810bb2170431d8340985b106c23f4c2b8bb630a633d86628c1b170c3064c2788de0e0a304c68b0c11304e6098608984b11b40e981a69847094c30c8c218d26187a60fc19900e5307630386890ba9306e18c8c198ace303a60bc5d50bc31a242f04c1581c609b22fcc6890bf1304e34585e2982319d433385dc87870e8c1e14c0f8aae1682606c55902f609b2605c395013930260ad8163006910de0c08436980f301c4a8845111d1301e21c843f11d5301621c843d127d251e2a88553128d) (ReplayFast.packedGroup 6 0x199c31540158d0a00522dfc6890b7d16f634485bc8a1b1a0c28646438d0214321b2c64706c9190632283648c43190c1b245eb8c920d922dfc64106c9094e3108252814317ac05040158b7e00522dec5bd002919ce1988353083600ec33946d986661b62372c5590dc907b62ab81ec89870ccc26146318ab218c2336c5570cd930e62ac8c38987b156461e410b80fa042a083c07d020d043603e810c821f01f40874c2f86a630ba04ac07b0129302e03d8c0a813b01ec04e459d8aae1672152c2330549167e2ab859e821301f408443ad866a0eb22d1c5570b45092e118824a8867156421944378ab210da217c559085d10c62ac8430882b0cdc20a434b86660d2a1a4c3330691026e03d809a812f01ec04b43c78ab60f1a04cc3950131251e2a689468c5f044c04f862f0109091613680e9048a02ea629c6330b9d2cc61988b3098a3039c0218c4f833201ba61bc0e7103e06740ca86dd186e0542626c1d904d919f6333867c9893166c25b4c378dba01ec192820d04da016404a4b65869a2bba578c0e715e12cee1968af8966b01240b44b318376170257cc05515f12cb60dd808096130c940ef822295f3015c1364af1817a008c0374673868219cc23f4aef81e6066403b45d380f20e7227ec62d0ba5078e27e889c80f3193c2eb807e80ef01dc00b807882df160c203416782de00740b3409980f6016c0f1809895db00bc0604ac18b9e175e34585d68cf706cc4314347866601341a346638cc619ec31e4a5b822e04845b245718ae2303a529c5830901082661a8208903f014c40dc04300dd205e0908bf0901f040c00781aa900b00940b445c1807e106c2e047ad8f5a2e743ffc38917411f6e20286718cc2193a033c6710d16193a032c067000201922f6c1cd0df102e605c86850bd90a8611982a08f5b1eb43ed857f0b022f723fcc333008e0d5c1a347f58fea2f5c1c78bd28feb0e2c1c48be48fe306d424047e580620e0a3efc0d701791f6e1ae8beb0e562f823ebc56d05411f1619b85268c5319ec31445df8c5a177a3e0c38d07122b6a3d8c1170105181e30386890c21198634586608f5b07c42c9850711651ea603d8053012d1e7601c80808f330d743894795875e186a3bac03900c51dbe0dd80828bf719ec2fd476583ce134a389c71301011d2607583bb01791d160e1821a8e57160c395473b86de0d9c04b472b838204842408c1101051c9e11b823500691c5603f87139822120237cc039031630da30bc6670c2d186e01f861a8dbb04f409f826c8ceb199c33a44c3809a0d2225dc4c309760e0a21ac557062610d236cc04706ae0d22361c28d033d192e32583648d6b18cc327469f807e1a6e040861d87360a7e2ef862d0cad00a6186832e80332e1c36c814d029e052414f869f0d3601f400c80290df21004361861d0d6a03e408f8aed048e02ea30ec61d0dba16941ea86d48df31a6c03e801900522cec08980f916021ad416980ba8da302042ec86b980c6174634285d0853f0a7c35a807d029a052434d869f057203e459a46b18d1619c214cc22b01f20a6234bc22b053118e61f8813301fd18ce34586388c5f03fc311c5f90ba9186e03f833f0b8b177c316863e8b4318cc31a8690878703bc038437f816a061211ec6930c45051611e86bd028a168436883c30f0a0dfc0168029079a0eb42e28713042a00ac00c85570ace196425e867f0e2a15040b645c58da200b4014837f079a0eb42d0802b00321414283848d092a17142ab8567097a1c540b645c58b42051436883c30f0a1c4a1e8c31503cd0f0e0158019029a0864317871d0df108f60a28785047a1b521a2c11915e108f611e827f04f61ae40a78696847b0d3436885a1028a00a4010801907860f443938345029a086405e871d029201c436186b10d3e1a6c29680b10192036c2f885c50c3608f4620472787860f4434b4715870200b401582310a8a1e642c643c3828a1b443c2834d07ce053c1a2c34d005a1b440a285a100320dbc1a287150e4e15640bd83c308a61e7238ac6d1028a16842d6801906de00b41a683450e561c54393c77f0e4d1cae00c836f005a0d341a2877f08a61ffa38ac557097a30f2368c1450b421e142a183d306ee0e0436887148e4f111c22987f08cff159c33f86588e2b1b5436484530d791c4e35c873b0da91b960bd84328da312342c6850709fa14642b3820f0e8a134a2d0c5a10da118be01480190ec116860a2838106ee0dbc03d85a10c5e0f542a186e50e291bd618487ac8dcb155c2b3830d0b2216343d681ed05ca1d24252462f8b4218bc2ab85670cd918be0a285a1029a00a400c87850c5e1c740a780bc8c5f00a400c814d01861c4c1c0837700f6053c0a4862f0fbe1bd439383230dca1eb4267462f8292053c0148019029a030c1c083770b561f94317872b09e613d43728aff041a133a38ac7650da91c4e38985ab0e291b9603e86e50eea1dbc57a84e115f11dbe099876e8eeb2cc42708b248dcb02cc05b86e48edf01ec08c8ac08b4316840a287850f5216ac3d8876f0a8211343ce476f8f0a1ea43b784590f291dbe1e9802d00520dfc1e683ad0f8916860a2837f005a00a42db87c10aae159c3ba83d3079a0eb42d0876f04c61f1428984328f8b155c2b3838106de16843b7825f0a4e10442b385910fb616323bac5570eea159c1c0836f0fae)) (q (ReplayFast.packedGroup 6 0x1441c68cf500c12bb60248aed02d935460cc81668c3b187403f4d4f89e60e823f2c7e5021935361a8839a99b3005c66c4d4b871613941ce4d49809203046a3c02f02d534ce155887298eb0e341cd468d82661a3246fc43b113515362a1858c84ff0c642d142538a9a09fc064825291b734cc46f844111b523f60e28d0091ef014463a806291db23b448188f5055223f2476c8ed11ee0acc47748ed855a0afc4764d4586821ad41cd4d4386a200ec0304d41807e020269cc38d011525d61a7835512e934de69b8d39151519a62fc85e1072219a269fc41b069e0d0269eca55151e33245304ccd807e333269dc5c90a1934e61a98bae9a6f0d3c1aa8a889a6b0e341ce4d2b8d6a0e7246ccd2b11b11a462e486909a67116c222893c88bb110c22c845d11d134c62ac8557099134be02880629a5b012405d467386a219ca695cd2b1a5a117422788e49a5b34ac4758457129d34ae22c845f08a6238a694caf900e9236646c8d291266115449f4d2988a2116c49a48d991ba237c22688d89a4f17540404d2588ce0e2c2df4d2389e20e7a690c11f1a2630ac2024d1f87d60e243104d1d86560882331c6630811346e2ff86649a330cfc626c6630809050e0a181411899345e14f839e81db03b4121c2430175345623481aa9a2700f408f807e9a231ad419f4d0f8232343601f807e89570e5461d44a3847205921b6c4a306da12aa2b4c5690ad60e0a685c017004a05b20f2c1e5027e026a684c1d30351341e2998279057e0dfa17fc5a905fe0c82682c4bd0b45340e17e8320985f30bc46f88db08762362617cc2f08aa11244984c2f927a10fc49a4673985e19cc31d835d0ca20e72680c46f094d33fe1f5840699fb13ec1ca84cc99f70e2c26e839c99f313841cc4ce199c22cea67bc37d0949316e1df8c5a99eb174c1cd40e581ea03941364c7598ea1732602c6090bae11a40dd862101020fa40028c05021903ee30485d708d206ec3108083010203ec00281aa99e700542ec4cf1839a026a60bcc170d0933be63a864c8caf17a432b47ff8346022a2e9c4fd0cad0d2e1ac804d06b2174c3ff83bb0696109c5d14ced884e12922e9c7ff06b20d345ce8ba316de2c1c01e842719122e945cf838b09ba047c2e94ceb8d26016c67547ff86b20d345ce87ff07760d2c20b81bb09d22a04234803908fe3046608808099d30a7c04047ff973a13a40dd87ff19d133ae34381e10dba0cb40cb821a99d30e7432785d70f3a297c01e808099330e7464c864e8c2317843084ce58016339240fc0ef103d30ce0da8c3299cf13f403147df80760cfc03083af0fbd339623481b5034d338e23481a699c30c440864c9b8082326a66fcc2906c931360298c4d032a03b440f4cdd871e16fa619c4691865313604b8c4d18750eb61d6852699b703bc0298c4e989b0c5462645cf8b9e175c3eb4cd18376177c04046498bb218ec617464382aa09b21fac38519a10fce1f983f5076619243214cd9804a05aa66bc469037606ac60e808299ab04bc044468181de1a02669c089182e01fa668c4271911333e0288060999b330c03f4ccb8b8a0d0a664c1330c5d331e1ca80990dba1ea2349c3950d2533160798c4e998717141a046398bae0202239c47308e2149a04fc09f022618e2660c16502d210941254cbf804a01ba65ec1b308da1e742ef864a9977105c1a04cb988da188265bc049017932d60c38062868f0e141a34b35805e05a21a3c427068d031659a824a817f031400d80be95831e7456087749967175c658c1b3010132be09c809c995b0fdc2934cab8272318a654c30f0c59329e08c8100991311bc0e28c88994b047c1d8861a8e93012c3a44ca386ae01c2650c19500dd199e2ee85d50c1a17843334c9f8016022a64ecc1d1849326e1d8833e8d1707143454c998bae020a64bc579094132562ea808499270134213834a8b3f0c4c2b9859e990f0d0426a8c869923074c26f86f88d0b0e4c3424c8f86ce0dd42524c8d812e01641364c8b87760d2a644c4fb0949321e20b84a4990b01140298c8383321bba1dcc47308e20ed61da83b90a4d2c261f681028d17011427d8199043e2c2411281db0d1630560788c149903177c03f4c7f869a1e9263ec15503dd31ee2a1859098f309b463bc0d101a600d263ac5e1011131ce0c38204890b15f4277848498e3008c0384c6f8afa13bc2404c6d88d21882635c0f300ed31a62df866e98cf2be40374c65889e11440314c63824a2cea630c1dd0541317e1f5864a98bb073404e4c5b876e149a62cc11f007a021262bc1250d010d0e1d8834281c7038c0ca42458092091262ac5f907da040c00885be989f01146274c05852606aa59dc0a50211206e1928b3a8faf00e403f469581ce206a349c1e118751a3e1f8862e8d1b0144044468b967601ba344c1bf0f391a1e0f0839501351a1602881d701151a0e028808a8d03029405e4669826618e40048088833b00bc05d4195832a067413646678116002c0d3465b83a2022a317c03d0c5d170619885c0867f0cc419f434386620d0a19ec33106790d061988340878b154c1e246358876301211dc229047508fe114823e8c5b08cc3eb45f78c6a17da129c68704a5183e316860e8bff18b42ff45e98c5a17a2310c68b0c411926334865a8c0319a430046478d1e1a32050c6930141191633386948c57) (q (ReplayFast.packedGroup 6 0x25c41ae839a828702e41b0822b045a00fc0298143012e30ec23681cd035a18342ee8081036e04e44e34d0f807e27dc4d084d1143a291a076c3670b9a03b424784fb1a1e02e46b0898b1af306646bac24702cd358605c8361045608b40298143012e30ec0e6846d035a183432a81390c462742687c367045608b451789a1148e014c236834f19f630ec32781cd1a1d03b6076836d1aa30664650498f81720d844c5898f0252029408682d71aa132861158229044a257616a82e110e103b62e6836b06ce00fc20b8d6119960d8407680530286025c09c898681db0d84665822712ba262c4c78129014a0434076829b15f232826b0ca2f13421a042688a468287014c04b84d1044e25a44de814313b10bfe2d482fe99fb07046b045a18cb2168207fc11901fd09ee2d9827a99930fc46644cf9871633e246dc4f71af1004600980108f6307043d8445d88ba236a076c04301d932960f08cfc86870cc465240a1845e0282020c041068535b60228d6c83cb0e540f24d2786ea129a2e6c5cd142d343e30481ac9903105c34048bb9172225c2d988ba942328441a7897f92fe0e72584c32b044903160628166946b11b44b84a1d845608b40db846d010227d660e81aa930f1a044e8497f8d6a0d024bcc5dd08da35d24b8c22b045a06dc0d547ff835e105c25447df936e1a061a783410c831ad467d4623869e33ea2a4c549085117361b089cd017226cc32086230b9a36941d78681009e0f0a340c03f066208bc11685bd0c6e0d3c19f46418c461a041b080b912da19044b84681871a00fc198822f045a01442de864d1a991906311803f066208bc11686810b7a1904693468180a225e2320c38d066208bc11680150bca022c044812f18c60fa40d186408c470d8405c85cd007e0cc4117822d136e27440528623022204844fa80e3146a0e441f5868112fe01442de80150baa179432087ff01011a064b382270086368a311c0b9136e17341988cf3009e01441e1897e86c304646878623161101ce02183c301ce0494039881b06c117366d385cd0232047c088834d0fbe261c64083af136627340218680930f0d3431d8651192628723efcda70b9a048408c811f022226dc4e88da113e917360908119023e04441a6803f066208bc11689870b7a173431b864d18ea26dc4e8897f014a01243ef4987869a01444bf896d12e6261c0758c930c9e18cc64083af1b53091c05f4da7869a0cc46d38cf31a1a01442eb897f0c9e324c4c34da7869a0cc430d8d0d01720ebc2ea85f9161227344d98da58086039c62b4b09845e08ac5844cf3845e08b401f8cf31a191d4e3a984c89b2701146c94da381ce03b457c8070994302940868b3b0622010c0738d71194102e601f822f0452344c1d880b89adf01246b74ccb807e332c68945eb89d217aa6d0c0a5048e039c6964d9b871a366a05cc11f017217620cac3310c35038e093829b0276041a039c19500e2038c039419580ae015460a819500ed0b6e16a82db02a1367e1f58d20983f011460f4d9d8b8a31623d2c0530f49366e274839c99cb19342f0864f0c120744672865a9b3331941ce4c9387120e6a2e0c1bf0b811f1619a87c48c9300ec0dd8649010131861fc809b18c2340a645c04b191513f61c28c9280c718dc31f863b0bc213f4328808b00c607e41ce4d979936036a673cce70c7d36561f58cdc89a3014c34944cb89a20dd42654d5b9a4a197c6ad4d03814a041a2f9c11f023a2a0a2d0c5a3086a0c3417942ff8ac6168417f452b819209e42f98d0286430f7405d41858a6a061213dc27b0a560ab42b283210b4316842c34d93833205a234bc5650d2d364618b85a2835330c42fc81a9034a0d8c0078102896f0e4c25b40ff87da03fc31180828b9f00e402885cf00c523f627d88fc9b1f13dc1ce4285850a092a314c08505a218a42ed4d8d982e1f5a006c00d011500a61448028986b081c61a80848787010c1e14d8b8a7615826c4c0450482066c0b24d87837a04840414cb39966193a6bcc38d00a2062c6bc468d87221a32308c65b0c2208126b9c355073933c61f682951ae6003c6784d8586f6134a684c46d1a11360e0e88204896f12dc0454d8187da35ca338c671080d35561f0815080c31a0c0b98051011200e403080c9060635526bfc1dd01c92e660db8b989afb166c4514805802e201225bc5e70cfa12da208c411085d35ee1c68051073a174c0314d7986aa35de1ce85d30ee90d8609d815086bf0f4c03b401186be00441b08d73052a17f46bac60d035535ce14a811b020535c60548137021135be12381649adb064c0aa816481ff046407f4d6b9856020a6b4c1990449118e21284210a4d11862ae823908c611840c3841702cd359e68b8d129acb0e241cf4bcb87160e245e54cf786d633da6b1c047069135862c184670e29357e1c58c9b0d6a33e26aec4f707411f9603e83f9053a1f92695c38b073917ae1a78d2b1a7d0d9623481b9052a0d942f585fb0c1a040c0078d149ab70fac0b74cf18bf230c408081a5025e33c26acc03b06a20cfa640c03f067d19960df80808b97101c6408664864f0c9c0cb8224849b13dc37c40e184ea172a06cc0e1049a036267ac03919e909a6134819e9aaf19a42ea4d4386a201441c685d50bb217842e8808b0112018c6a180c9060605cc6aac27d1841354e08b866899eb) (ReplayFast.packedGroup 6 0x17542de804f0bf21774306822b095e30940d28363148e0734605812f027204144ea409d802a06bc1158229007e02042ee860d0c56093c16789ed13ce12c428d89dd024202741ba8cab02060b4426a836b192d0b3e0e2801484a300fc198822d045e02042ea85bd009e1774306822b0272182c04a424f807e0cc4116822f002a06bc04085d50b7a013c2ee860d0456071c258851b027232ac0d2837318b900562e68015133106b60cd806e817302940948049048e030a04ec41713ba27b41a7867e802b027400a8425084228bc4b3822706c202e44e889b7195604d61fc8cac802b0d3c04e8417002a00fc09a8340802b00544b0809d044e12c428d8cab07f20fdc23141358b8a32c2081c46512e102762688015013a279c5ce8a2f05b60d8405c857913a226dc1ed8caa813b13440d684d5002a0dd40818361013a271c16d858113b5027605c84d5066204e409a89ad037a048416d8cf30af2013c047809d0f52073437c896c826b04e401f8cab024a02941b9836b06fa1ea4254857905b625cc1a8813d0ae9040e2e68251045e142c1278509045608a423a803f13ee06f404085dd0baa18ac2fc85ed13aa045c07e810305a20b3c1f8831d026a161432386028bdb00fc198822d045e27dc0de80810baa16f402785dd0c5613541158229027218a44dd811d05a215e404787a9013a17b44c14629827200fc198822d045e27dc0de80810baa16f40278cab024a0dcc1b5837d1a06027465484a886eb00fc4ee89ed02420dd403f460b839a06922bac33f07431ad41d044d189a215d450b8361017226a22bac0150a3604e4117822b045a00fc19881b3196212bc2ee85d508da18342de8987034a013c0e68c0a8a3726ac05c89ec89a304ac024824702da00bc0758d2c896327141b089ec895f08ac116803f036627d465843db86d60df425443758bae27bc107c64f1ac906b600a8cf706da15e40d6820f06c202e41ba82db135a32ac4e342db845608a401f82da86eb271465589aa85b706f40908628841f08ac114803f13ee27b40de80810bba18ac168811d022e26ec65589d4835b33dc0d68a2f06c202e43ef41ad86da33dc00a82db06c202e40d689db041e27120d6c229024e04e4655810b1356270c16b84f903590b6e1b689ed149a083e27c81b3045608a447982d711f506b60d988f2828730a467f413d875e03ac65b40158b9a00544cc40799a5a0f6c061401580f2005427d81431449034668b807e80f3034400a84fb00f208a4195821b187a04f40d6848d02c22894178886b10ee12c4189887c835b0ce41ac81ad0622026c04a808f05ae342a0d6c22b1106221421e8880827b0344195821b12ca065c0c8822704da016409e809481a3005427d820f03b2077406840d3803e00cc0b240d181a2105c26a803f0fea2842068c2270456059c40282410472034444181ad108d034616b808f012e024409c85190549024e1208166811f0d9c1ba84a8802b089c4b1808f0126087c1108287002a0d9c1ba8c8f094e058406883070c590346115822910e100561178227045a00fc198809b18760c2c069804f00b609b400a860b12d1024e047822712c607340ec81dd05b630e42578225065a03442d1809281a318b406840938456134404944af844e258c0e682db1872077404784ae81a3034415044af845608a4049816110e221e443b82a1095e15cc43e42db83ba0764047822712c60db4647851b044a0cb416d451b86da323c113896303b207740cb822705b7262c446851b0db9034628c85750dba09b425380590e75033e17881270549024636e8c8c811f3474584822712ba07640ee807b045608a40b081970d6621c4047888d12ca0d9c1ba809104da129c60480cf05b5023e0ee81d900f6023c068495d86da32844ae822103b207740cb8c8f131e2236113888d012d263e11389650db925a611389690db9262e11581d903ba10c43168887110610e4442496383c20e542378ca50d26133c10f82210136034c18c82871819223602c888c81a308a40b081970d66258c0688c0892bb08ac114895c930f291c05c89bc92c7089c446c96504d9182e3058a3512c522261c78c4889a3221c44684af1109050e0a186230c9e182451a89f0835b11544444143807e28745ce40ed8b3622d2049c22b045a00fc4fe81b7010230740d240798b9a00fc04981ad01da13ec0a18995144a267409080790c45050e05c836102860dcc51284d10fbf274465589b689a302e41b0803f0c460d3c32785d70c6601fc19f8121075e271c6d289ac81db06b405c80930b9a0cc4076899513160484679804f18a103b60d680b9012603b401f84d102860dd42528417144a336c3ef467f824233320d6c0930b9a343a049c5cd035a02e4049898b134a105c6bc409381da06b44c784fb01720d8401f8d6106ea268404984a9082e261c1958127027203cc0a8409389f608a42c5867f139a26cc029804306e60dc403d8129014a2cec01a810d0126310c16b887710d612c443e49a181720d841138969137a27640948c36931f26842e6898f082e269601f899d069e26946a8c3410d6a324a4c7c5cd06da33dc4c749a19ac20dd46a884a6835b1734115822d134213445238a2f0c46193c304819908da06b40e6832b043503b62e6836701da343c0a1899d132a00fc090807f0bae193c2ee860d069e)))) (q (q (ReplayFast.packedGroup 6 0x109c0b54a77846608c40e3832b05e20bbc4d18579024e101c4c84a7588ae11444e24107846608dc09c8127020d181e61281d30c0e0812268c07b09a101b60e482f080d301b4034803490e701340e489da856721cc43f82b3112929ae1a7809c949b06ec508c03906aa13a416d41ab871606aa4fdc1b7026127de0e2859693b708d4118842702d9165e0cc85968c3b00f430e44d180a6186a007c03f036e021426885d5001e17e46c04405836e27da1a4c66f0cbe11fc2028417075e0d22094c0a5053a04a24e3c03906aa1e924c9c039132526f620b8d4491bb30f42088c4302d1205e2138385191506760ce8d6e8f4b06ec4c9479589ba359a3bdc04706ae1e9230dc333008e1c9a2f8c34f17a916f61f58d188b2f01144e3441d82262d021f9c13914210d7e3bd811702422bda0d5c4dd05b5065e228889c832304ac12382ee831b117449f893b089223720c4c835105e16bc41d41538bc617942f086330ba219346cc834081fb310c06240c781fa04040078363035502762f8809d166200fc04085d70c9e31d45ea409d813a031c1a18b3117b9031e5988b1c8143065c0c8826c813b06bc04e819913b6105c666811106bd02760d785f1013a2cc41f987950b2e00fc03f85d50662333420e8419082e06bc04e8049015e2cc402885cf030e06340c4816902a616f40db803f00fe17642e88ccf018e0cc40288cf30c7617542fc861b13f62ea40508d968f2b2cc440b8b9c87e706bc04e8049166200fc1f981110f2a04640908b4301d6029405e8bad075e34446494795966206dc5d443f3871a2cc401f8ccd00fe17642eb85d10c9e0e742288d2f0b2d02765988339025626f42a38187013a2a9c5f885cf023203ac33f8b5e813b0ce409589bd048e2cc401f8331013a2abc075867f017e1e5453b409d87e632ec04e49bd8332151a2f8cb3115b9045664d863d1852045213ec21d04b209f22f6c1b71739165e0db8a8487e718ec3288c7486070464334427d84ae07ba044c27d00a21a0c044817306050ece29c8590874b0294092810c86bb0d6c1ae880e860b00fc09085ed052f160467f413188da26f2050c3a50bde17c432e80a10b2e0c1409883f3052e329c1d9430381920c0c6104a47814a28d609280ba86bf039c021835f15e10e861d083408f2b04643ca4a2f861a133a4dec03f1379271e118823502c9262e118898a8a8f012412389c71ade00bc0ab85470185287620b880493eb27d41a88aa084a30d3c1284a178272043a508c12702a127f6090811716b527de117812119291d16195874482871e7409081430bb527d61a98aaa93cf270c0dd8b31069a00fc57786491822279a4f7c23902d527b60e1821c803b009400e8070881330a420449e788d22aac2738c2c93bb06644028cc493b706644028c5093b327645d349d5848e27524ecc11d02422cba201c363080527564b38d6e93a3306426749cd823a02124e3c1c31ae926a619589a8938b0e3416d45c5838617122f5c03f071a17aa4e1c03f1386334431f49c3807e34fa4dec3931377075c333c667010126de04085dd0baa18342f08c9f19c526b6688839c935709640f749a9838608924d2c12119f906a614a811703523252259c54f0aa212ca4d0ca6b07622ac233fc2470cfd267614f87d6932713641c582da87e70fb41f9446b932611ac5be4999860e0b543164995823e15f438a446b88d6264c5ea41ad80a606b236ec33702ae00d2235c03f0cca1b742ee43ef88d60fbc2df48c788aa231a4c9c34f132519ce0dd86729327264c5988b829327170427b81b306c2263e1c48be293170a04136498787820f9a081c64f0205260e01f85ea92f301143d2411587da0ec408a840492e7193c64941ad835a331a4b8c0eb12db04ac6d441ad808a03c40d6496986120cba4b3c02f1a59259618685a292c708bc581411b823633c2339c4e90ce510560ab84148fe311a43f8433d882e0cf2103c1d30362081a4b0c6331ab125761f68d248d6b1ad41cc48fb87d6356a479c60919c502a60548034911b08c411a816a910b0e245c0488388aa22c243ec8b1089222b243bc231046a145c292842902d521ae0cd819304d904a6094810c86cb0fb408d83648fbf00bc0b2473b869e285236ec67518651ad6692864c8d6702a4087467f814a04a4696464780f6014c02287268c57006c59a4629846208d40b6460b809e32d44024603807e046420385ed98560212203c3ed0232101a2e2c2470b8917360db8a868b8b04ac28d458586b21b0228dc32b05ed0df61b5837d094d142e285811702422d9a285cb4502322eaa284c3b1189a326a268c03f022e0a544bc80848963077409f8094895f0fb41f58a7489570e2c1c48bfe88cb0e2c54f43f787122a6a1cdc1e103ca11bc1ca84fb099e258c2908c0e86eb367464d4361807e0b6e674839c85a30d9c69342cf81ae061c032425186a62a5a127c353154908be1f5846d19b908b61f683eb16b90696203840b06b60cec1cd410587162c7a04ec3510092059c0b68187005e34b406180d7075e01946298d58802b173404e899d020a173404e8015038a264a082c015035e00fc04085d70c9e12bc1ae8103869e363a04ec09d007e0cc4116822f002a06bc04085d50b7a013c2ee860d0456040c1b08251184a06944ec81cd0955040e01f8331045a08bc00a81af0102) (ReplayFast.packedGroup 6 0x1344130825f04aa140c23a806b147e27a452281e903a623340e4832f173a0c7446849518dbe1e2e2d686d689a313444cd878b14260744035838d08d2269c0028001034e253e6098d388f530d544a5478b93c6134436ac96b14251346268878b129e1ea426a897b00720d5436a481f87120b6a3d4c4d10f1628ec26a898113d2192401c8469140a02043898a450bba15fc33a804d173a11fc0e184170c511e2e23a84fb00d627a2268c4d10e4f11d4368c06b142508d611a8231030e01143c5816489a307c41ca84d5147611ac368805309a2254447a87a91876272c0978a09039a0e2434780fb1362184c639881e8da301ec292851714b610a4199804d0e4e013c4bd818b0da2284a52dc25504c207c40cf846b111a013450049c988761b5a4c5c1991611253e642894e92a31b342688a04929f1b3426889de929b07342f08d38929700e416d488b90f60aa4445406780ce348a030c051071a02040308ac0927b0d442e948558b4a215249dc4ef09da2e220aac04502a924d611c88d89267094469b45d3871a174a419c46b16f111662ac845882ab064c0aa4831906e20c421d8832926304640898b2e87030dbc1c084a891970da41bd84a8841300fc1044711913e237c44c436186a20d82104ccb10366082214cc30105311b2638886c9006923161b88d84812b014c04a48c3907220ec2d2883691832304462844d1185232646584511191113e21984588887113c22148eb82ae149a474ca73022e2a0a470c12116dd107652d8ba0835306dc0d4417f861205fc4c5415582aa05a21afc8e106be047c20e48e78726119c4e44635866610a20c6c635031a1174223845f11cd239619988e3891a10a2457c445115d18d60c6845d12a2112c475444f8c6a113c49e844d127519de20b88e30ced238608e835e88b330bc22c843d08ae114c474445988b2111c22588e488b3238422f894c888724c4221894b08b22532221c4470886253a498c93512621104499444f889e114c4a848e388aa11343a046778e86203422887fa860f19dc603894f11c62532150c3070541016e02d81d901292cc601d83910b9e0d0c03f80618bb217442ea85e100c12c26079835700ed122e245859295e315f467f4aaf8076330c3ce456f8ade16724acc331045d25561d88d20921b01ec1ca8c269207148c28f83fa91c7111447246778cee240c471843b11cd240e22a8449129519de22d8441089a23822ffc5ff0ced23d609c87a891df047c30e42c78c1e04646ab42bd857a23bc16682c7122523be15e8903059623ba15ec2c1058a0af447a42b785920adc486491185560b0c15d89109253249c4aa89591251249e2cc89268c37013430d432783860c9a13dc2f904f514de0528ce0847f14dc11f4a3b80d628ea542c5d10c7631941a04a7786a60d0a527c9910bae193c1aa8c92949313dc6b34a35809603ac1dd8c5694470e340288cef1a9927fe1ca809903ca02424fcc34f1739174e1ce85d3199d276e1aa8d9a8c0f137c303440b8762102a4ebc75303cd27260dd89ba937f011c65149b7803631c24adc95912aa24ae4ac895a924f24ac4aa8959124d24ae2d585af0b4e24aa4adc5b512b525662db85ad12b1249e2d585a5124d25662d98958935f0834143896882530fe409449a7837e07444db49a3807e0cc41f685bf0baa183a4cbc5ff0c951aa635485be932304643eb498d80720212209c17d082610ca11fc275016a08fa4c2c049048e05b24bac5a5112923ce47985e2908b30ec18a8096901f01140b4828310d62be4054460f823201fa0fdc84f109207ec42245ff8bfe183c407496b92d62d944b7c35512f525ae4b5898512de34d4327838d00d608dc4ba895f01f627224c2c4e900d525d60358469071a08dc69a872b0c9e257c07d89d692d701ac23489a709da25bc4cb857f12d604844d1496b80d6311c33b85df0c1e06ec38a87d7000a00f44b58d15131a0a54021899092df01ac23a85210a2e08cc118832b03861634178495f8bae0e340dd8b2d0106001c0888c0481f7175c596800701f50316029826104be191c0f483711875010e0218231046e039c51a406b818a01ac50042279a96139432782db0c1206ae0028c24834b0e3434140c59446276c01f8975034a0d3c0628343035626140408227046a08c44fb81c502da01244b7895f1a8626324c2c235046206bc0b68049036e26ba0d5ca2313b625d41a780c50686069411a8231038a05b41cd8049135e26fc0db803f0355031651189db034a27e44ff8a2313b625d40db81a5069e261401f851704aa08d404085d90bae17443278cfb14920714062839b030e34bc4d149ff944627dc4ed41a5869e00fc542811100fe175c32785db1852071c119823106560bc42bc81a5149e13cc67c8d3514920e6c53b41a5807e01fc2ec863b0682175c32785db185206924bac06b1446276c20b89ff022233344fb897493ff288c4ed81c51446276c542806b082e00fc4fb8975068218fc31d85df0ca202040db8ba719f613cc4ff8d350736265a542c23304620cac0e382ee943f0e2c5134131836604c24edc9e3007e0d3c27b81b30dab0b6c1c48a1e8d9b3214235406b94460134035861b84c209544ed8a85038a067a035c04d0a4a098421384fd068e2a1403583d90866186c36a86cd08761b22368c03906aa1b42542c2350462)) (q (ReplayFast.packedGroup 6 0x33440440df8eb21d44224872c80bb071c1bd83690fb603142f284a909f600cc00f8a0109460cdc2178027141201741a68c1e819b201c2d987a280bb0cdc217805d10122064224874680bb017419b842f03e2161450987c7100e1d0c0ba832b0f5609dc2d4818f103a09fc1e683e10c0a1ca43f686f70b8e033406f4a138b0a16cc19587a308921cc2504c33306b224cc39987c708921efa500c585066606646c5821906b224cc3cb87c70b661f2a3edc1f107d21f6a4ddc5671395204e4dd8813101a16cc3d349f58ace272c40a85ad101927a63ad87570b561d624e5c9cb0b5e16dc40e49cf939e16bc2da8820939f20542d4881293971ecc2d587aa937726ec3d785b10f5526ee2db85b5103126c636b85b10db5269e2b38462818f0a54063499b88921b5a4bdc3370666266c39e845108b61fcc4bd880693370cdc1998441088a10e43a1897b0e71264e2208981888a1d0a4bdc53b129d25be372873092bf0d3c5dc47658fee1ce422d87fa8d6710fc3df46678ab2099c13585570ec9161619986b30b0a199c5c3801f004e320a3edc37b06d2071c3ed46b386661acc383c9f517711ace00f802718fd199e1998bb9066e007c01386b30dde199c37286d30d9e10e422086cb1b161b5a359c33313ea1612333c1f10a0e031426a86b317b200fc0f8834f145a06b4570838d138a25fc42184170ccd1ace0f8850517b213dc369463f81d619fa31ec7070f120ae43d7419d8092091c0e4812b0339177e6c584a2846f00ec1a88d50815b08dc0568462849709641258d6c881704dc359439987120e621d8c4f3170d0d160898345161d00de4af803680831cdc0c64037809201142058037130201242138b0a806f102c1d88049008a00dc2138579082e25ec2ef835300822a8a205c3b1009200dc21385790816177e5dd8b0d13262ef2205c3b117a2105c01b83410c7e177c6a0848d09360ec40248163199625bc44e884b133607fc10f8afe876301240228163006e109c24d8541091a105c1d8840b06aa18f24cdc1810e6d18f644e884b09e613dc22d889f0b2a08945c3440b8af2266c1a783410c7a18ec6148651192629a408f840a8763011401b8427082e0ec45568a8d07120d3c6a243b1891a109c1aa83b1178e2676279889c87630d5401b8417068218ec3288d4d07122f6a020c11f07620fac02048578ab2215a4cdca61151e264e08f825e93030d4c5314663899e1cdc26440418cc601024bdc24f177925ae425896b113907465bd81d115a525be44d884b088a22724b5c45b113d215e2aa818c90872e9c0de8b8683f3218c42181f910ad240618e890092bf0114213835892b715c413184330ea5253e0e284288cc3060c21944038d6219842be840318dd192e198864a928302d40c2421185c20a0410889688f9314ec214476b8ed616cc3b440a980fa0154054409b86160c2404d42fd81920bf432e42cb84ea02c429a82cb0f911ad61c586b48d2f0a1c109832e82471a5c09186010c4d14be13a852e925f044c57b491d8226048a0c2c275030923ae2008af68f9b02dc05986e68a5f14bc3e644cf8992060426748d1870a33b2466c92112820ab448e465b882610cc19b8034834f06fc0e889a708d2001400081a71826196a446c1bb03662e0a033c067090922260e9888890ef16242c584fd084e0edc47585e68ccb199414f8d22905732cc1cf46798cf22222089c11f02262d4a408c4fb1a011226244849907051f6e2f284a68ccf17940e488ca8bcf07244c245e58b12162c3e2406386a2018c6438d7a896b119c1c681bb03ae199c0028001129e338a111c0a10445075634285e70cfa179401c805108da075c1c9835303aa2a1425a4727814a257a031c051071a00ec1a880628dab32ac09c812506e63182337c565053118e63ed83988b830d3c2e0461b88d206e452941ab836606ac6584613807e04641f68d188c2320ac41a8203105d165e11482fd184608ea2cac2890e110c56186857084e70c5463c423b8a6a0afc11d40e1847e09cc07044c785d61dda142c53f05090f16170832e81bb032c1d180b5078a131c06e452586aa33ea268c38b09c20e7a240c00501090fa61198a0106970d2c368436b889a227a1a5c9e713c5098611989e313ee066402288768467278c4c5823284bf0fac2e5423393c61b544f180c50a4a1484130825f046607842198c0f099508ce39384d11476284c2748a1907d208cc4e78119143e25ec4ce8d72846728ec06285210a2e041c11987f50b2a0dac1a581c10b0611a4240881118d10fa61f483ed139e08ce1198237142d134630d8a3b14260314274896f113908d6493895b125d07a60a48096818b1c9c51d81bb0189075601d83530d0a178c2f286330ba207541a040c58da2284c0628235190a07a44bd847f86aa264a11ac611133e13440f480c509aa075c23689f70332165c51d82350386105c5ce847f0cde30c40d38005134a28c2268c0c503d218444cf89810072184c268826104be07bc0eb88568c270e4c0e28a3b08ce26ea308c96b018907a62688a2683ab10fc69740c589a207a40ea826104aa03140cf41d5919a27a42688a3f03d2061c26a899f03aa0e4c3088205000218e4309450186a235ea11ac045111907a646881e909a223340c58981046a1402466c4d11199234626889e9119b01ac23a850083d3) (q (ReplayFast.packedGroup 6 0x1e8a2e4c69d01be01742c283330066007c2e485e50f5e164c17582ed02ca05b42a0877f1b1616344dd87a68bcb161402e85e48b93161402e85e50b9118162c285b30dad17961998bb50afa2ec22e4c69d01be01742c283330066007c2e486db0b260bac176816d0a821dfc4fa858c8b931b6c34e805d0066007c2c9853905d60bb40b683370c69171e29c85670b1915761bd83710ab30c2451744ff8612079a217c0c901c1037e02e80df085e0cac28344c186660d1422fc01f00621bf206fc333085e037c10b805d07661aaa215c3370855037e02e842f098225a4144845f066e10e4219833303960ecc06f44c1866e10e4219842f00ba13fc22f837b06e2134c01484a78fb61b3a22fc3370dca1db410c84fe885f161402e83330da6139c2798bbe876706ec5cc428d8e8e1f2c22b87fc842319dc3b241e9804e0dc40f4420b8fc21f742d587e683a320742d48818836315b41d9418f8b0a16cc2d4827f103905a60e881d703a62b1a069c6f70b661ba202ec0d3031e06c41058495091a017419b8033003e201c372816880bb063c105848d092a0314069805d0066007c14684550422155c2b385e50eee05b2215c4bd085d08462468495018a161421585ad07ca117c10888c50a090846019801f042205b222fc3370ab210cc2f2843984b230fa215c33710161b943a543e5866e25bc3d1428d891a03142c283370fe615642178433097a179412c826310020cbc2d6879e841706c40c780d30b0a0cdc199820b030e0a3421784bd085610e41f287508873115c22f87fa8857063c19b805d01a606c4105828d085e1304199849108561da43ac81f316e110ae19b80d3031e06c4105828d085e12f40c3858508be1d4419983e586b2007c01386ee851b061c199801f004e201c22f85c70f7d082e0d8818f01a616143678337085e0cdc37284bd0e861d1c2d2874a83630cdc019801f047206c4372861f02d506c606986ce831f017419985850da613d42798b7281a706c4069828d0856161402e818f09ea082a0c7c1b1031e034c14683e508ea0ccc3fb87a7094e085421c44a786f60da40af84a68873126c3ab85410bca1f144d7856d0ece06843c743e593261cb4406428d8c0a0a3414487a7088a1cc2069c1b10b0a0f9411c828d01a610e42ae84450b6a1ce424d87468abb1d04225844987be1f0a21cc439087e1d021f2c1b107ca10ae21d843910190f9618d805d0b0a0f94215428d851a1812215c333066a203440987fb09ea272c4ef89e1134d0f9618d84750b0a0ccc19a855d0b6e16b440987f7102a155c2b38463042b01ac50241b18b0a00cc00f80c5042a11241f288cb02da1e142a281b1081e10ac21d85ad100214a62ab85670f8910ae10a844907ca232c20fc7850dad103e3d5843b0f3d06c610a83e50892232c3c2874f0066007c0b6805d05c206c439e43e588920854215805d0b0a12540e483e508761ff42d985050eda1e7a1f2c6d707ca11240ae81c9092a0854199840f0ffa1de415f8b96881f11242b0852907ca057424a821508ea10f4207841f0cd617241ef88090ee208ee138823a87cb10ac22481c900ba14143b6815d042a1eac3cf843d081e0f923b6c9af0e5e23121f2c05d08ea0dec1b885610a5214f420f866b0b920f9401489af09a50f963b687970f3608fc1f286e890131ff421e87ca8e9f1d6421d874e88a71edc21e87d488930854019801f08a610fc22489ef0ff5114e019801f0e7210ec4f78742842b124410a84530fb51dae0d98b70842b109410a8d8b091a12442158337066a1dac4628c4b0d561abc0d086b68ed7161426286df0ebb1b6c2d286d68ea31f1c3e585a50f9d085602e850484271dac3ae41b18362082e1998b7080bb084c10a848d1402084c10a84910416017422987508fb7266c352475189220cdc21780df036e1cf61998b968b8f0d641f0806e88a700cc00f84a2842b084c19b820b085e16142e387f308a6085c10a84950e7a033422b83df0f7d114e19b820b085e171c3f9833311961d443c2880708a61efc0cc83588ea300cc00f81688b8f0dec1b485c7038a12a22e3c213092a0ccc019801f1b2605a41ac89330f0a1ef421d87c6842707c410583e9066e10bc1bd83690426129425085c70ea21fdc21d843f101a1e143a04751887225ec22087850ff5171e1bd836903e2082c1f48213094a128419b842f10061fcc4bd844d0f0a201a109c37b06d216141058213094e063c02e833508c6171c2c2820b04261d442efc033003e177a3a8c37b06d216141058213094e15b419b842f13d21d444e588090fb6110440e47db8b561f6c3c9820d03421da2404c8070b56202a3edc5ab13011d462c2820b042627a41bd8369094e15b419b842f101a200c40a878f0b5a1e9c0d08767041a1cb2109c337085e0ccc4a7849b0a76204c109897b101a200c396c4490e81082e10584fb0472181414681c501a518161bd83690f421c2429d84a08a2f095428b870884170dc41bd84fb00ba0da4302842b099a13243968445088210e43fd820b0e851cb61b884fb0c0a10ac02e837b099213341b4880d087611243fb87410417082c2e388108c0b01741b8837b09f6181439685c70cc51cb61b48c888c0b161402e89b106e20dec27d8369066e200c37284330cee133c3fb88fd0b8f159c3dc405d80ba063e1998a02819b) (ReplayFast.packedGroup 6 0x53401883d5029e0de40a481090512155401383cf01aa09b40b882dd0d6e08e4018801f017a0de408480bb0e321b9c382877301f202cc47540bb845600c400f80bd06f204240b980bb02ea100437687210fa609d406481850602037a0bac92f01f21a820b9c22b0e1a1bfc370870f060209d4064894101bf154c61140dd829a00c400f814f017a0de40a4810906be036a069c0710d761b5c06680db02220de40188149029e042435086df0d32037406986b681bb0c342c285b10da608ac2b282b906020a64312825312ca341426286cf02ee1aba06dc14d0d39034e18682dc819b16143ae85990b0a034c06683d501b605cc06f878300ba0f3c1ef83e30fde1f2c37d833b04ea1ff46c580dd0e8d05ce1ea823102e5037e2c285a7019a0f5406d805d0efa0f3c1ef83e30fd61f0c37980df04ea362c3a080dd80be037206dc7e30b4e1f72066c3df0162036c06687ca81b70314069859901b60f540b983e301621de41ef83d50faa1bc413a87bd00ba0f3c3f4835301b9036e1ef80db02ea0f5419b84570e6a1b9421e87d882eb0f543db40db8ac6153c06d41738aaa0dec1bc801f00620f8c29f87c50aee0b4c0a680bd0509036e02e833b0a620f8c11c83cf0dd61dc43dd83a30452106469d823e81a701c402e85850f5e169c1ea87a70f3602c41ef879f06761e5a038c05d0b0a01c42cc85a903a2273c1ef83d501621f2c3f1833b0ff901c603886da819b1ff402e834d06761f8c29e8561051901c6038860500ba0f5406680d307be02dc18b84c50b45034e06685850b6a017406f8448819b16142da8337066a362c29d861f07c602c44e787dd0e821bcc40183cf189614cc13b855102ea1fac3c780cb04560be4156865d0c320dfc11c877c80e318142c2805d00e20f5406680d3139e0f7c05880b681a716142da805d06f60dc413f83df01a6187c05884cc81a7034c3e187330f7a12f435940d381be12f4069833b0e72112c3f940d388a61f62066c05d1b160f7c05b80d30a22158205bc7cf10020cec3f340b1816e177a038c60500ba0cdc05883df00e206bc2ef88cb07aa033411c86e507c6036c23e85f10ebe1c7c3df87710dd615440bb82710192165a06dc7d50ec61c8c3f987790de20bec2a88177045209c468380c9184503360588071035e18142ef83df00ba007c01383e304720f5403a80cd04a21f3c399842b0d6503363ea87230de210bc3bc40b18c0a16142da8337066a273c3b3872507aa0f3c17d87dd0fd6154c05887f71b1614ec3a083e3189609dc0b981f70de61e3c11582ad05fa0c7a058c5850b6a017419d844880e302c4302805d0066007c013803107be01c4381870b016e1b2419d83d50e1902de248866a80e318141ef801f004e052c038805d04a21b02058c0b10222007c01880b7019a08e419040cd816e02bc16285850b660c6c19b83351026074421580cd0aa20ef41eb83c918961bdc3f6879304f2032c11582f901b617bc11e865d0cde05dc3948213098a063a069c319181d02de088801f00621d82058c5850b6602c406980b70fc2100458c40b78b0a16cc05b83c90f020f5c3f686f701960b2a06fc7f706761f72069c0b107aa2c64088840102321f9c39e8af2816302c411c8604816f0ccc19a854b078102c62c280b107aa0f8c05d40b18b660c6c3c080b1016e034c1eb87e081771f343b980b10dd901762c2833300ba172406f80bb05b20f741b48bb507ca20842be8b0f07aa1cb21f2c58506d218d419985c907ba0b642d4878307ca1bec0588b0a87cb0f8c06f436981be14e41ee85c9022201741bd836906660dc42c9858d0fca0d121eec2d90ea1030e29c85170a5102ee2e48111003e0b6401880df01760f7406187428177172408882d9003e00c405d874a85b308e406fc6d707ca163c06f85e505b208c42a2852881bf0f942c285b30b1e00c42e4811106f2153408680df00ba204c21580cd08761ff42a484c087cb163c01885c902220de42a6810d01be01742c2833706660f9440987af0c7a2ed4215857b0afa0334300871b0632303c2888429081d0f9606f87ab0b1e01742c2874f0a5215043cf845508760f922f2c7590ea1163e01885c902220de42a6810d0666163c3a883448b1f161406f858f0f561ecc2d287af0eb21cc22c7c58503a200c42e4811106f2153408683330b1e179412383448bcb044419983350cee150c22f83c08b1f01742c9454d8b92044406f805d0b0a007c0188435139617940e8856d0b1e153406182d90dd220322f2c58501be10d44e5805d0f561e9c3d985a50f5e15b42c787910bc918063c480f90532189c300891c8e7b0de4018873c83a307442d985ad10411cc601885c902220de402e858f021a1cc23acc05d048e164a3abc5570ace03143e247518b92044422f474f8666031450587a709de0fa216cc58506660cd42d682d90a860f0216cc5c905b21cb43a5c5c902221d0e1bc80310e621cf621a810c85b31724199834500ba0ccc58985930b9204441bc8031021a0a6c16c81bb18321d6a398c33306891cb63f380b70f0d163e2a2856d05ae163a33bc111003e00c406186768dd301742c985c9022200cc00f80310b1a1e442a280c30cee0b640b64677866604441bc8031021a0d122a4c33706661522335c33706661f2231ac0df0d7517963cf83370066007c0b586e50876))))) (q (q (q (ReplayFast.packedGroup 6 0xf721f7c12101a10f961a7869e87c700fc1a789c5076313dc1d843e18e6e132a1eec3eb0a11033e067851a815700fc0d4403595f202ac01a40df81be0212049c1c901250f2624f83c584f21dda06fc0df0ba90f0e07583bc8783044c08b8af4877f00f44e642b192660ac21dec1c9057200bc4c243b7807207da10bc413042d09fe13f81ac85fb03ac17e439b836632c42ee86170b86081422a843f08c224221c1c33d18f613f21bfc9d709990dee1a48570843309e410c859086f307141cd437190fa116c457416b82d6104c18342738336056c139436986b2217a1b2c84f109a1134428434b8076339c1a0434984c61cdc3a9433d88de0724468430181d60c02119ca5f0242299a094c07d014a07c4119804d0386091c09486dd0846342a19dca6f023223a219bc1c30a8d0ae6123812b1a5903ee0df85d70102001430486b10fe2345415c80fa844f06cc113433581de0c02094c12918b602e2054c4fd077e0edc2398385084e02a2190c1ad0a320c82199c12b0bce091c0738966864306b41ca82890a3a23d41fd431f836e326218cc8d708aa249218bc34707a613f2185c1c509f611bc06681990a1e146469889a90b220b42180c3bb12d90bf6123812b1a5a02fc01783af067a179a14ec127053a042a17dc01b1a8d0be6238841485cb11b444440bb8176196a16ec3850ff10b6e1dd804b18ad084e0d9821285b3071c68e42d38bc20222165c2bf10e9083e68f820e839f36540e7429789f20e7a0d8c121052d019e691864f00ce100c20b81b083eb324c326869b0bc207d40454269837e09a2162c3eb0ce23592161c963160908f611e8c92856f201437742b186b2212a0bfc1c91ae902f6012805502fe059203bc1110179011e1ab804700ed0a8627b803f069e0b6a060c4ed01a101de1dd80ef0db201dc4db8161018102a60e488770951007e00f80a88533007c244428d803e31da139c01f04e501a600f80688513007c4864153803e054a13fc01f0c8d09e600f856884ef007c25d4275803e3022138c01f070500d600f8034839f19346b2412386ae0d1a07dc6090d621fc407d8c6d19c634541ff81cf024509a627882da84b701146b7802501de01ba12ac0ab08c5094e6a5824f8c9e06ae2eb8609035508fe20984d2847b19a4326423b89a21604338423180220d92115c34d069105be090816e843314541fd42178bce05ec6b7420b8bae193c292417b82f61cda0fbc1330722046466941ed98aa19320f4cd6706b634820d8c3af1ac506161a78d4e830711ac5bb417d8b5216b445b417196fa0d4453d40db9a06318c1fc82a08187221c41a82b110f102ee00f817d030600d205bc3551ab902c644188a88083010446c4071807a044c0424027857e009a02ecc8516e100ce01d893c806305e4266402d849e0d4454d40278a6a08ec3488586803f00b4013801f0d8a00b406280710a8614a401989510b09009e1ea80b0803f0ebc02e801f004e0f8c01880ba804f007c01383cf018600c41d7803300ba161436580b7067616b43e340c380e20cd42b387d0806300cc2c2878b005a01c42a08030804f007c1d7802d01620f9a00fc3df07c201c400f80270a821b2a013c033005a161403883370666009c2d688e30ff5009e01680c500e214a40618800803f0cdc199801f004e0d6403786e513921b3a061c02d00e20cdc472402d8b0a00b403886bb0da6036c2db80c30dad036e2c2802d0d761b4c2d786de806700b435d40318eae1b7a016c03302e200b4140832f006601c40168281030a1b7c38e817101b61a741bc833504ca0c2c29b86a1078e07b4363402d80e200b4362854301b600c20b8c071005a1b142a180db05c200c6199801f066a00c437e83c0806700b43628033036207c402e834b00e20ccc19a80270a860f0429483d3078609443e7403381b601c41998033003e0cd410b821902e2150c1e0845f05c21ed20d8c5990b0a07a42d5832b0b0a00b40388333066a009c0d881f70416150c1e0821187a60f0a0fbc17300e106c600f80db005a01c41bc803103ee1f8438683e3036202f4086835e83ef01741ea83d304a21f1a0f4c05d005a01c41998335004e1f742a183c107a60f0c12887c282e300b436240db8222036a016c07103d205c40168187075e07dc36980b1097a129a0fbc07103d20c342b38557005a061c19b833509aa07dc29385410a7208420fbc05d00e209541a581f103fe0cbc17286aa83d3161403886df03ee1b4c2d581e883ef01c419b833303ee150447141f7875e02c436b802d08aa1b2a058c05d01620f7c05d41e982e61b5a016c0710d4a00b40b886df03d21b4c03885850b56107a0f4c2190a0900b63528071066e00b406286e503d207dc29441e9918a07a437a402d805a157460c8070842706dc5b741f780e215142a08033003e1cbc172816c805b0dec00f802d004e0dc401884cf0cb613220f6c40d083907460e981d7159501c603886da831f096c1344185861a0f120bbc2c3056d03562d780d482eb00fc1a041738a7216520b8c30d03d901c62bc807082a708c4407411b86aa054a06fc5f90235037601e899481ab1354495400f822e003a069c38f07dd01ce1a78bd68087010c03940cd93ee1a2a05dc6cb0d820cec3624071817601c435d40bb81a60f5406e80cd0176148433640cd819a1b7a05dc323054e) (ReplayFast.packedGroup 6 0x11bc0b686f5047d09be237862b100a02ec27f84d283e72f845dc8be7026e0ab41f5895506662c820afc46f09520e140478239083e05b429e841315da134c0f3830f02ee01b45cb8b9f17420fec583409b970e06cc0144019830211bc2108427084a00640d781c9093a12440af802901360e54144895b0cc5026e20b82b3059213d418e8891109e165421c873706e100660138045003201ec1ca8053013230ec42280970136155c60a827300dd026e013801901360c8200cc027030211642ab843503e60c5418683ff04de079c68082770032058417a872e87ff011412c81930483053c63341f3882e109c2128435048211bc23a844f1a020ffc15984c503fe06dc164806d02c207cc22f444f88420114227826f03261bba22cc181084a109c013846f01360ffc1598459094d0bd60a682f4894f06cc251c86510ce16944344459808a362c38480f7894603dc65f426f8e6e09ba227c0570cc209ba1b3c52707560e9c1f3426f88de0d9c247837e848308e438485950522090413782fe887f13fc26543ff97b22ee41ff8ae08803198c265839503cd0ace5be8b7107fe2b22156c84305590a065f08bb919962c82137c9f9172d08de39d8a02826f257c5ec409b88de0d9c247866280532f645dc8be708022e1a013c027062e0d62013c02904de0604013809b061a19b428f813703921a5c21c844e826f0b2c1b684bd0e21026e013802904de0b2c0c08137046e11bc047809b050e0a040b3409b813605e422c82b2826f115c5ec8aa1170e236c570402780520b2c23a813700520b2c0c08027046f06bc0e484570559009e0c082cb04de0d1c11b802908de023c0138283113e11541584283850605e21e3cb9d17422e5c2008b6e855b2f645f08be7174e0ec425d424d878e261a014c02906b208a61ec84fc805308e413782cb03020d1c21f8435098206bc0e4802904520e5404c86c319b230ec0e682ad049908a643a82ad045227cc5668b9d173e2e845cb8b6f03ea2a0221fc34704de0b2c0c084cd0b2a144c25381c9188210e42198899056210fc44d44a788de023c25344cd8472009e1658475114221d4451888f0ac616a401344c18472107c0b385110e7e303a25dc12107123262126cb9d16de093454044a78472107c0b3855f02f108de49b891f046e16a449c42cb869a0d1c499426f882e109c11b826f12660d64165848f094e1af422b831504ed115e22b88a0894f09bc213893306b211d42538137886a04da253c417084e08dc137817c84830904178423797b22a845dc823717cd11765018a1504922882165c181084e0d64499826f05950bfe178817704f50b2e450889f113a16c45ec84f7170d09be22e8491084a1c2413785950472109c4998359082e11d416588a1111e21d415382f10a6a10d417f88a288bb10942ca8239084e24cc1ac841708ba0724165c8a1111e0b2c13d445d884a165411c84271266105c23782d10cc610d414884ba830311bc27d81c505a234c4066818085932e745d08b97007e27e46a8418187ea071427d82d108de0db43318349084a24cc1ac8435082e129c22e832b05920584020818d0302087a164c2c904f511764998359082e1174112816109770bc413d44a78b2a362c112445d82ee23340b0845d043a06040204291847216540bb427b973a2e845cb8249807e354209bc881111e228413d889e821301140e4862900fa049c084824902b204d40a9829b0276042a084c127008a0724314816d05ee0bbc017858b0536042409b886a840308045c340f18336090419480f1052111c623884a70b6a16dc45b44a7912616c444a4489850e05e20fec78506c907ce0fe81f310d9117e22f885088fb1c1c1894473978e23bc58a441f847215840b341ff883e21920fdc93102262bea0bcc73f031e067c606817909a507e60fd81f903e607fc437431388560d14498892f19962bea067c32b05e20c4c2b9832b019d0aae1558920855323fc47882a911f1006635380190d4607cc356442b8856112a00dc01b0fbd00c639f828700610d961b284730b6e16bc45c444988922e72239c8b10b5a22d2238c8b3116216cc448445f88be214a20fc85d0b66219a1e2c49509260f140b342bb8576107a1b5c89d06d62262230c12116e9117e423827b109105f645d817d12ea224a22dc85310aa214222bc89f0b4a228a15dc2bb055e34ca15dc871057621fa229c89d0b5e228a1b2c891112616ac44b42bf8e7e02c61b280b108b6114445540ab96c602ac5e142b381320242155c2bb0556243a156c2b311160ab415f8870889b27f45ce4031831e067c6068030885f0484217444b97ea2cac6658bc28893048408e8b22821304d4084443d893200dc3dc827900560592217c11716d110a646088c908b6231a0bbc42911da05dc48982af123110ae6668bcd178e2c5411ac38911dd03564938235125203542d8892c88530c6c48888ec8593217c43a82c9055e228431688808847233c46a82bb11a510661a78a788697014447b834b025e106220fc85910b60aa442e411b8076046a20cc41719ee318a0fac38d00a200e41a883431a9a07d467a82d38c9a0b4c6bd429f853e2642207c05106a200e45578a75158102de14f80b6881b048458344038266288a200c389054100260048cd287ff00fc1c6834f07620f8c3ff897e87f70fac4aa43dd823e)) (q (ReplayFast.packedGroup 6 0x13ec00d84750da2006423783590082323c0138559041a2742020c4fb003611d43688019032e3064020817b041a132a020c4fb08ea1b4400c801b06b207140b9804103b6087a031c1c90791014e37285130a3e1642014c25d04d6067a013c93502cd006e18b84750da20064034801b035e072424a8029078e07fc27a831d1121006e03484750da2006402980270136006c109806308ea1b4401540638f0a0b2c1ac873f120a23fc60c85ad120d006e013801b08ea1b4400c802b8056124c190402b872a11d4368846f1a6206b200dc4750da200642c4858b00d2009c1ca80530f0a006c2378359031e1cfc60c8179050609741458d0b0056124c1448c3b0c6210541b3402b86b211d436880190b161e1423784c90dca085c291824c804f01a4013821300520f1c0ff831d10b9009e23a86d10032009c237805302b20b5c175824700d202b424980630326066c02284d5003607cc079814500560e1c1b984bf082a03c41a680cd056e0422078c9b7021a03360be81b3019a20b2015c0f304e205441e88c1b051a134c60686e50276240a013c4750da200642c4858b08de014c03480ad0926018c022801b1a1605b4017802b066603cc0138373003a0d341e683d3056e0a82066c3451a82044c2eb8103162d009e23784750da200640298069015a124c03180f300360ccc0f9804502da104c0ab802b0b12162c26a87850cce09c42938109074e0eac0be83e7069a009c0d9886508762182031c785030e0b2c1ac873f1832227c44788a30b5a2f645dc8aa115c22e1c01d8062815b01a4029801b08ea1b4400c846f191e02b40228193017603342a285910a3e159c21984c8819b014c23a86d10032006c03480ad0f0a162426381f301e60d9460d81508177323c237816d08260dfa056c78505960d641b5406980a606641ac82cb003611d436880190f0a13ec1b54053862e11d4368801900a6125400d815f05960d64159884a80a701a40294093808a08e43d08cd9051e01ba034c01b09fa0d1c1ec80b080a7006c23a86d108de024c02983951a6206b41ac88d880a7024c034801b00a6029c0d781c900520f1c0ff84f5063a0c6449140a7808a11bc64784a50c5620141b7815501760dfa049c069003611d4368801904721e8429c816705f6336412c8257012606bc24f8c1900520514053839504f21642053c1e7099602ec022805280d3006c23784fb07ea071464781671a6208e410e80cd03b60d64020401b81e2058423a86d10032006c24d8425084e105c2c882c90ada0aea00dc4750da20064246849905ea006c15580f102b6109c20b846f0b12060411b834906ee092c053806901c60ae413740a788ea1b4420b84270302118c05680a704df009c140424b88ea1b4400c848d01e2109c00d81610f0a126c09b8365086a0bbc088824b09ea19ea125cb7d076209ca11bc48d08de306401a83770cc50606501873b08b900d601a846281e311bc23a86d10032123400d82a90556126417a8181069a03cc078848d0936109c20b827b055a084c0ff84f5120103c624d8425084e108420b84750da21624078819d050211740138127026a02b46b880e3021a09b416b8d6c804f009c13b8345022600fc27a83a1162d060623784750da20064246801b05520abc0c0846f08ea1b4400c849b006e123400d82a90556109442b804104b209bc125418188de11d43688019091a006c15482af08ea1b4400c848d00360aac2378037055203c4213896b046e0602155c4750da20064246849905ea006c155873f02f630643c684ca855711bc23a86d10032123400d82a905550bd6237839505120dec33142ab884e123415542af84c60102155c359059625aa154c7a10c3e096412b8c190801006e23a86d10032123424d8d69003611d436880190f0a05ec21382cb06b211d43688019091a077e44e889f0882226a00dc42705960d6423a86d10032123424d841708de08740ef81db18321cdc020866304720dcc1bb801b0c5a0b2415484230556111448d82af1229006e23a86d1003200dc24d823902ca009400d842706b2123442b84250b120f541e782a085bf2cfc08c8b9e856f280c50d834313690ace44c81670472115444f42a18dba0eb2137c0e71a51065e131830d06120f820c0c0f31a51014e16583591132065c4254035808a066c0ad803510d5009e0138ccd175e2ec458587c11491009e6668b708033009c0298019072a11bc0d68321092e34c200cc053039206bc00c802703020b74047c029011e07fc18e806d0b0222540a68121107101b65e8806d176108264708b7e83ff2df45b8888507c9023e0478b6e82a704845d8408f972e2e74036c7c10541014e00c8027030211bc254836d011e0e1426a806d00a630ec0e68631035a280c4f28a1514421cec01f839b1aa101b600c846f09520e141b680270302054c25e843500da19b4288841f061a0c6c2ab836d09aa0f6c0af81870e5e21ac199840b05ea0b7c0be883104120d120bec27704e501b6036823906da13540f981ff04260bcc08881b304e5057e02282b682a711bc2548385011e05541c0804502be09bc11f81590cce08e41c081f30946084c191833305be054c46181b304ed057e23784a9070a055402281f302fa03cc0af427782262bf2036c17700da2e5c5ce8acd04260f8a139cb7d16e2221401f80d0847f) (q (ReplayFast.packedGroup 6 0x209c064852e819b07ac22580bb10de05a40e880da80bf07ac02f808f170d017e0f5865906ca0ec43c287a110de213c0fc80f502d20334413803f12fe017c20c40f1824e042a067c039007e2a2a055c0cf0b960d6c05540cf807200fc53f84af04762a4a055c25f0b9603441f684e116d5028e1ac844280cb248449f85ad128500de18b806501f2071400f8019015600dc4ee8027015605cc1968999038a0064383810f014626bc056c86f10c6068444340a382ce0c1c2a280fc806f006401b87b90a32028c192832d019d02ae5d381c5003235a40788707004e043c0518cf7015602b40c3812d1a56193c32685d702ae04141d2842f0fad04164ec87d6815b059c0568108815715b4151862d0eee0c440b38c63030e27640968d2b0c9e19342eb87d702ad028e0138707174e105c3dc80ab0ada15ac1d2842f0145019607c81c5065635a4383801f003203c40138105021e04340c3812d071634ac326865102ae174403280d7077a11cc01f8d2f15d22b0c11a8ae6825b2bac5e78ab9007e35ea086ccf70b1205fc0b3862b05ae131c08681fb0851043e26e8c0315d630045e78ab9021e00fc1c4823508061144599834b16d904162c480370209009e5fe8ae3004e2f0a082c417038a0cac6b4810f09ba34ac32686510ba2055c0ac812b048e064408282cf025905661c58473007e1a020abcab3152a256455b412d843a05941878c7c821f300c1248bce81f3071400c801f0cb2043c4cc832b02e604b467b80f902a904b600f810f02e60cac4cc81c5003219643dc856b025a05560a681490216113409bc837106a16ac41d412d8656266432c80f9829a052408584f310c622d441a8841110e0ad420e80f90b362d12087c1c50032007c32c80f106c9042610e8437060d041612381911a5a02fc52382a50752099c231410381d60672078c78504fa1e8206dcbf3155229dc59440cd86b604144aa84aa811f023c06681d310dd03561828bf8819b1394047ca2518062bac6008bcf14a207d455c402783aa2aaa00fc317003e009c109808e804f00640138965038a0db421285950199033e0cc8240819b07141b68427082e03345ec8bb917ce04dc12440cd803207141b68411084e03340cc80ce819b0b2c1ac845680eb0d640c64027803e006401381c500ea03342138385068e12841a6856f01aa0ab2066c1c5035e023a03ac1c5035e01d205dc4db09ea2e32054c04519b21bba03ac0bb011d009e00f836d084e009c066836d084e35a41ac8933004e00642088417031a05840b180750b3e0bfa03ac36d082e03545d380a9015605dc0758a471889009e1b684250032362c384825904ae03d406d836d1b1608e4013804502ca00941ef807481b707bc10e40cf86e2116a05dc229068d02ae4ec842a81530db420b837d00322e9c3838177057a0c442158c63014602ac5fe81d715c5028e6668ad5179a08f45a7401f803e07241b68427082e060200fc1c906da109c054802701760c8c0a780cf10d6028c00f809a8147028c15c401f81760c8c0e480a9004e033c435804506da056c00f84250b2a00644b2814d0056230a067c0bb0652072405480270646053c0228c6681770724054836d084a109c00c80bb0ac20584178859f01aa026a05dc1c901520db421284270176095c38480cd88e2026a05dc1c90152009c1b68427082e00642d180bb01aa03cc0ce8280817707240548027008a0db421287091b120094377402786da00642088425084e24cc1ac80271142227405d888f0b2a077a05dc5b5040102a60e4836d003210442128427082e17141958d6912660d6405485a3017615840b080d505ee049c18940bb831a0cac4f689ab0e1102a6195836d082e095c38480a9043a058406782f101aa0a6c23e40a984ae0994195830f0bea0bcc06a812708f900ae01581131631029e2f9823280f3049406d406d90e602a2034c42105f1018601c806080a7136435a404188a6223a018c3d51a9100be14282fb005e04340a3810e805f0d7c0968188805704640898af2803b048416f401b87d600fc09085ca8033006c23a86d1003200741c283f5005601ec1ca827907061254190802e805700741fa8427003611d436880190056125416e802f884e013440b871d02ce05b41438029031e1cfc321402b87ea0e0c19e851f0ace10e4219843e804f0b2c1b4401d88ea1b4400c801d005611d43688019003a009c00d8379072a01ec0b9846f06b200bc2498289062a122424a816705c20f12017c03111b1009e246849905e9007623a86d10032006c0138041008a01a4053819300a6125400e8213078e07fc0a6806d024220b200ec4750da2006400d80270082011403480a70326014c24a84d50b120b9c17082d50cda05b411f802f070e0dcc086801d00f2033200ec0f30039014e14380bb039226bc34b830d00a6132a05dc46f0176323c1708559065d029e03484750da2006400d8027008201140538495100a02f60a7806e814f01140b980a7039210e4183816b086602b628f877680d311d436880190036009c0208417091a065c0c08069050e08dc2c4832e80d311d43688019091a006c0cb8c19004e105c0c0849b008201140a783ff00de1cdc05e84ca808305cc23a86d105960d6444f8041113211541588287031e1cfc60688de80830d6424681df02f625aa013c30b038a) (ReplayFast.packedGroup 6 0x3e00a80350032003c00d8bbd17f22fbc01f8027174204840168b8b063a06f42718085006e1772016cba10272321401681b706ea2c94075805e804f2fbc00c8bf9147228dc09c8027171606cc0178aa511ea0dcc65580f1164a0a4c62c8c1d1a1100be0d9801919222fe2013c13906560b6402d8d7f07e5006e01a80151766006c5d08bdb007e1604090802709f20fbc014c35b0b95009e01f802709c20e2c1f7402780322e5464281b7156a1fd4020401b806a00540078bb30052006c0328b8e803700545d98065004e0e2c00784f3003500a6093847500d604e400c8c85038e0cac16c805b0b420fcc0ee80291312039200dc47500d6005400d8d670c7e2c0a007c015006a00bc5de8bef16ba08b45f78031174200640078bf880632fbc198803f00322fe408c8031171606cc23680850baa1fd42df4031947228dc031402f802a00d400c802f1742107401881bd0106175c327818517960a5a018c41d174200c403a84e1071600fc19881b708da02141b085d50b7e01ec5c78c85155901ee00784af190a2cf203acbff16d616040db8602806310745d08b77178a32142c080aa805f005400c802f09f200c4032c03f1962175c327818480632f2c5e28b491ace0464588812b106900be013846d004e0e2c279847500d6005400d8b8f16ee268c59e401b803600d2013c4f308ea01ac00a803500322e5400dcc85004d005600d801509c600ba00ac01516fa00d400d8015175e32140678031173a0cc42028bd0806300d400d8c850062166c00c82d91b220d6449989428063136c00d402f88da074c0d58678802b005400d838f049e0a5a013c03500320cac16c80631b221554165835900c9005601880270032006c2cd838f09c201ec0178b6f002a06bc1828b7e802b005400d80350032023c2d1859f12ca167432c8d9104c604fc288851f06da05dc21880950522058403a408f866213842cd8093008a023c4bc80f3069a0f7c1e983cd117e23741cc8957128a252406c894712a6193429683a30bee10b4069850c812729f40d88c290ca605c467c402f803613842cd8019038a00ba048c5a31b2204fc04a407b80720e7c068864f0caa175c3228081035e00bc5b782cd058216ea018c027003200d400d859b071e1384018807b00ba29e203dc38f190a071453f8a8d08da06dc1f581b10eaa337a018c039073e034432785d7010206bc017846116dd00be45a89651b220882013c027007e006c23a806b006a0064017803100f632041e1407b866201ec047897916020d3467c82c30c9901ee03d8a5c811f25e41a68d5f16fd01ee1fd8a7c806332144be8062805f072401f84e1071e166c1a8839912fe193c32a8651082e18cc33e86450ba20db4647860b0af230ec0e6802e804f072400d84e108ea01ac1c7859b006a0064013805d14f225dc03140278072034408885a11169006e00d807b00622e7400c8bc1037a009a018c07b00322f0400d8bf307d600645f9803112aa2ca40958835023203ac33f8b60806300640f8803080f7006400d838909f22edc03cc03f1055006e00c83e900362e3403c8b9d00322f040db802680f3006401a8a4300c70b640ee81d9038e0cac112807b064e02840488059191e0b4413a858904a901061a8869e803700d4020801a80bf049403c81508037006402f806317262dbc2c0801a80c732141c4806315622a1c2e6830480c70d4434f81b71749017e5bd8b9b038a06dc279886280530d440148364808300d400c8041170a00640e3832b05b208946c8834f1926193c3198175082e07f41b6404180322dec64283590596267201ac04100be00d40318131133e007a031c475042a007a02fc041003228fc00f404188ea01ac00f40378c2e081a01ac3e9003d00be26d85b90972111c21d8340804f03545f9401f803e00dc01380218246026a00fc0270082007c01b801900420ccc0178063006205741098862805f0ccc00c8145072e00ba010c041004e007c00c803502c2091c3bb86950ad600841cb8298806b006401b8031003e126c0208027006a0e5c12d843c805f00bc0738045148e017c245849f043209c202fc0e715da342c1084041804e007c02f8063006e00640188c3d004e007c02088b1115a10ec4544063803205141cb815f00c602a202fc037003200c4047803580be058400f8499004e010400c8659028a03cc1cb802f04f20a9c1738323006a156c4588879104e229c09b80cb0a5d023e00f849b004e011402f871d02ca009405e405f803e009c02080190cb20d92020c0410f0a024a020c0450936362c07b87a080630ec405d402f893209e43dc402987be0102013c037003e00bc01481c90936205c00c8659004e028c1b287850f4208e407a803080530c5c0178037003207ac00f8659004e017c0b980290786023a014c0190cb2017c4cc8173029a053c05680290f7215ac0aa4029884a10842c48247033a0ae405f80290752149a056c3b10159017e1b287850f4208e40fc825702062dbc31682ba805f00dc00c801f00be072424d83170cb2009c01780a382e6023e62080b0805f0d9429c87850b2215b42b5802e80bf0c5c01b8019003e196402f84170186009c1b2871d02ce0afc0c78287181a028a013c1eb170e023c01340c38a72107a02fc0cd00be05cc38e8999076205340a4814f018622c443c88351082)))) (q (q (ReplayFast.packedGroup 6 0x6ec23384d9054e046402980070e9a1c0438a8147029615f438b852b0dc5014e23384d907da2574115805280c7019c08c83ed12fa0b2c03184fd09aa0ebc31c40679502004608c83ed0021017e02f897d00b5017e54f8a810242017c54e8067000e23ec54d405f9502048454f81b70106175c32782cb19f5000e03d809f14ae29bc00c8a9d15360e3409983030006017a04fc07b00322a7452b84e9071a006454e8d67073e298c393864e80f72a7c04f807b14ad027e232809f102e298a04fc11f0c3a0d341a3407b896a2a72008c46d036e0a5400889968007000c32f80a880bf359432785d700f500362f081d7001a08ba025c0610096017a048c0a500e9012e048804a80b70cac09c83f300b60394258802301c502464e380910a4a193c2eb87d71a26048458388171745024604880b700720e2c26e881700560342048c32b07e603ac1eb84fd0179012e025803900ce024456685250c9e0c042eb8d131579024601c806709b2119c1c5809106020d542928d7b0ba6193c32a864d0bae19f42f08d13096626cc044409193e627c404f404b8122012c1058d13163502f60678b1c8097012c07583bb18ae205c05bcb57053e1492048c0390716024405e80c109ba02da060c4ad038e013427e8347059623741e583d9046a251c5908abd1366031a05ec38b0f2a2c72048c039009603ac1dd8c57102e2b7402881f716ad017e0308091016202f45f2803907120fac02f8ba5038603045ac81191322097c06885d508f611dc35440c1838628ac094812701a62c7a05ecbe909fa205c1d78b1f1b3e2f92058c68702721a4c02781e1017a00e41aa84e901622f9c0608b54816300e41c48d770162061c3a240bd8d0e04e400c8be3149e2d5a048c061017a02445128a29018e2fb2048c09100720064028835517c607dc11a8cf516ae2c7406b82da818f0d5401c838d09e6353c67a88ef05a502f605e808e81830464014405f8382017a05fc1c313a900a62be8029018102f60dd87c11421027e01c8051071a0d544ed84e91aee174c327864d0bae17846898088811f2b7c00c8adc80c30184544808f07162e5c49981530179023e5db801907661e742ee867500322ed45cb858309d2311a033c4d91349018603383e9011e070c2e2832b0af20644149863f00c22954536838d0232027c548801915262a5423681ed09a1027e23481bb19ae13a4002871280c30184292864f0c9a175c2f08991013d01860e1832b03220a4c2e28579025602bc0308019066e061c01c8355017e173c6bd811909d22d2a05fc03915a206ec2748799142101865078a0d15a62d341c68355023226442ea85e118aa01840d181a4811f023c236893306b21afc26e81cf1765023e50181c3011d019e1f480d500ce031c58540678386019c501808f99d62eda033c067065603340478a9114da06ec1f68d3c811f023c05f8a4d15a102fe68985d70c9e17642e885d50bc2014405f40d587d2019c0e18127176a2c2c069c1bb023e20b2067c20b1a2503365898abb14c202460dd838d1421023e1c68ace80cf023c1c580670122047c55d8a6101971a1432b852481230244063cd130bae193c2688525152902fe0d281cd06aa35cc3ba84d5030e27b204fca6d0d0a2b12048cabb1b1a2982033ca0300c61354033408f80322eda03ccd6715f901b6395836300bd019e6b38b0a8043008402ac5070032141201ecbdf00da07a458f4037837a00f408e8c34804300dc0918037001e008201bc0371706008402a803700f213e43bd8add17ba0e3414b8d670c9e2c742eb8335011d01565ea8037806e01e4010877b00aa13b45bf8ac9071a359c1cf8afd0c9e0cd42eb82090edd015601b807900ce00845c4857d0ef62b2c4f5835701e6278c02389bf161226dc57f805510d6047c04880e316722e2c67f8d1b013d02462be8593037622f448580c302ba02d448b406789ce008201bc079006e00840da83570ef613bc3e08067073e339456c4037804201e43bd8357008e2f440da803709de030c62c83af0bba358c33a8417090901e603c8b8300f22dc403c80bf0bd61b34564407981222ed404886cd017e008427c8add071a01e2048c0bf018e008427c80cb14062b3c13f8bb3012203b45db40cb805a02fa063c5c1017d030e08f857d18b203742ed8363081102fe2358bae806f00dc59240bd89ba0c7a004c329064609b2001c11901fe000c00440bb87da0fac5aa406d873e193c2eb8a2b17be361c0368ba48043008401840b781a2359c20640b1803a0342056c1b9046102ae632848280f711a403d8b2c806300c45c340a988f6101a051c4d7134902865b78b7f0412160c162409b9aa617543d8409580761402018c03117d5024e2c988b2811f361c5d1407b800e083a018c03117b206fc27883891a4619943278007007a175c07d808280eb04ac3a440658366360a02fc1211ad605ba01bcabf006b0e440d34031970200c403a803700632f8c5e9805f00622f4c02f8065037e13c454d8035031600e437c8395158209a40e6804f06b61eb46058caf060204bc5aa862f163501961aa8a9a80bf017c032807588d62f22032c05f006f00dc5e9405f97a62f8c016877b15b500de2e08bb2806b2a6c23f8be480632a6c46d8ada805f02dc344402d871a069a013c1b7018d006e68685d70c9e188a00ac3fd1971) (ReplayFast.packedGroup 6 0x43401a800700e2044c05280950206027a089c1bb1992012a038c06300da01840dd811300e2176c6148af100bd048e41a82ed1165041e18080da815715f40834081810217642e885dd0cea11a4055410d8032034c01a8a3501bb00bc02480dd0079042e2f4810e80cb00645da40358032042c01a810d151201945da410b810e042c05b411b8be20272021c043015b0f4c6d2401d803a02b2087c33118bd01960dd879d0bba185c5b8818b09d60192055c0ab188d00d601a80d2818706fc06140358c920434544810d153a043408780351535043e08689e714f5043608680b681bb11a40dd80dc821b0084043810b813a279c2f840c389de030a084c4ef0061031e2bf8583018d041e23481bb0e2504160958242817f04ac05f410380a20eda06ec4e701b900a6420883d040620fa000c39303ae239c0dd8005000200a207fc9fb01b5015e02b81ee801b0e4c006405b820e016a013c117004d03f660b860e81f70fe414e40038006113207cc003089103de00183c081e3000c2f640ed80062902075c00317f503a600189d281cf000c51e40e3800628ca06dc003173903660018a4281af000c51c40d580062a9a069c00317a903460018bf6819f000c59340cd80062fc2065c0031461031e0018bf48183000c5f740bd80062a9205dc003151502de0018bae8167000c5dd40b180062ef2054c0031785029e0018a06814b000c59240a180062ca204fc003164502560018a648123000c595408f800626e2045c00315fd02260018bc080f7000c5fc407980062fca03bc00317f901be0018b4680db000c57a406b80062d7a033c00316c1018e0018b5c80c3000c5ad405f80062d8a02ec00314e1014e0018b50809f000c5eb404b80062f4a024c003162d01060018a96807b000c5e8403b80062df201bc003142900be0018bd8805b000c551401595ae000e0018033005e00540168475011d00be0018037005e0d3c0018045005a00840798199038a01bc40284170c8205d2017c03d002b000c01b802f000601141c6802d003200545db8b85069e00fc0cc81c50dde26f4402402f805e00b400a8003004207140cc804508ea01ac577834d0dde13745018d35009e206c326894d043500be01f802d000600840e28199008a0e34577834d0dde137450e897e805b000c01686cd14d600ba016c02d002a2ed2016c9c3007600b401ec01500060174567402d805a005401e846b16e100f60018261071a260c0dd801509d2280c0018199008a0e34377804f10362bbc1a68d9b1932193408885e119aa355201dc003006f07c40104033990a0082017c02100050056001800793160082001c007005e2a2401783f7005e2a6400a8007000613c40df802f1ace01b45318301150100be0038003005e005600a8a9d0032005454f8007151211940194015800e000c00a84f70366263c3d440158032001c001801509fa0ebc3fa803709ee00f201bc0190fea0054003803380060d1c1a68226802b001c0018019176e0e2c27281f105961dac4a54007800e00540f8846a800f00640038a9f000e0064232801504a2089a00dc31d006d001e00381b3000e006c00c83510f3a175c3278c9317c9006e1a88252802b006c00a8007000600ec01f8019153e00cc3408a99023e105c1e18a628037006c00a8007000600ee4f38a9c803700540038003069e01240258019008200fc00c8053150e137400d803b0aea0444052813c80a70064090801a8097012401f8a990daa029c00c805300962a02029cab5134216f2025c331080a2a6a024c33b003200ca020ca83156227ec52c401b9a1a006c2eb8973156900ee053819500362682019c01b153d005653d8007800e000c01d8351002a2e3c1c48d4d0c9e18cc1a080490065005600380030672012c0298d4d00820052029c3890305010601d835106720cc40208d4d0c9e175c3198d0d06820ff431084791065012e001800700932e1c19c80190a0a003a019c41b1721007614a81b906b900564b0864e800f000c1a880070032027405880190ce62f72003c033000e000c024804b002a0d441a1803b163e2f946a88c93082e193c2eb83c31a1a1b5400e401580760e2c1a883310c46193c2eb86331a1a005419f404b97d20d4419c835909ba078a024cbdd17be00ec1a8833906b2188c3408651082e17440e2860b17c212c42d18d7d17b500ce001804b00a62b7c1a88a2506860e34028811b081e06bc01984f317d900ce1c6803b06a20e744bf89ad012a00cc3278417075e061c06b80890bae18ac4e08d0d009201da029cae5071a014408d8a4b144a014c2798c0080a70e3401d8351135a0254019808901661872025c00300760d44198838b0c46137432789ad0bae343400a80cb15b1001e33980038006001c54c402991e6022a003c007000600e400c8bdd17b60d5427481bb103d001e0018bb1000600e45ef83550f4a0c5c5ee4003800629ec001804b16e200e400c8b83000e2cdc08c8029170d001e00c8b83110a2e0400380a1012201e2025c00316e2000c5c2803900962e1451a838b00a5012e0258b3680a7137403c404b8416183a003c4ed0061000e030804b00060fa40038019153a25f4349868713fe008c097813907ee02ec53781bb015a18bc5408a6301d20ae2003c00307d2119454f805f14de000c1f480670656018c54e804d0386)) (q (ReplayFast.packedGroup 6 0x36c028831d105e01e4060859b12ca20ea003c01d000a033401d800b01b6001c0108079106a00ac060804d0b36167445a4007800a0074066800b01b6038c0658027005e0094015802d00120004003801e804b0014066803b0037008c41a400b854e047406385931071001600681af02220014060898d0bba19f40058017000a003406081af022226342ee867d0052002e008801900f2138c1724005800a0064008800b008e01ec27181d30392006c06d400b835e0034088898d0bb630a400281b10392036a002c0170016031417482ed006600940178111001a06bc008879d10f6176c614800519fe034406b80c3006a02d40728828806700cc014c02300170b8c00581110005009600581110042009401982e300050096010803f0222048c010803f0125000e001857905da048c41781890b6e171c41b400388e200441ef83d5005218441748003004900a66c584c2804b00440a3814b07be0f542618d8b114a009401480c901c221e2006c00d0081010e0228010800b00140214015802a0042028c00501f100ae002802a809b001c07d4049800a033a023c0050149007604f8005800a011c0058a35000600f40698053023200740834003800600c2002c817001a010400c8011009e24cc0024045801a010401c80450e25002e01b80b68007000c005404780062232022c003021100c600180308077000c49d400193fe000201bc00308d500d60f28000805f02640004027872a0002011c00300a900860018502802f000c0e54011800600ea003c1390001000e00080110d0e04bc349802306f200bc00180e901ae039c1f889e70376001c31780a701b601d404740038042070c0008003004206bc0f883e9002227fc1968687025e1a4c02c802303ca02640f0802f01b6088c26a80170222091407b4017800211a46428041007200bc04287150bba17542bf860d0bf2009c02f4003800200840d781f107d200444ff81e501320394343812f0d26005c0118379072a32140208039005e0344035868f019e041400180cd01be036a010c01103e20fa401a4007822e0a5400381008023013c008800100423214020803901a600f405180db06020372010c001190a01040698649016d004602587f5005e0114029802101b6004401e40218002011401b8c850596008401e80b712b20f7431b82fd009101160008c85059600bc02080d900ce01e403b804501b6008404483dd0c26015c050402183e20fa402385890041011e0f883e9038a013427e88dd00d20ed201acceb000100be000803500a200bc07c8c851266036c023805b016d011e04881b7008d016e02d81b7077d016e2ec863b193600f2028c001006a1b52017ca35006a03e40178001006a036c6428047006a03c2023c0410072021401e85810bb630a467f804a808b01e403d8581036e050a021c0cf01220294578809e807f139c26d80ea806b000401b805a806716042be8ba2805b000402c8141012d009641388250406208a010c3850392109c27e83b90951007e07a8150803b0a5400e40058366001200ec4690c360fb42ff401589de138c0328088801b00cc000400b89ea139c5c1400180020052003c5fd0bf618342ed84811a290006000800b003a001c050800d008e0222006c00b003a001c05080ef01b200840438199017e314402180730a16007a003c00b009200840038aef015a014a003c0210726075c00680ef0332001c05f80db0352004401f80b2803f027466681c514390036005804880030034000802d0072002c00f806d058e027a00fc00d000200b4012801f077636344b88002803f00e41c9801f0d1a0fc416385e9016611b4325401f80c200d4037400d81820004031802d007203f4012400180160004052800d01b600b401280b907760754058400d800203040168039004a048460b807e800300940058001013e28d405980ff001618fc04f4001805a00e4012800101b60484006807e80030004012802d0c7e002c009808a800300b402880250016021c0f883e9008a166c31f81d708da000425b80cf09aa007a022c00b012228d401a80a8805b002c04a80bd004a00b4099805d146a02ec4fd8070805b000406a846d03ae002c04a8393011a17a440b80bb021e00b201ac39308da042c3424025803a2f7c00e8045006a009400e8a25007201ec0768089058e019c1a98b31024201c631f80da80af0ebc4b84035804a007401c8051006a015c0fb807a80af007403c40458016028201ac067001628d458f400d801a1752005c03503ae00d400583930d06178c2eb8d130079002e0058041000e02da01ac01d009d009600e8a9e8017002c016834304a2002e010800b033231ac1a6803d022a014a005c19901e6002c195812702a204ec19c8035010e31ac1a6809d038e086c02b8c4e8017279c043811b015e03cc00581c5008a06646278025100a3304247832d1ad1002e057807d01e607c41f48339006a021c0e280450332313c46e8025100a01a4660842504ba0cb409a8d69090e0e5c13840058316002c00286068017074c26f818b040a181c30a800b0d71004e0d98039071e0fac65e8cb10026327200ec01901a6040c06d81c1021a000c04185dd0baa18342fc807100c6007406040718206036c04d803500e2040c02380db03820434030805d0b06014401c8080820701c4180803480e3) (q (ReplayFast.packedGroup 2 0xe06980110afa06fc23480428003001c002801b0012005c00380370022135401f84ef002a28ec07380010652000a003c007001200340088039023e012427780aa801300240e48050801307240d7800d131a176c6148019000e001400880db0b0206c441c8495106a138c03d4007800a004400380190392) (ReplayFast.packedGroup 1 0x6000400c8030800700f40068011009e004c02540018046000418b800e8003000c0668011037e00ec000802310c5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20447 : (runProg 6 (evenMask 217) (s20447,get4 s20447 0) p20447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h35 h38 h52 h72 h80 h82 h85 h99 h108 h112
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s20447 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1216,(R (R Z6534 u35 35) u99 99),Z1216,Z1216⟩,⟨Z2348,(R (R Z7842 u110 110) u128 128),Z2348,Z2348⟩,Z3456⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R Z4839 u8 8) u72 72),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1421 91),(R (R Z6830 u35 35) u99 99),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2777 u38 38),Z3840⟩,⟨⟨(R Z642 u5 5),Z5460,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1565 27),(R Z7232 u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2908 u104 104) u116 116),Z4131⟩,⟨⟨(R u91 Z980 91),(R Z5998 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1903 101),(R (R (R Z7655 u35 35) u99 99) u111 111),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3174,Z4460⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1251 u72 72),(R (R (R Z6584 u35 35) u99 99) u111 111),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u82 Z2574 82),Z3575⟩,⟨⟨Z429,(R (R Z4866 u8 8) u72 72),Z429,Z429⟩,⟨(R Z1495 u85 85),(R (R (R Z6855 u35 35) u99 99) u128 128),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2800,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨(R u6 Z691 6),Z5713,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R Z1629 u16 16),(R (R (R Z7264 u35 35) u99 99) u128 128),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u121 Z2941 121),Z4220⟩,⟨⟨(R u21 Z1044 21),(R Z6145 u110 110),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z7700 u35 35) u99 99) u111 111),(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,(R (R Z3260 u111 111) u128 128),Z4534⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4780 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1344 82),(R Z6623 u104 104),(R u82 Z1344 82),(R u82 Z1344 82)⟩,(R u52 Z2652 52),Z3661⟩,⟨⟨Z509,Z5082,Z509,Z509⟩,⟨Z1514,(R Z7047 u110 110),Z1514,Z1514⟩,Z2839,(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z761,Z5784,Z761,Z761⟩,⟨(R Z1735 u38 38),(R Z7347 u110 110),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2977 121),Z4300⟩,⟨⟨(R u6 Z1115 6),Z6227,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R Z2168 u110 110),(R Z7746 u104 104),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3322,Z4574⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4808 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1384 91),Z6754,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u52 Z2668 52),Z3743⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5403,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1539,(R (R (R Z7144 u35 35) u99 99) u128 128),Z1539,Z1539⟩,Z2867,Z4052⟩,⟨⟨(R u82 Z924 82),Z5906,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u37 Z1883 37),(R Z7375 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R (R Z3100 u116 116) u128 128),Z4386⟩,⟨⟨Z1184,Z6456,Z1184,Z1184⟩,⟨(R u112 (R u108 Z2267 108) 112),(R (R (R (R Z7786 u35 35) u99 99) u110 110) u128 128),(R u112 (R u108 Z2267 108) 112),(R u112 (R u108 Z2267 108) 112)⟩,Z3382,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4704,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1227 u8 8),(R Z6550 u111 111),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R Z2354 u38 38),Z3519⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4846 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1427 91),(R (R Z6839 u35 35) u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2784,Z3866⟩,⟨⟨Z666,Z5500,Z666,Z666⟩,⟨(R u91 Z1584 91),(R Z7242 u110 110),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2918 57),Z4150⟩,⟨⟨(R u52 Z999 52),(R Z6012 u111 111),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1960 37),(R (R Z7661 u104 104) u110 110),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z3193,Z4472⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4749 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6595 u35 35) u99 99),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2588 u116 116),Z3602⟩,⟨⟨(R u65 Z443 65),(R (R Z4890 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1501,(R Z6861 u104 104),Z1501,Z1501⟩,Z2804,(R (R Z3991 u8 8) u72 72)⟩,⟨⟨Z703,Z5749,Z703,Z703⟩,⟨(R u80 Z1644 80),(R Z7270 u104 104),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2946,Z4244⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6169,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2100 121),(R Z7720 u110 110),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3268,Z4542⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4788 u8 8) u72 72),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1351 82),(R Z6666 u110 110),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u52 Z2656 52),Z3668⟩,⟨⟨(R u27 Z518 27),Z5180,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1518,(R (R Z7109 u35 35) u99 99),Z1518,Z1518⟩,Z2853,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R u112 (R u80 Z813 80) 112),Z5834,(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨Z1762,(R Z7357 u111 111),Z1762,Z1762⟩,(R u121 Z2981 121),Z4310⟩,⟨⟨(R u82 Z1139 82),Z6250,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u112 (R u108 Z2250 108) 112),(R Z7760 u111 111),(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,Z3339,Z4582⟩⟩,⟨⟨⟨Z175,(R (R Z4812 u8 8) u72 72),Z175,Z175⟩,⟨(R u91 Z1390 91),(R Z6759 u111 111),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3763⟩,⟨⟨(R u80 Z603 80),Z5409,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1543,(R (R Z7166 u111 111) u128 128),Z1543,Z1543⟩,(R u52 Z2871 52),Z4080⟩,⟨⟨(R u82 Z932 82),Z5946,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u101 Z1890 101),(R (R Z7387 u110 110) u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z3136 121),Z4412⟩,⟨⟨(R Z1196 u85 85),(R Z6462 u104 104),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2276,(R (R Z7794 u35 35) u99 99),Z2276,Z2276⟩,Z3390,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4715,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1236,(R (R (R Z6569 u35 35) u99 99) u104 104),Z1236,Z1236⟩,(R u121 Z2516 121),Z3545⟩,⟨⟨Z345,(R (R Z4855 u8 8) u72 72),Z345,Z345⟩,⟨Z1446,Z6845,Z1446,Z1446⟩,Z2792,Z3879⟩,⟨⟨Z671,Z5596,Z671,Z671⟩,⟨(R u91 Z1591 91),(R Z7252 u111 111),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2931 121),Z4168⟩,⟨⟨(R u82 Z1016 82),Z6106,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1973 37),(R Z7675 u110 110),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3207 u110 110) u128 128),Z4502⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4762 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6606 u104 104) u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R Z2642 u116 116),Z3616⟩,⟨⟨Z471,(R (R Z4898 u8 8) u72 72),Z471,Z471⟩,⟨Z1506,(R Z6872 u110 110),Z1506,Z1506⟩,Z2824,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z738,Z5774,Z738,Z738⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7285 u111 111),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2951 57),Z4272⟩,⟨⟨(R u21 Z1097 21),Z6194,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z2135,(R (R (R Z7735 u35 35) u99 99) u110 110),Z2135,Z2135⟩,Z3275,Z4550⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4796 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1369 27),(R Z6711 u128 128),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u52 Z2660 52),Z3691⟩,⟨⟨(R u91 Z550 91),Z5329,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1525,Z7134,Z1525,Z1525⟩,Z2857,(R (R Z4034 u8 8) u72 72)⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z5863,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1831,(R (R (R Z7362 u35 35) u99 99) u104 104),Z1831,Z1831⟩,(R u57 (R u27 Z3014 27) 57),Z4352⟩,⟨⟨(R u21 Z1151 21),(R Z6261 u104 104),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 (R u108 Z2256 108) 112),(R (R (R (R Z7770 u35 35) u99 99) u104 104) u110 110),(R u112 (R u108 Z2256 108) 112),(R u112 (R u108 Z2256 108) 112)⟩,Z3353,Z4590⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4826 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u27 Z1395 27),(R Z6771 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u101 Z2732 101),Z3811⟩,⟨⟨(R u80 Z608 80),Z5433,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1548,Z7178,Z1548,Z1548⟩,Z2875,Z4100⟩,⟨⟨Z936,Z5965,Z936,Z936⟩,⟨(R u101 Z1894 101),(R (R Z7643 u35 35) u99 99),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3143 121),Z4432⟩,⟨⟨Z1201,(R (R Z6497 u35 35) u99 99),Z1201,Z1201⟩,⟨(R u37 Z2291 37),(R (R Z7805 u104 104) u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3433,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1245,(R (R (R Z6578 u35 35) u99 99) u110 110),Z1245,Z1245⟩,(R u52 Z2544 52),Z3563⟩,⟨⟨(R Z349 u72 72),(R (R Z4862 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1470,(R (R (R Z6850 u35 35) u99 99) u110 110),Z1470,Z1470⟩,Z2796,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨(R u6 Z680 6),Z5661,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1598 91),(R (R (R Z7259 u35 35) u99 99) u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2935 121),Z4204⟩,⟨⟨(R u82 Z1027 82),(R (R Z6133 u35 35) u99 99),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R Z2032 u38 38) u48 48),Z7694,(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,Z3211,Z4518⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z4766 u8 8) u72 72),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1307,(R (R Z6612 u104 104) u111 111),Z1307,Z1307⟩,(R u52 Z2648 52),Z3633⟩,⟨⟨Z484,(R (R Z4902 u8 8) u72 72),Z484,Z484⟩,⟨Z1510,(R Z6883 u128 128),Z1510,Z1510⟩,Z2831,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R u80 Z752 80),Z5778,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1712,(R Z7335 u104 104),Z1712,Z1712⟩,(R u121 Z2973 121),Z4292⟩,⟨⟨(R u21 Z1104 21),(R Z6204 u104 104),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z2157 108),(R (R (R Z7740 u35 35) u99 99) u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3285 u48 48),Z4558⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4800 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1380 91),(R Z6742 u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u52 Z2664 52),Z3708⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5376,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1535,(R (R (R Z7139 u35 35) u99 99) u110 110),Z1535,Z1535⟩,Z2862,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u82 Z911 82),Z5871,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R Z7368 u35 35) u99 99),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,(R u121 (R u91 Z3040 91) 121),Z4360⟩,⟨⟨Z1180,Z6285,Z1180,Z1180⟩,⟨(R u108 Z2263 108),(R (R (R (R Z7775 u35 35) u99 99) u104 104) u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3375,Z4604⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4834 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1400 27),Z6819,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2760,Z3820⟩,⟨⟨Z621,Z5444,Z621,Z621⟩,⟨(R u27 Z1554 27),Z7186,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2879,Z4114⟩,⟨⟨(R u91 Z967 91),(R (R Z5993 u35 35) u99 99),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1898 101),Z7649,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z3158,Z4448⟩,⟨⟨Z1208,(R Z6510 u110 110),Z1208,Z1208⟩,⟨(R u101 Z2322 101),(R (R Z7810 u104 104) u111 111),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3441,Z4682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1219,(R (R Z6536 u35 35) u99 99),Z1219,Z1219⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z7848 u111 111) u128 128),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3462⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R Z4843 u8 8) u72 72),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u91 Z1422 91),(R Z6833 u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2778 u38 38),Z3841⟩,⟨⟨(R Z643 u5 5),Z5462,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1570 27),(R Z7233 u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2909 u104 104) u128 128),Z4132⟩,⟨⟨(R u91 Z982 91),(R Z6005 u110 110),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1904 101),(R (R Z7657 u35 35) u99 99),(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z3178,Z4464⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4735 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1252 u72 72),(R (R Z6590 u35 35) u99 99),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u82 Z2577 82),Z3589⟩,⟨⟨(R u65 Z434 65),(R (R Z4867 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1498 u85 85),(R (R Z6857 u104 104) u110 110),(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2801,(R (R Z3986 u8 8) u72 72)⟩,⟨⟨(R Z694 u16 16),Z5739,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u80 Z1635 80),(R (R Z7266 u104 104) u110 110),(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u121 Z2942 121),Z4232⟩,⟨⟨(R u21 Z1046 21),(R Z6146 u110 110),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u57 Z2067 57),(R (R Z7702 u35 35) u99 99),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z3262 u111 111) u128 128),Z4536⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4784 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1345,(R Z6624 u104 104),Z1345,Z1345⟩,(R u52 Z2653 52),Z3663⟩,⟨⟨Z510,Z5084,Z510,Z510⟩,⟨Z1515,(R Z7052 u128 128),Z1515,Z1515⟩,Z2840,(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z764,Z5785,Z764,Z764⟩,⟨(R Z1737 u38 38),Z7350,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2978 121),Z4304⟩,⟨⟨(R u82 Z1132 82),(R Z6229 u128 128),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R Z2193 u44 44),(R (R Z7747 u104 104) u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3326,Z4576⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4809 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1387 91),(R (R Z6755 u35 35) u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u52 Z2672 52),Z3746⟩,⟨⟨(R u80 Z596 80),Z5404,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1540,(R (R Z7151 u104 104) u128 128),Z1540,Z1540⟩,Z2868,Z4063⟩,⟨⟨(R u82 Z925 82),Z5910,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u37 Z1885 37),(R (R Z7376 u104 104) u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z3106 57),Z4400⟩,⟨⟨Z1193,(R (R Z6458 u35 35) u99 99),Z1193,Z1193⟩,⟨(R u112 (R u108 Z2268 108) 112),(R (R (R Z7788 u35 35) u99 99) u111 111),(R u112 (R u108 Z2268 108) 112),(R u112 (R u108 Z2268 108) 112)⟩,Z3384,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4708,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1228,Z6558,Z1228,Z1228⟩,(R (R Z2355 u38 38) u48 48),Z3521⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4847 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1428 91),(R Z6840 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2788,Z3868⟩,⟨⟨Z668,Z5504,Z668,Z668⟩,⟨(R u91 Z1585 91),(R (R Z7248 u35 35) u99 99),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2925 57),Z4152⟩,⟨⟨(R u52 Z1008 52),Z6101,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1961 37),(R (R Z7662 u104 104) u111 111),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3202,Z4478⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4752 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6596 u35 35) u99 99),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2594,Z3603⟩,⟨⟨(R u65 Z447 65),(R (R Z4891 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1502,(R (R Z6862 u104 104) u128 128),Z1502,Z1502⟩,Z2805,(R (R Z3992 u8 8) u72 72)⟩,⟨⟨(R u80 Z709 80),Z5750,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u80 Z1646 80),(R (R Z7271 u104 104) u128 128),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u57 Z2947 57),Z4250⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6185,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2102 121),(R Z7721 u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3269,Z4544⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4789 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1356,(R Z6667 u110 110),Z1356,Z1356⟩,(R u52 Z2657 52),Z3670⟩,⟨⟨(R u27 Z522 27),Z5187,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1519,(R Z7110 u104 104),Z1519,Z1519⟩,Z2854,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R u112 (R u80 Z816 80) 112),Z5853,(R u112 (R u80 Z816 80) 112),(R u112 (R u80 Z816 80) 112)⟩,⟨Z1763,Z7359,Z1763,Z1763⟩,(R u121 Z2982 121),Z4312⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z6254,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u108 Z2251 108),(R Z7761 u111 111),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3341,Z4584⟩⟩,⟨⟨⟨Z177,(R (R Z4813 u8 8) u72 72),Z177,Z177⟩,⟨(R u91 Z1391 91),Z6762,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u37 Z2714 37),Z3783⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z5412,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1545,(R Z7172 u128 128),Z1545,Z1545⟩,(R u52 Z2872 52),Z4084⟩,⟨⟨(R u82 Z933 82),Z5958,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u101 Z1891 101),(R Z7390 u111 111),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3137 121),Z4416⟩,⟨⟨(R Z1197 u85 85),(R Z6464 u104 104),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2278 37),(R (R (R Z7795 u35 35) u99 99) u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3401,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4716,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1238,(R (R (R Z6570 u35 35) u99 99) u104 104),Z1238,Z1238⟩,(R u121 Z2529 121),Z3546⟩,⟨⟨Z346,(R (R Z4856 u8 8) u72 72),Z346,Z346⟩,⟨Z1447,Z6846,Z1447,Z1447⟩,Z2793,Z3881⟩,⟨⟨(R u6 Z676 6),Z5606,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u91 Z1592 91),Z7254,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2932 121),Z4178⟩,⟨⟨(R u82 Z1018 82),Z6121,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1974 37),(R Z7676 u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3208 u110 110) u128 128),Z4504⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4763 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6608 u104 104) u110 110),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R (R Z2644 u99 99) u116 116),Z3619⟩,⟨⟨Z472,(R (R Z4899 u8 8) u72 72),Z472,Z472⟩,⟨Z1507,(R (R Z6873 u110 110) u128 128),Z1507,Z1507⟩,Z2827,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨Z739,Z5775,Z739,Z739⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7292 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2952 57),Z4276⟩,⟨⟨(R u21 (R u6 Z1098 6) 21),(R (R Z6197 u35 35) u99 99),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R Z2140 u44 44),(R (R (R Z7736 u35 35) u99 99) u111 111),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3277,Z4552⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4797 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1377 27),Z6731,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u52 Z2661 52),Z3692⟩,⟨⟨(R u91 Z555 91),Z5342,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1527,Z7135,Z1527,Z1527⟩,Z2858,(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z830,Z5865,Z830,Z830⟩,⟨(R u52 Z1834 52),(R (R (R Z7364 u35 35) u99 99) u110 110),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u57 (R u27 Z3015 27) 57),Z4354⟩,⟨⟨(R u21 Z1152 21),(R Z6264 u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u112 (R u108 Z2260 108) 112),(R (R (R (R Z7771 u35 35) u99 99) u104 104) u111 111),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,Z3359,Z4592⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4827 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u27 Z1396 27),(R Z6773 u110 110),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u101 Z2734 101),Z3813⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z5439,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1550,(R (R Z7179 u35 35) u99 99),Z1550,Z1550⟩,(R u52 Z2876 52),Z4108⟩,⟨⟨(R u27 Z941 27),Z5985,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1895 101),(R Z7644 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3144 121),Z4436⟩,⟨⟨Z1202,(R (R Z6499 u35 35) u99 99),Z1202,Z1202⟩,⟨(R u37 Z2294 37),(R (R Z7806 u104 104) u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3434,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1248 u72 72),(R (R (R Z6580 u35 35) u99 99) u110 110),(R Z1248 u72 72),(R Z1248 u72 72)⟩,(R u52 Z2553 52),Z3564⟩,⟨⟨(R Z350 u72 72),(R (R Z4863 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1476,(R (R (R Z6851 u35 35) u99 99) u111 111),Z1476,Z1476⟩,Z2797,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z681,Z5667,Z681,Z681⟩,⟨Z1606,(R (R (R Z7260 u35 35) u99 99) u111 111),Z1606,Z1606⟩,(R u121 Z2936 121),Z4212⟩,⟨⟨(R u82 Z1029 82),(R (R Z6134 u35 35) u99 99),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),Z7695,(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,Z3219,Z4520⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4767 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1329 u18 18),(R Z6618 u104 104),(R Z1329 u18 18),(R Z1329 u18 18)⟩,(R u52 Z2649 52),Z3635⟩,⟨⟨Z506,(R (R Z4903 u8 8) u72 72),Z506,Z506⟩,⟨Z1511,Z7043,Z1511,Z1511⟩,Z2834,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R u80 Z753 80),Z5779,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1726,(R Z7337 u110 110),Z1726,Z1726⟩,(R u121 Z2974 121),Z4294⟩,⟨⟨(R u21 (R u6 Z1105 6) 21),(R Z6209 u110 110),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u108 Z2158 108),(R (R Z7742 u104 104) u110 110),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R Z3288 u48 48),Z4560⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4801 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1381 91),Z6748,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u52 Z2665 52),Z3713⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5377,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1536,(R (R (R Z7140 u35 35) u99 99) u111 111),Z1536,Z1536⟩,(R u52 Z2864 52),(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R u82 Z913 82),Z5872,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u37 Z1879 37),(R (R Z7371 u104 104) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4368⟩,⟨⟨Z1181,(R Z6289 u128 128),Z1181,Z1181⟩,⟨(R u108 Z2264 108),(R (R (R (R Z7782 u35 35) u99 99) u110 110) u111 111),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3376,Z4606⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4836 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1401 27),(R (R Z6820 u35 35) u99 99),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2768,Z3823⟩,⟨⟨Z628,Z5450,Z628,Z628⟩,⟨(R u27 Z1558 27),(R Z7187 u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2889,Z4116⟩,⟨⟨(R u91 Z971 91),(R (R Z5994 u35 35) u99 99),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),Z7650,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3160,Z4450⟩,⟨⟨Z1210,Z6523,Z1210,Z1210⟩,⟨(R (R Z2325 u110 110) u111 111),(R Z7815 u104 104),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3446,Z4684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4698,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1224 u8 8),(R Z6538 u104 104),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R (R Z2351 u38 38) u48 48),Z3514⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R Z4844 u8 8) u72 72),(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨(R u91 Z1424 91),Z6836,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2779 u38 38),Z3854⟩,⟨⟨(R Z644 u5 5),Z5470,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1572 27),Z7236,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R (R Z2910 u104 104) u116 116) u128 128),Z4140⟩,⟨⟨Z985,(R Z6006 u110 110),Z985,Z985⟩,⟨(R u101 Z1937 101),(R (R Z7658 u35 35) u99 99),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z3179,Z4466⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4740 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1253 u72 72),(R (R Z6593 u35 35) u99 99),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u82 Z2585 82),Z3593⟩,⟨⟨(R u65 Z437 65),(R (R Z4872 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1499 u85 85),(R (R Z6858 u104 104) u111 111),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2802,(R (R Z3988 u8 8) u72 72)⟩,⟨⟨(R u80 Z698 80),Z5747,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u80 Z1640 80),(R (R Z7267 u104 104) u111 111),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z2943 121),Z4240⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z6149 u111 111),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2074 57),(R (R Z7703 u35 35) u99 99),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3265,Z4538⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4785 u8 8) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1347 82),(R (R Z6626 u104 104) u128 128),(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R u52 Z2654 52),Z3665⟩,⟨⟨Z511,Z5085,Z511,Z511⟩,⟨Z1516,Z7058,Z1516,Z1516⟩,Z2841,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨(R Z776 u111 111),Z5813,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1760,Z7351,Z1760,Z1760⟩,(R u121 Z2979 121),Z4306⟩,⟨⟨(R u82 Z1134 82),Z6245,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R Z2194 u35 35) u44 44),(R (R Z7754 u110 110) u111 111),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,Z3331,Z4578⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4810 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1388 91),(R Z6756 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2700,Z3749⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z5405,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1541,(R Z7161 u110 110),Z1541,Z1541⟩,Z2869,Z4070⟩,⟨⟨(R u82 Z930 82),(R (R Z5918 u35 35) u99 99),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7383 u110 110) u111 111),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z3112 57),Z4406⟩,⟨⟨Z1194,(R (R Z6460 u35 35) u99 99),Z1194,Z1194⟩,⟨(R u108 Z2269 108),(R (R (R Z7789 u35 35) u99 99) u111 111),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3385,Z4618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4712,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1232,Z6561,Z1232,Z1232⟩,Z2401,Z3524⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4848 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1429 91),(R Z6842 u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2790,Z3874⟩,⟨⟨Z669,Z5587,Z669,Z669⟩,⟨(R u91 Z1586 91),(R Z7249 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 Z2929 57),Z4156⟩,⟨⟨(R u52 Z1009 52),Z6102,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1962 37),(R Z7665 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R (R Z3205 u110 110) u128 128),Z4498⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4753 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z6600 u35 35) u99 99) u128 128),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u52 Z2595 52),Z3613⟩,⟨⟨(R u65 Z450 65),(R (R Z4894 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,(R (R Z6869 u110 110) u111 111),Z1504,Z1504⟩,Z2806,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5751,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u80 Z1649 80),(R (R Z7278 u110 110) u111 111),(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u57 Z2949 57),Z4256⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6189,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2112,(R Z7724 u111 111),Z2112,Z2112⟩,Z3271,Z4546⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4793 u8 8) u72 72),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u27 Z1365 27),(R (R Z6669 u110 110) u128 128),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u52 Z2658 52),Z3689⟩,⟨⟨(R u27 Z531 27),Z5313,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1520,(R (R Z7119 u35 35) u99 99),Z1520,Z1520⟩,Z2855,(R (R Z4030 u8 8) u72 72)⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z5854,(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨Z1818,Z7360,Z1818,Z1818⟩,(R u57 (R u27 Z3003 27) 57),Z4327⟩,⟨⟨Z1148,(R (R Z6257 u35 35) u99 99),Z1148,Z1148⟩,⟨(R u112 (R u108 Z2254 108) 112),(R (R Z7762 u111 111) u128 128),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,Z3351,Z4586⟩⟩,⟨⟨⟨Z181,(R (R Z4815 u8 8) u72 72),Z181,Z181⟩,⟨(R u91 Z1393 91),Z6769,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3799⟩,⟨⟨Z605,Z5431,Z605,Z605⟩,⟨Z1546,Z7176,Z1546,Z1546⟩,Z2873,Z4088⟩,⟨⟨(R u82 Z934 82),Z5961,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 Z1892 101),(R Z7397 u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3138 121),Z4428⟩,⟨⟨(R Z1198 u85 85),(R Z6469 u110 110),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2285 37),(R (R (R Z7796 u35 35) u99 99) u128 128),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3415,Z4640⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4720,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1240,(R (R (R Z6572 u35 35) u99 99) u104 104),Z1240,Z1240⟩,Z2537,Z3547⟩,⟨⟨(R Z347 u72 72),(R (R Z4857 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u21 Z1455 21),(R Z6847 u128 128),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2794,Z3891⟩,⟨⟨Z678,Z5612,Z678,Z678⟩,⟨(R u91 Z1596 91),(R Z7256 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2933 121),Z4186⟩,⟨⟨Z1021,Z6125,Z1021,Z1021⟩,⟨(R u101 Z2000 101),(R Z7680 u111 111),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z3209 u110 110),Z4514⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4764 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6609 u104 104) u111 111),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R (R Z2645 u99 99) u116 116),Z3620⟩,⟨⟨Z475,(R (R Z4900 u8 8) u72 72),Z475,Z475⟩,⟨Z1508,(R Z6876 u111 111),Z1508,Z1508⟩,Z2829,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨(R Z749 u16 16),Z5776,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7332,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u57 Z2953 57),Z4280⟩,⟨⟨(R u21 Z1099 21),(R (R Z6200 u35 35) u99 99),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u108 Z2145 108),(R (R Z7738 u35 35) u99 99),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3279,Z4554⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4798 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1378 91),Z6738,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u52 Z2662 52),Z3694⟩,⟨⟨Z560,Z5363,Z560,Z560⟩,⟨Z1530,(R Z7136 u128 128),Z1530,Z1530⟩,Z2859,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5869,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u52 Z1837 52),(R (R (R Z7365 u35 35) u99 99) u111 111),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 (R u91 Z3029 91) 121),Z4355⟩,⟨⟨Z1158,(R Z6269 u110 110),Z1158,Z1158⟩,⟨(R u112 (R u108 Z2261 108) 112),(R (R (R Z7773 u35 35) u99 99) u104 104),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,Z3372,Z4600⟩⟩,⟨⟨⟨Z191,(R (R Z4828 u8 8) u72 72),Z191,Z191⟩,⟨(R u27 Z1397 27),(R Z6774 u111 111),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2753,Z3816⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5441,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1551,(R Z7180 u104 104),Z1551,Z1551⟩,(R u52 Z2877 52),Z4110⟩,⟨⟨(R u27 Z945 27),Z5990,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1896 101),(R Z7646 u110 110),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3149 121),Z4438⟩,⟨⟨Z1205,(R Z6501 u104 104),Z1205,Z1205⟩,⟨(R u37 Z2296 37),(R (R (R Z7807 u104 104) u110 110) u128 128),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3437,Z4678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4728,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1249,(R (R (R Z6581 u35 35) u99 99) u111 111),Z1249,Z1249⟩,(R u52 Z2555 52),Z3570⟩,⟨⟨Z352,(R (R Z4864 u8 8) u72 72),Z352,Z352⟩,⟨Z1483,(R (R Z6853 u35 35) u99 99),Z1483,Z1483⟩,Z2798,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨(R u6 Z688 6),Z5668,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1621,(R (R Z7262 u35 35) u99 99),Z1621,Z1621⟩,(R u121 Z2937 121),Z4214⟩,⟨⟨Z1032,(R Z6137 u104 104),Z1032,Z1032⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R (R Z7697 u35 35) u99 99) u104 104),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R (R Z3258 u111 111) u128 128),Z4530⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z4768 u8 8) u72 72),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1330,(R Z6620 u104 104),Z1330,Z1330⟩,(R u52 Z2650 52),Z3637⟩,⟨⟨Z507,Z5052,Z507,Z507⟩,⟨Z1512,(R (R Z7044 u35 35) u99 99),Z1512,Z1512⟩,Z2837,(R (R Z4010 u8 8) u72 72)⟩,⟨⟨(R u80 Z755 80),Z5780,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1733 u38 38),(R Z7338 u111 111),(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u121 Z2975 121),Z4296⟩,⟨⟨(R u6 Z1109 6),Z6225,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u108 Z2159 108),(R (R Z7743 u104 104) u111 111),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3317,Z4568⟩⟩,⟨⟨⟨Z141,(R (R Z4802 u8 8) u72 72),Z141,Z141⟩,⟨(R u91 Z1382 91),Z6752,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u52 Z2666 52),Z3716⟩,⟨⟨(R Z589 u44 44),Z5378,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1537,(R (R Z7142 u35 35) u99 99),Z1537,Z1537⟩,(R u52 Z2865 52),(R (R Z4046 u8 8) u72 72)⟩,⟨⟨(R u82 Z920 82),Z5882,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u37 Z1880 37),(R (R Z7372 u104 104) u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3052,Z4380⟩,⟨⟨Z1182,Z6449,Z1182,Z1182⟩,⟨(R u108 Z2265 108),(R (R (R Z7784 u35 35) u99 99) u110 110),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3378,Z4608⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4837 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1402 27),(R Z6823 u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2771,Z3824⟩,⟨⟨(R Z639 u5 5),Z5452,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1559 27),(R (R Z7229 u35 35) u99 99),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R (R Z2906 u104 104) u116 116) u128 128),Z4118⟩,⟨⟨(R u91 Z977 91),(R (R Z5996 u35 35) u99 99),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R (R (R Z7652 u35 35) u99 99) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3172,Z4456⟩,⟨⟨Z1212,Z6525,Z1212,Z1212⟩,⟨Z2336,(R (R Z7817 u104 104) u128 128),Z2336,Z2336⟩,Z3447,Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4700,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1225 u8 8),(R Z6540 u104 104),(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R (R Z2353 u38 38) u48 48),Z3517⟩,⟨⟨Z300,(R (R Z4845 u8 8) u72 72),Z300,Z300⟩,⟨(R u91 Z1425 91),Z6837,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2780,Z3861⟩,⟨⟨Z665,Z5472,Z665,Z665⟩,⟨(R u91 Z1580 91),(R (R Z7239 u35 35) u99 99),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R (R Z2911 u104 104) u116 116) u128 128),Z4148⟩,⟨⟨Z989,(R Z6009 u111 111),Z989,Z989⟩,⟨Z1958,(R (R (R Z7659 u35 35) u99 99) u128 128),Z1958,Z1958⟩,Z3180,Z4468⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4747 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,(R (R Z6594 u35 35) u99 99),Z1254,Z1254⟩,(R u82 Z2586 82),Z3595⟩,⟨⟨(R u65 Z441 65),(R (R Z4879 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,(R Z6860 u104 104),Z1500,Z1500⟩,Z2803,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨(R u80 Z700 80),Z5748,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1643,(R Z7269 u104 104),Z1643,Z1643⟩,(R u121 Z2945 121),Z4242⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z6166 u128 128),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2096 121),(R (R (R Z7704 u35 35) u99 99) u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3266,Z4540⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4787 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1350 82),(R Z6665 u110 110),(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R u52 Z2655 52),Z3666⟩,⟨⟨(R u27 Z515 27),Z5179,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1517,Z7108,Z1517,Z1517⟩,Z2850,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨(R u112 (R u80 Z807 80) 112),Z5829,(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨Z1761,(R Z7354 u104 104),Z1761,Z1761⟩,(R u121 Z2980 121),Z4308⟩,⟨⟨Z1136,Z6249,Z1136,Z1136⟩,⟨(R (R Z2222 u99 99) u111 111),(R (R Z7758 u110 110) u128 128),(R (R Z2222 u99 99) u111 111),(R (R Z2222 u99 99) u111 111)⟩,Z3337,Z4580⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4811 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1389 91),(R Z6758 u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u37 Z2703 37),Z3756⟩,⟨⟨(R u80 Z602 80),Z5408,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1542,(R (R Z7162 u110 110) u128 128),Z1542,Z1542⟩,(R u52 Z2870 52),Z4072⟩,⟨⟨(R u82 Z931 82),(R Z5922 u104 104),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u101 Z1889 101),(R Z7386 u110 110),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z3132 121),Z4408⟩,⟨⟨(R Z1195 u85 85),(R Z6461 u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2273 108),(R (R (R (R Z7790 u35 35) u99 99) u111 111) u128 128),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3388,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4714,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1234,Z6563,Z1234,Z1234⟩,(R u57 Z2490 57),Z3525⟩,⟨⟨Z343,(R (R Z4849 u8 8) u72 72),Z343,Z343⟩,⟨(R u91 Z1430 91),(R Z6843 u111 111),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2791,Z3875⟩,⟨⟨Z670,Z5594,Z670,Z670⟩,⟨(R u91 Z1590 91),(R Z7251 u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2930 121),Z4160⟩,⟨⟨(R Z1010 u18 18),Z6105,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u37 Z1972 37),(R (R Z7673 u110 110) u111 111),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3206 u128 128),Z4500⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4757 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6605 u104 104) u110 110),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R (R Z2641 u99 99) u116 116),Z3614⟩,⟨⟨Z459,(R (R Z4895 u8 8) u72 72),Z459,Z459⟩,⟨Z1505,(R Z6871 u110 110),Z1505,Z1505⟩,Z2811,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨Z724,Z5752,Z724,Z724⟩,⟨(R Z1654 u128 128),(R (R Z7282 u110 110) u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z2950 57),Z4270⟩,⟨⟨Z1095,Z6190,Z1095,Z1095⟩,⟨Z2117,(R (R (R Z7733 u35 35) u99 99) u104 104),Z2117,Z2117⟩,Z3273,Z4548⟩⟩,⟨⟨⟨Z88,(R (R Z4795 u8 8) u72 72),Z88,Z88⟩,⟨(R u27 Z1367 27),(R (R Z6670 u110 110) u128 128),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u52 Z2659 52),Z3690⟩,⟨⟨(R u91 Z541 91),Z5317,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1521,(R (R Z7128 u35 35) u99 99),Z1521,Z1521⟩,Z2856,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R u112 (R u80 Z822 80) 112),Z5857,(R u112 (R u80 Z822 80) 112),(R u112 (R u80 Z822 80) 112)⟩,⟨(R u52 Z1830 52),(R Z7361 u128 128),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u57 (R u27 Z3012 27) 57),Z4348⟩,⟨⟨(R u21 Z1150 21),(R (R Z6258 u35 35) u99 99),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u112 (R u108 Z2255 108) 112),(R Z7768 u128 128),(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,Z3352,Z4588⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4822 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1394,(R (R Z6770 u35 35) u99 99),Z1394,Z1394⟩,(R u101 Z2729 101),Z3810⟩,⟨⟨(R u108 Z606 108),Z5432,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1547,Z7177,Z1547,Z1547⟩,Z2874,Z4090⟩,⟨⟨(R u82 Z935 82),Z5962,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 Z1893 101),(R (R Z7634 u35 35) u99 99),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z3142 121),Z4430⟩,⟨⟨(R Z1200 u85 85),(R Z6473 u111 111),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2290 37),(R (R (R Z7803 u104 104) u110 110) u111 111),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3432,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1242,(R (R (R Z6577 u35 35) u99 99) u110 110),Z1242,Z1242⟩,Z2541,Z3550⟩,⟨⟨(R Z348 u72 72),(R (R Z4858 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1463,(R (R (R Z6848 u35 35) u99 99) u104 104),Z1463,Z1463⟩,Z2795,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨(R u6 Z679 6),Z5648,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u91 Z1597 91),(R (R (R Z7257 u35 35) u99 99) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2934 121),Z4195⟩,⟨⟨(R u82 Z1026 82),Z6126,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R (R Z2009 u99 99) u104 104) u111 111),(R (R Z7688 u35 35) u99 99),(R (R (R Z2009 u99 99) u104 104) u111 111),(R (R (R Z2009 u99 99) u104 104) u111 111)⟩,(R (R Z3210 u110 110) u128 128),Z4516⟩⟩,⟨⟨⟨Z35,(R (R Z4765 u8 8) u72 72),Z35,Z35⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6610 u104 104) u111 111),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2646 u99 99),Z3632⟩,⟨⟨Z478,(R (R Z4901 u8 8) u72 72),Z478,Z478⟩,⟨Z1509,(R (R Z6877 u111 111) u128 128),Z1509,Z1509⟩,Z2830,(R (R Z4004 u8 8) u72 72)⟩,⟨⟨(R u80 Z751 80),Z5777,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7334 u35 35) u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2956 57),Z4290⟩,⟨⟨(R u21 (R u6 Z1103 6) 21),(R Z6201 u104 104),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z2152,(R (R Z7739 u35 35) u99 99),Z2152,Z2152⟩,Z3282,Z4556⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4799 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1379 91),(R (R Z6739 u35 35) u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u52 Z2663 52),Z3696⟩,⟨⟨Z565,Z5369,Z565,Z565⟩,⟨Z1533,(R (R (R Z7137 u35 35) u99 99) u104 104),Z1533,Z1533⟩,(R u52 Z2860 52),(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5870,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u108 Z1859 108),(R (R Z7367 u35 35) u99 99),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 (R u91 Z3038 91) 121),Z4356⟩,⟨⟨(R u21 Z1164 21),(R Z6270 u110 110),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 (R u108 Z2262 108) 112),(R (R (R Z7774 u35 35) u99 99) u104 104),(R u112 (R u108 Z2262 108) 112),(R u112 (R u108 Z2262 108) 112)⟩,Z3373,Z4602⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4833 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u27 Z1399 27),Z6776,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2755,Z3817⟩,⟨⟨(R u108 Z611 108),Z5443,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1552,(R Z7182 u110 110),Z1552,Z1552⟩,(R u52 Z2878 52),Z4112⟩,⟨⟨(R u27 Z954 27),Z5992,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1897 101),(R Z7647 u111 111),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z3155,Z4446⟩,⟨⟨Z1206,(R Z6509 u110 110),Z1206,Z1206⟩,⟨(R u101 Z2320 101),(R (R Z7809 u104 104) u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3439,Z4680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4730,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1250 u72 72),(R (R (R Z6582 u35 35) u99 99) u111 111),(R Z1250 u72 72),(R Z1250 u72 72)⟩,(R Z2566 u18 18),Z3572⟩,⟨⟨(R u1 Z411 1),(R (R Z4865 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1494 u85 85),(R (R Z6854 u35 35) u99 99),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2799,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨(R u6 Z689 6),Z5711,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R Z1627 u16 16),(R (R Z7263 u35 35) u99 99),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u121 Z2939 121),Z4216⟩,⟨⟨(R Z1040 u116 116),(R Z6138 u104 104),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z7699 u35 35) u99 99) u110 110),(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,(R Z3259 u128 128),Z4532⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4773 u8 8) u72 72),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1331 u18 18),(R Z6622 u104 104),(R Z1331 u18 18),(R Z1331 u18 18)⟩,(R u52 Z2651 52),Z3641⟩,⟨⟨Z508,Z5053,Z508,Z508⟩,⟨Z1513,(R Z7045 u104 104),Z1513,Z1513⟩,Z2838,(R (R Z4011 u8 8) u72 72)⟩,⟨⟨(R u80 Z758 80),Z5783,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1734 u38 38),(R (R Z7344 u35 35) u99 99),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2976 121),Z4298⟩,⟨⟨(R u6 Z1111 6),Z6226,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z2163,(R Z7745 u104 104),Z2163,Z2163⟩,Z3321,Z4572⟩⟩,⟨⟨⟨Z161,(R (R Z4803 u8 8) u72 72),Z161,Z161⟩,⟨(R u91 Z1383 91),Z6753,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u52 Z2667 52),Z3742⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5379,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1538,(R (R Z7143 u35 35) u99 99),Z1538,Z1538⟩,(R u52 Z2866 52),(R (R Z4048 u8 8) u72 72)⟩,⟨⟨(R u82 Z922 82),Z5887,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u37 Z1882 37),(R Z7374 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u108 Z3094 108),Z4384⟩,⟨⟨Z1183,Z6454,Z1183,Z1183⟩,⟨(R u112 (R u108 Z2266 108) 112),(R (R (R Z7785 u35 35) u99 99) u110 110),(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,Z3380,Z4610⟩⟩,⟨⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R Z4838 u8 8) u72 72),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u27 Z1404 27),Z6829,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2776 u38 38),Z3833⟩,⟨⟨(R Z640 u5 5),Z5454,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1560 27),(R Z7230 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2907 u116 116) u128 128),Z4124⟩,⟨⟨(R u91 Z979 91),(R Z5997 u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1902 101),(R (R (R Z7654 u35 35) u99 99) u110 110),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z3173,Z4458⟩,⟨⟨Z1214,Z6526,Z1214,Z1214⟩,⟨Z2339,(R (R Z7835 u110 110) u111 111),Z2339,Z2339⟩,Z3449,Z4690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20447 ok20447)
