import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s24080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014319756378152) (lf 57349) (lf 57349)) (node (lf 1071961176664227982) (lf 1153019920293822476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 69825498701911) (lf 936826793187901454) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768237)) (node (node (lf 17985282052) (lf 116561319460928) (lf 17985282052) (lf 17985282052)) (node (lf 4228341787) (lf 1062963868517138483) (lf 4228341787) (lf 4228341787)) (node (lf 9076870068535266164902) (lf 936833390257668122) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326211)) (node (node (lf 1270064574955216914) (lf 11543511070) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 5436399685) (lf 9127362568) (lf 5436399685) (lf 5436399685)) (node (lf 9298240007368015970476) (lf 114361826410556) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3522875)) (node (node (lf 6641602578041397330052) (lf 1026919677798383668) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1744981) (lf 891789696731480076) (lf 1744981) (lf 1744981)) (node (lf 8389566517) (lf 120960238452816) (lf 8389566517) (lf 8389566517)) (lf 3359091))) (node (node (node (lf 1204359) (lf 16107536523) (lf 1204359) (lf 1204359)) (node (lf 33538661720085) (lf 936847139119169562) (lf 33538661720085) (lf 33538661720085)) (node (lf 1585320401457348688) (lf 8560226076996030562318) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9445872513900345131196)) (node (node (lf 1171593) (lf 1026937276360065108) (lf 1171593) (lf 1171593)) (node (lf 1423205656265465914) (lf 15972810803) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 136905372803303) (lf 9445669799132769419290) (lf 136905372803303) (lf 136905372803303)) (lf 3293455)) (node (node (lf 1548437) (lf 837765199745728558) (lf 1548437) (lf 1548437)) (node (lf 1794253) (lf 8191291192222633558024) (lf 1794253) (lf 1794253)) (node (lf 140203773452463) (lf 13959299140) (lf 140203773452463) (lf 140203773452463)) (lf 3162443)) (node (node (lf 8486285992611741450374) (lf 1135043453861691456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134155184283796) (lf 8117504218126684389388) (lf 134155184283796) (lf 134155184283796)) (node (lf 1040503) (lf 8781695128555888640080) (lf 1040503) (lf 1040503)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 131953073414190) (lf 4630618117) (lf 4630618117)) (node (lf 466967) (lf 1044938479656304700) (lf 466967) (lf 466967)) (node (lf 59930162274341) (lf 84672327663636) (lf 59930162274341) (lf 59930162274341)) (lf 140203773386943)) (node (node (lf 14161240211) (lf 136348770959456) (lf 14161240211) (lf 14161240211)) (node (lf 8523341883) (lf 76974940848136) (lf 8523341883) (lf 8523341883)) (node (lf 893035) (lf 1153011673150816292) (lf 893035) (lf 893035)) (lf 3522847)) (node (node (lf 10551960982613777399822) (lf 102266124894266) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15906480269) (lf 9445777875628221857800) (lf 15906480269) (lf 15906480269)) (node (lf 1085498367919587536) (lf 1071977664975962180) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3277149)) (node (node (lf 128105521160329) (lf 1144052859924365436) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241869851) (lf 8781695091172493295628) (lf 6241869851) (lf 6241869851)) (node (lf 1153058410315284712) (lf 140753058660456) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 9328918552))) (node (node (node (lf 11208302727) (lf 131954483036212) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361316282518) (lf 1112503470458011718) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1099008067021611172) (lf 8191291198819703324692) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 70926620958785)) (node (node (lf 2080563219) (lf 136355549569144) (lf 2080563219) (lf 2080563219)) (node (lf 1728707) (lf 7674539163777948139528) (lf 1728707) (lf 1728707)) (node (lf 132507057873069) (lf 129753378816036) (lf 132507057873069) (lf 132507057873069)) (lf 3326257)) (node (node (lf 10773348927599102173188) (lf 1117019162968784998) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14966972615) (lf 84671790792716) (lf 14966972615) (lf 14966972615)) (node (lf 2056439) (lf 129755660517446) (lf 2056439) (lf 2056439)) (lf 3408231)) (node (node (lf 129754989961356) (lf 1153019920025387016) (lf 129754989961356) (lf 129754989961356)) (node (lf 1810525) (lf 6936714440123032567822) (lf 1810525) (lf 1810525)) (lf 17114816747) (lf 136352529055774)))) (node (node (node (node (lf 286727) (lf 98967590363188) (lf 286727) (lf 286727)) (node (lf 20401618990) (lf 891811142040076302) (lf 20401618990) (lf 20401618990)) (node (lf 69825364451359) (lf 1044913185855406094) (lf 69825364451359) (lf 69825364451359)) (lf 139105067180221)) (node (node (lf 1155205) (lf 125357412614208) (lf 1155205) (lf 1155205)) (node (lf 138001528610971) (lf 14764703795) (lf 138001528610971) (lf 138001528610971)) (node (lf 7047274597) (lf 1071941381092048922) (lf 7047274597) (lf 7047274597)) (lf 3178761)) (node (node (lf 12550627475) (lf 16106913822) (lf 12550627475) (lf 12550627475)) (node (lf 5436399625) (lf 1071931485487398920) (lf 5436399625) (lf 5436399625)) (node (lf 69826438291503) (lf 129754989428796) (lf 69826438291503) (lf 69826438291503)) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 102261024358458) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132995510293) (lf 999876089398984716) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980582645) (lf 130855843250256) (lf 16980582645) (lf 16980582645)) (lf 3539315))) (node (node (node (lf 1335435) (lf 136352529481848) (lf 1335435) (lf 1335435)) (node (lf 103916265447589) (lf 891802890870874148) (lf 103916265447589) (lf 103916265447589)) (node (lf 7181492323) (lf 120955809267726) (lf 7181492323) (lf 7181492323)) (lf 9445872510601273245884)) (node (node (lf 14026907785) (lf 1135023667417153620) (lf 14026907785) (lf 14026907785)) (node (lf 139100906021045) (lf 1044956071842349148) (lf 139100906021045) (lf 139100906021045)) (node (lf 132506789388457) (lf 140747824168986) (lf 132506789388457) (lf 132506789388457)) (lf 3408153)) (node (node (lf 1810621) (lf 131953073684526) (lf 1810621) (lf 1810621)) (node (lf 1794255) (lf 9445669789237164769288) (lf 1794255) (lf 1794255)) (node (lf 9372022478413690945710) (lf 1062963868517138500) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3293515)) (node (node (lf 3825541157) (lf 136355548954720) (lf 3825541157) (lf 3825541157)) (node (lf 12618104419007622332438) (lf 8781587004781436207116) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2089207) (lf 9445804936808404729936) (lf 2089207) (lf 2089207)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 1135014320159031342) (lf 9463472261) (lf 9463472261)) (node (lf 1515699) (lf 114361222430788) (lf 1515699) (lf 1515699)) (node (lf 130307766132963) (lf 846758098370002964) (lf 130307766132963) (lf 130307766132963)) (lf 9445881518900173848766)) (node (node (lf 46732801122323) (lf 139647305891936) (lf 46732801122323) (lf 46732801122323)) (node (lf 17114325179) (lf 639585918440816648) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 8707755005684329529380) (lf 15906726115) (lf 15906726115)) (lf 3326245)) (node (node (lf 319523) (lf 11543511104) (lf 319523) (lf 319523)) (node (lf 6376005711) (lf 7674485122781442850828) (lf 6376005711) (lf 6376005711)) (node (lf 1007733) (lf 1153049056546455620) (lf 1007733) (lf 1007733)) (lf 3318163)) (node (node (lf 1044936279962452104) (lf 806234502379896840) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6107586587) (lf 6051198666989325418510) (lf 6107586587) (lf 6107586587)) (node (lf 1153058410315186360) (lf 8560289170271767347292) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 136352529055768))) (node (node (node (lf 13355835527) (lf 102263910039610) (lf 13355835527) (lf 13355835527)) (node (lf 8120639541) (lf 1044943977214443590) (lf 8120639541) (lf 8120639541)) (node (lf 108203214782563847118798886) (lf 122055723565076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 141304224751857)) (node (node (lf 14429642887) (lf 1135043454868357240) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 738665110243147784) (lf 1630279) (lf 1630279)) (node (lf 132507057823949) (lf 8781650068370359042084) (lf 132507057823949) (lf 132507057823949)) (lf 3473717)) (node (node (lf 99517413499043) (lf 1080966176827719726) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966972559) (lf 8781343810401557757964) (lf 14966972559) (lf 14966972559)) (node (lf 2056403) (lf 8560280150977884684358) (lf 2056403) (lf 2056403)) (lf 3178861)) (node (node (lf 909359) (lf 98415686483980) (lf 909359) (lf 909359)) (node (lf 1567305453124927572) (lf 90169483231246) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 9372081034554964132026) (lf 94569275416616)))) (node (node (node (node (lf 548899) (lf 11543863360) (lf 548899) (lf 548899)) (node (lf 483379) (lf 9530433550) (lf 483379) (lf 483379)) (node (lf 1144036915530088654) (lf 8117459183229922230286) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 141304224719037)) (node (node (lf 43433863667727) (lf 136348770959424) (lf 43433863667727) (lf 43433863667727)) (node (lf 1126003273486450842) (lf 16577708126) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7047274537) (lf 8707755000186771390490) (lf 7047274537) (lf 7047274537)) (lf 3195149)) (node (node (lf 981886983751221386) (lf 8412499016312405999656) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 7046995977) (lf 8117459179931387346952) (lf 7046995977) (lf 7046995977)) (node (lf 13503516619794991923246) (lf 936857579513495620) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506497)) (node (node (lf 3154436131) (lf 131955623100480) (lf 3154436131) (lf 3154436131)) (node (lf 12544308438262509879316) (lf 108861046964236) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549861) (lf 8707854109065387671632) (lf 16980549861) (lf 16980549861)) (lf 3424633))) (node (node (node (lf 1597603) (lf 139651064365182) (lf 1597603) (lf 1597603)) (node (lf 103915996881045) (lf 11006828580) (lf 103915996881045) (lf 103915996881045)) (node (lf 1876069) (lf 130851414065166) (lf 1876069) (lf 1876069)) (lf 115457138711704186634616894)) (node (node (lf 1543675923) (lf 131955758227542) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 1071984266676387944) (lf 16980091053) (lf 16980091053)) (node (lf 9150666052579048063144) (lf 7305757420083579682852) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162395)) (node (node (lf 990895282450497676) (lf 837768498280611892) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (node (lf 141303419363561) (lf 14898937924) (lf 141303419363561) (lf 141303419363561)) (lf 3293521)) (node (node (lf 7046766601) (lf 1144050653250650208) (lf 7046766601) (lf 7046766601)) (node (lf 1108007568553951430) (lf 127552744914956) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259515496) (lf 130856648556636) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107213658325016))) (node (node (node (lf 11074183301) (lf 878304193998700596) (lf 11074183301) (lf 11074183301)) (node (lf 1564851) (lf 2023492) (lf 1564851) (lf 1564851)) (node (lf 130307766132901) (lf 1044916484390289428) (lf 130307766132901) (lf 130307766132901)) (lf 70927023841377)) (node (node (lf 10182981059645083369476) (lf 1117018065000661092) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8657575999) (lf 8781289765007005958152) (lf 8657575999) (lf 8657575999)) (node (lf 1126030764565946594) (lf 8117504231320823922724) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3195179)) (node (node (lf 15235080355) (lf 116559776055380) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 8559928838321111941132) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 8191291226307494019142) (lf 811091) (lf 811091)) (lf 3490145)) (node (node (lf 163834346553390) (lf 891787500996575240) (lf 163834346553390) (lf 163834346553390)) (node (lf 16846135515) (lf 693632412504244238) (lf 16846135515) (lf 16846135515)) (node (lf 8389615707) (lf 8781713150650979549278) (lf 8389615707) (lf 8389615707)) (lf 107214463729694))) (node (node (node (lf 1122313) (lf 102263910301754) (lf 1122313) (lf 1122313)) (node (lf 3825541145) (lf 13959299123) (lf 3825541145) (lf 3825541145)) (node (lf 131407277777095) (lf 140747421515796) (lf 131407277777095) (lf 131407277777095)) (lf 141304291885296)) (node (node (lf 1261021641035644936) (lf 1144052853146370172) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 6912794631) (lf 8191093033839028895752) (lf 6912794631) (lf 6912794631)) (node (lf 132507057627309) (lf 12617023548) (lf 132507057627309) (lf 132507057627309)) (lf 3408183)) (node (node (lf 95119098552453) (lf 131953073061934) (lf 95119098552453) (lf 95119098552453)) (node (lf 184724396580942) (lf 90169349013516) (lf 184724396580942) (lf 184724396580942)) (node (lf 9224480056518695862450) (lf 8560289158177139441734) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3309933)) (node (node (lf 4228243471) (lf 9395658764) (lf 4228243471) (lf 4228243471)) (node (lf 14832853205) (lf 8781388847497343172622) (lf 14832853205) (lf 14832853205)) (lf 70926889492541) (lf 878304193193394216)))) (node (node (node (node (lf 1204357) (lf 11543863392) (lf 1204357) (lf 1204357)) (node (lf 1532083) (lf 1153019920428040206) (lf 1532083) (lf 1532083)) (node (lf 53332690051153) (lf 9445624756539425865742) (lf 53332690051153) (lf 53332690051153)) (lf 139104664527037)) (node (node (lf 1216014783430770703) (lf 139647305891904) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 68723839311931) (lf 15838576691) (lf 68723839311931) (lf 68723839311931)) (node (lf 8121032745) (lf 8117504225823265783834) (lf 8121032745) (lf 8121032745)) (lf 3326221)) (node (node (lf 1810587) (lf 1080989266169593896) (lf 1810587) (lf 1810587)) (node (lf 876635) (lf 8781541966586139164680) (lf 876635) (lf 876635)) (node (lf 140203907735783) (lf 1044943972181000260) (lf 140203907735783) (lf 140203907735783)) (lf 3227973)) (node (node (lf 11745435815) (lf 139646433230912) (lf 11745435815) (lf 11745435815)) (node (lf 120960574963860) (lf 8707754992490189996044) (lf 120960574963860) (lf 120960574963860)) (node (lf 16443547829) (lf 8707863116264642429008) (lf 16443547829) (lf 16443547829)) (lf 3539321))) (node (node (node (lf 2483101701) (lf 95666840272942) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759972) (lf 1071946879254511652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 59930430971973) (lf 8560289127390813863950) (lf 59930430971973) (lf 59930430971973)) (lf 141304358887647)) (node (node (lf 10134659219) (lf 126456924258400) (lf 10134659219) (lf 10134659219)) (node (lf 4362592287) (lf 1153051258992459884) (lf 4362592287) (lf 4362592287)) (node (lf 1925227) (lf 990882084149559332) (lf 1925227) (lf 1925227)) (lf 3293467)) (node (node (lf 52228882882575) (lf 131953476337716) (lf 52228882882575) (lf 52228882882575)) (node (lf 8634058124478226382986) (lf 8560280116893024223240) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507057856721) (lf 17180917828) (lf 132507057856721) (lf 132507057856721)) (lf 3490133)) (node (node (lf 128104447402121) (lf 1117024664285020260) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794139) (lf 8191345237617185357836) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 130856782774366) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107214463729688))) (node (node (node (lf 2617368583) (lf 107214464090164) (lf 2617368583) (lf 2617368583)) (node (lf 1564823) (lf 135805658841156) (lf 1564823) (lf 1564823)) (node (lf 9003074085041039229092) (lf 8707754996888236507156) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70927023611969)) (node (node (lf 954862087049461892) (lf 1117019164512288870) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1597507) (lf 8559955857719852957704) (lf 1597507) (lf 1597507)) (node (lf 200119438647402) (lf 8781587017975575740452) (lf 200119438647402) (lf 200119438647402)) (lf 3178801)) (node (node (lf 55528894308389) (lf 16107536480) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731087) (lf 666609715228344332) (lf 7449731087) (lf 7449731087)) (node (lf 2056437) (lf 9445669823322025230406) (lf 2056437) (lf 2056437)) (lf 3391845)) (node (node (lf 130303739076749) (lf 1044933528968298504) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967070875) (lf 8559982882616152113166) (lf 14967070875) (lf 14967070875)) (lf 17114833147) (lf 9328918558))) (node (node (node (lf 1155211) (lf 1116999922454822970) (lf 1155211) (lf 1155211)) (node (lf 16711622837) (lf 990906275217506384) (lf 16711622837) (lf 16711622837)) (node (lf 131407143297191) (lf 90170288537626) (lf 131407143297191) (lf 131407143297191)) (lf 3187075)) (node (node (lf 1261038683667202056) (lf 138550008840216) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 963883583311200390) (lf 103363220307976) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104127393965) (lf 1153024867290349628) (lf 139104127393965) (lf 139104127393965)) (lf 3522871)) (node (node (lf 99517413499013) (lf 9150620984139798331438) (lf 99517413499013) (lf 99517413499013)) (node (lf 14698602707) (lf 846753700323491852) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 9445777909713082318918) (lf 8121131093) (lf 8121131093)) (lf 3285391)) (node (node (lf 104465350049934) (lf 1044933529236733964) (lf 104465350049934) (lf 104465350049934)) (node (lf 1826911) (lf 103363622961166) (lf 1826911) (lf 1826911)) (lf 114852675792889672658419772) (lf 1026927928699289640))))) (node (node (node (node (node (lf 286725) (lf 1144021519011135528) (lf 286725) (lf 286725)) (node (lf 4362461225) (lf 806234502782550030) (lf 4362461225) (lf 4362461225)) (node (lf 53332690001951) (lf 9530015758) (lf 53332690001951) (lf 53332690001951)) (lf 141304224768221)) (node (node (lf 17985282052) (lf 117660831105088) (lf 17985282052) (lf 17985282052)) (node (lf 8254873627) (lf 1062963873282097232) (lf 8254873627) (lf 8254873627)) (node (lf 9076870067985174806694) (lf 10335322138) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3514795)) (node (node (lf 1270064576834289691) (lf 16107536414) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 7047012421) (lf 990866690986770440) (lf 7047012421) (lf 7047012421)) (node (lf 9298226494919463764140) (lf 120958896275516) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178813)) (node (node (lf 8412526040113757855906) (lf 131953475452980) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 51132995625029) (lf 936825693676273676) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564565) (lf 122059750096976) (lf 7852564565) (lf 7852564565)) (lf 3391859))) (node (node (node (lf 1335431) (lf 16107536451) (lf 1335431) (lf 1335431)) (node (lf 93091568025198314593337380) (lf 10335182874) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1585337444088922204) (lf 8707800029585975410702) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 9445872513900345000124)) (node (node (lf 14026924169) (lf 1035944475614822484) (lf 14026924169) (lf 14026924169)) (node (lf 1423205656064114740) (lf 15973376110) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 132506789404841) (lf 127553684439066) (lf 132506789404841) (lf 132506789404841)) (lf 3326223)) (node (node (lf 1810581) (lf 954858790057574446) (lf 1810581) (lf 1810581)) (node (lf 1925325) (lf 8560226073697495678984) (lf 1925325) (lf 1925325)) (node (lf 9372026984762366017742) (lf 990906273405468740) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3195211)) (node (node (lf 1384489) (lf 1144052852273938496) (lf 1384489) (lf 1384489)) (node (lf 52232641470535) (lf 8191291194421656813580) (lf 52232641470535) (lf 52232641470535)) (node (lf 974951) (lf 9445777915210640457808) (lf 974951) (lf 974951)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 131954482987054) (lf 2483200005) (lf 2483200005)) (node (lf 516135) (lf 1071960077420576828) (lf 516135) (lf 516135)) (node (lf 107598678076773038304280644) (lf 738671707312914452) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 9445881521099734106334)) (node (node (lf 7748434236364146507923) (lf 136352529055840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243487) (lf 8190984947447971807240) (lf 4228243487) (lf 4228243487)) (node (lf 7449960547) (lf 7674737337554715590692) (lf 7449960547) (lf 7449960547)) (lf 3195173)) (node (node (lf 10551960982613777367054) (lf 131953878990906) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1062970472298815628) (lf 6936615359831718608908) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1153054011731837136) (lf 1044957166320730180) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3293533)) (node (node (lf 828755251310133384) (lf 1466487) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6376087635) (lf 9445777877827245113356) (lf 6376087635) (lf 6376087635)) (node (lf 9445854497302812360888) (lf 130857722298476) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 13087014936))) (node (node (node (lf 13355786375) (lf 1116999922052169780) (lf 13355786375) (lf 13355786375)) (node (lf 4362543157) (lf 13288128563) (lf 4362543157) (lf 4362543157)) (node (lf 1892455) (lf 8781587009179482718228) (lf 1892455) (lf 1892455)) (lf 141304359002361)) (node (node (lf 2080563207) (lf 138554572365948) (lf 2080563207) (lf 2080563207)) (node (lf 1859779) (lf 84671522357256) (lf 1859779) (lf 1859779)) (node (lf 139104127639781) (lf 130852890460196) (lf 139104127639781) (lf 139104127639781)) (lf 3375413)) (node (node (lf 95119098552483) (lf 136355549380728) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040714439) (lf 8117261023746805940236) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 130855172161606) (lf 2023635) (lf 2023635)) (lf 3457383)) (node (node (lf 1062952877763625100) (lf 806222408020246540) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 68725987057755) (lf 738668408778031118) (lf 68725987057755) (lf 68725987057755)) (lf 17114816731) (lf 138551552344094)))) (node (node (node (node (lf 548871) (lf 107214464712756) (lf 548871) (lf 548871)) (node (lf 20401618984) (lf 936847138313863182) (lf 20401618984) (lf 20401618984)) (node (lf 69825364418591) (lf 1071934784022282254) (lf 69825364418591) (lf 69825364418591)) (lf 139105067049149)) (node (node (lf 1417357) (lf 126456924258368) (lf 1417357) (lf 1417357)) (node (lf 855787295844221082) (lf 14764925020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 57731273498665) (lf 7674737332057157451802) (lf 57731273498665) (lf 57731273498665)) (lf 3211529)) (node (node (lf 14698111123) (lf 94569275064360) (lf 14698111123) (lf 14698111123)) (node (lf 7047012361) (lf 1152996279988027400) (lf 7047012361) (lf 7047012361)) (node (lf 61029808201775) (lf 130854501072956) (lf 61029808201775) (lf 61029808201775)) (lf 3375425)) (node (node (lf 8412526040113757855876) (lf 131953878106170) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 64327135043605) (lf 1044912086343778316) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 140751448047696) (lf 16712114405) (lf 16712114405)) (lf 3252619))) (node (node (node (lf 1597579) (lf 138550008963196) (lf 1597579) (lf 1597579)) (node (lf 134702859493557) (lf 891811143516471332) (lf 134702859493557) (lf 134702859493557)) (node (lf 15504023779) (lf 122055320911886) (lf 15504023779) (lf 15504023779)) (lf 2089087)) (node (node (lf 1712269) (lf 1144030866671910996) (lf 1712269) (lf 1712269)) (node (lf 12685107373) (lf 1071977669606621276) (lf 12685107373) (lf 12685107373)) (node (lf 136904835899561) (lf 9445777885523826507802) (lf 136904835899561) (lf 136904835899561)) (lf 3424537)) (node (node (lf 12684796045) (lf 1116988376643207214) (lf 12684796045) (lf 12684796045)) (node (lf 1925327) (lf 120955406614536) (lf 1925327) (lf 1925327)) (node (lf 132507192107241) (lf 1071971067906097220) (lf 132507192107241) (lf 132507192107241)) (lf 3342667)) (node (node (lf 2751766537) (lf 138554572243040) (lf 2751766537) (lf 2751766537)) (node (lf 122609976631495) (lf 9445669791436188024844) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023655) (lf 122060555403356) (lf 2023655) (lf 2023655)) (lf 3383707))) (node (node (node (lf 10000343173) (lf 1144009972192886830) (lf 10000343173) (lf 10000343173)) (node (lf 1564857) (lf 557107) (lf 1564857) (lf 1564857)) (node (lf 128108474425509) (lf 936830091722784788) (lf 128108474425509) (lf 128108474425509)) (lf 9408965512754617893054)) (node (node (lf 46732801155093) (lf 139651063988320) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325167) (lf 7305550239107557474312) (lf 17114325167) (lf 17114325167)) (node (lf 16846266603) (lf 8781541981979301953572) (lf 16846266603) (lf 16846266603)) (lf 3375401)) (node (node (lf 811043) (lf 16107536448) (lf 811043) (lf 811043)) (node (lf 7449747535) (lf 78074720927756) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 1153052355081388100) (lf 958547) (lf 958547)) (lf 3375457)) (node (node (lf 3959808035) (lf 98415418048520) (lf 3959808035) (lf 3959808035)) (node (lf 8255135771) (lf 81373390077966) (lf 8255135771) (lf 8255135771)) (node (lf 2056315) (lf 8781650099156684619868) (lf 2056315) (lf 2056315)) (lf 138551552344088))) (node (node (node (lf 13355901063) (lf 107214866481210) (lf 13355901063) (lf 13355901063)) (node (lf 4362543145) (lf 1062958375723958342) (lf 4362543145) (lf 4362543145)) (node (lf 108203214755541699262988326) (lf 127553281785876) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 1157564759124410608)) (node (node (lf 117657878806662) (lf 1135043458626453624) (lf 117657878806662) (lf 117657878806662)) (node (lf 6912860231) (lf 7305649318299359805448) (lf 6912860231) (lf 6912860231)) (node (lf 132507057823917) (lf 8781713118765142343716) (lf 132507057823917) (lf 132507057823917)) (lf 3506485)) (node (node (lf 125905692565667) (lf 131953072799790) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714383) (lf 738667309266403340) (lf 16040714383) (lf 16040714383)) (node (lf 2056371) (lf 8707854103567829532742) (lf 2056371) (lf 2056371)) (lf 3195245)) (node (node (lf 7449468967) (lf 76973800456204) (lf 7449468967) (lf 7449468967)) (node (lf 1567320846489067610) (lf 8117306060842591354894) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 2072701) (lf 107213927809064)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087637568) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 417827) (lf 1044933529370951694) (lf 417827) (lf 417827)) (node (lf 122610177982670) (lf 8191246159524894654478) (lf 122610177982670) (lf 122610177982670)) (lf 141304224653533)) (node (node (lf 1215997190170861574) (lf 136352529055808) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1126004372998078618) (lf 15570108467) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8121032805) (lf 8781541976481743814682) (lf 8121032805) (lf 8121032805)) (lf 3244301)) (node (node (lf 1269909) (lf 8486285992607378423848) (lf 1269909) (lf 1269909)) (node (lf 7047094281) (lf 8191246156226359771144) (lf 7047094281) (lf 7047094281)) (node (lf 13503584176538449985582) (lf 13288128580) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3522881)) (node (node (lf 6912598055) (lf 16106913856) (lf 6912598055) (lf 6912598055)) (node (lf 12544308438262509764628) (lf 8117459182130410602508) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980549845) (lf 8781641085360360095824) (lf 16980549845) (lf 16980549845)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 810743599766863918) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702859460773) (lf 990882084149420068) (lf 134702859460773) (lf 134702859460773)) (node (lf 59930162520133) (lf 140747018862606) (lf 59930162520133) (lf 59930162520133)) (lf 141304358985967)) (node (node (lf 1812111379) (lf 1135024766928781398) (lf 1812111379) (lf 1812111379)) (node (lf 1135011022429913260) (lf 1153049059969204328) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1080992019110461608) (lf 891802890871013412) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3195163)) (node (node (lf 17044242358287) (lf 98967589748788) (lf 17044242358287) (lf 17044242358287)) (node (lf 1925339) (lf 130851011411976) (lf 1925339) (lf 1925339)) (node (lf 132507192074449) (lf 15570108484) (lf 132507192074449) (lf 132507192074449)) (lf 3342673)) (node (node (lf 89464347826474012186542088) (lf 1144052852273938528) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1108007568553951382) (lf 129751768203276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 140752253354076) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 11543863320))) (node (node (node (lf 1105927) (lf 107214463828020) (lf 1105927) (lf 1105927)) (node (lf 1466535) (lf 122052099473459) (lf 1466535) (lf 1466535)) (node (lf 134705812644005) (lf 1071938082557165588) (lf 134705812644005) (lf 134705812644005)) (lf 70927023841345)) (node (node (lf 12147925139) (lf 1135032463510175844) (lf 12147925139) (lf 12147925139)) (node (lf 4362575929) (lf 7305577260705321746440) (lf 4362575929) (lf 4362575929)) (node (lf 1941613) (lf 8191291207615796346916) (lf 1941613) (lf 1941613)) (lf 3244331)) (node (node (lf 1351717) (lf 1135023665873649748) (lf 1351717) (lf 1351717)) (node (lf 5302181903) (lf 8707502790911056789516) (lf 5302181903) (lf 5302181903)) (node (lf 679987) (lf 8560226107782356140102) (lf 679987) (lf 679987)) (lf 3514795)) (node (node (lf 163834346553378) (lf 936847137911209992) (lf 163834346553378) (lf 163834346553378)) (node (lf 14832853147) (lf 7305604285601620901902) (lf 14832853147) (lf 14832853147)) (lf 8389615675) (lf 102263909990430))) (node (node (node (lf 2751668233) (lf 107214866743354) (lf 2751668233) (lf 2751668233)) (node (lf 8120639529) (lf 13960110160) (lf 8120639529) (lf 8120639529)) (node (lf 131407277777063) (lf 738675005847797786) (lf 131407277777063) (lf 131407277777063)) (lf 141304291852528)) (node (node (lf 1261038683667218452) (lf 1144052856904466556) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 56630151012359) (lf 8781388844198808289288) (lf 56630151012359) (lf 56630151012359)) (node (lf 139104127590605) (lf 990895278289092668) (lf 139104127590605) (lf 139104127590605)) (lf 3424567)) (node (node (lf 125905692598437) (lf 1116988373153349678) (lf 125905692598437) (lf 125905692598437)) (node (lf 131955422773452) (lf 8117306059743079727116) (lf 131955422773452) (lf 131955422773452)) (node (lf 2007157) (lf 8707863110767084290118) (lf 2007157) (lf 2007157)) (lf 3342701)) (node (node (lf 7449468943) (lf 12013633548) (lf 7449468943) (lf 7449468943)) (node (lf 16980353243) (lf 9445471634152094990350) (lf 16980353243) (lf 16980353243)) (lf 70926889361469) (lf 107213658521640)))) (node (node (node (node (lf 1335429) (lf 13087637600) (lf 1335429) (lf 1335429)) (node (lf 1466531) (lf 9932529684) (lf 1466531) (lf 1466531)) (node (lf 70925010329693) (lf 114358739402766) (lf 70925010329693) (lf 70925010329693)) (lf 139104664395965)) (node (node (lf 927837190347636870) (lf 139651063988288) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 68723570860085) (lf 15839158380) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789404901) (lf 8191291202118238208026) (lf 132506789404901) (lf 132506789404901)) (lf 3162383)) (node (node (lf 14832328853) (lf 9150611973642008690728) (lf 14832328853) (lf 14832328853)) (node (lf 1486246157188972610) (lf 9445624753240890982408) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507192058031) (lf 1062958370958917700) (lf 132507192058031) (lf 132507192058031)) (lf 3260741)) (node (node (lf 15503532199) (lf 136355548954688) (lf 15503532199) (lf 15503532199)) (node (lf 1098999269653364884) (lf 8781541968785162420236) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 8781650092559614853200) (lf 16443416757) (lf 16443416757)) (lf 3187075))) (node (node (node (lf 4630585349) (lf 107214061174830) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759956) (lf 891816085010481203) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 59930430971941) (lf 8781650056275731136526) (lf 59930430971941) (lf 59930430971941)) (lf 141304358887615)) (node (node (lf 10403094675) (lf 16107266144) (lf 10403094675) (lf 10403094675)) (node (lf 8523358271) (lf 1153052358504087662) (lf 8523358271) (lf 8523358271)) (node (lf 7449976939) (lf 999889283538518052) (lf 7449976939) (lf 7449976939)) (lf 3359007)) (node (node (lf 52231030431759) (lf 1135006073687605300) (lf 52231030431759) (lf 52231030431759)) (node (lf 14832771277) (lf 9445723832432693313544) (lf 14832771277) (lf 14832771277)) (node (lf 141303419347153) (lf 999920069864292420) (lf 141303419347153) (lf 141303419347153)) (lf 3359063)) (node (node (lf 101716168319113) (lf 1117024664419237990) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376104027) (lf 8781641047976964751372) (lf 6376104027) (lf 6376104027)) (node (lf 141303956283625) (lf 140752387571806) (lf 141303956283625) (lf 141303956283625)) (lf 107214866432024))) (node (node (node (lf 4764852231) (lf 1026927929504596020) (lf 4764852231) (lf 4764852231)) (node (lf 2023615) (lf 936857579513495603) (lf 2023615) (lf 2023615)) (node (lf 1062977070778040484) (lf 8781541973183208931348) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 70926889590881)) (node (node (lf 1237015) (lf 1135033563021803622) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 6051225685288554807304) (lf 565315) (lf 565315)) (node (lf 1639378441399517284) (lf 120957285662756) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3211569)) (node (node (lf 10773132748219717271556) (lf 136350985551968) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14027448519) (lf 81373255860236) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 120959567364166) (lf 2007267) (lf 2007267)) (lf 3457381)) (node (node (lf 130304812884109) (lf 1112516660436992008) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698569883) (lf 8707556835206096961550) (lf 14698569883) (lf 14698569883)) (lf 16980599019) (lf 13087014942))) (node (node (node (lf 1171595) (lf 1135009370007896122) (lf 1171595) (lf 1171595)) (node (lf 16711622825) (lf 999913478498795600) (lf 16711622825) (lf 16711622825)) (node (lf 9076870068535266394310) (lf 8707601877799440515098) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227907)) (node (node (lf 1269787) (lf 16106651672) (lf 1269787) (lf 1269787)) (node (lf 1035941177349128326) (lf 8560136001704948105224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9298240007368016167116) (lf 108864268189756) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3359035)) (node (node (lf 125906229502117) (lf 1135039059170656302) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430134419) (lf 7305757406889440149516) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 8781713137456840015942) (lf 8121131061) (lf 8121131061)) (lf 3309935)) (node (node (lf 130854635823270) (lf 1044912087350706188) (lf 130854635823270) (lf 130854635823270)) (node (lf 53332690034775) (lf 8560136005003482988558) (lf 53332690034775) (lf 53332690034775)) (lf 114852675792889672658288700) (lf 1035935127954047016))))) (node (node (node (node (node (lf 548869) (lf 95669055479854) (lf 548869) (lf 548869)) (node (lf 167130062766120) (lf 846775145766289422) (lf 167130062766120) (lf 167130062766120)) (node (lf 69825498701855) (lf 990869989521653774) (lf 69825498701855) (lf 69825498701855)) (lf 141304224768189)) (node (node (lf 2195469) (lf 9328918592) (lf 2195469) (lf 2195469)) (node (lf 94905178124558541550665754) (lf 1062963869255565392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 990876586591420442) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 1270064576834265106) (lf 138550008840222) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4765294601) (lf 999873890375729160) (lf 4765294601) (lf 4765294601)) (node (lf 9298240007367613317292) (lf 122058407919676) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3277117)) (node (node (lf 8412490009117514285188) (lf 131953475715124) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734814781461) (lf 9395798028) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564533) (lf 127557308317776) (lf 7852564533) (lf 7852564533)) (lf 3424627))) (node (node (node (lf 1597575) (lf 16107724972) (lf 1597575) (lf 1597575)) (node (lf 93091568025198314593337364) (lf 10335739930) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1585337444088922192) (lf 8781587005880947834894) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 9445872513899808129212)) (node (node (lf 1712271) (lf 131955624009812) (lf 1712271) (lf 1712271)) (node (lf 1423205656265465908) (lf 15972884590) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 136904835915945) (lf 129752707727386) (lf 136904835915945) (lf 136904835915945)) (lf 3227925)) (node (node (lf 1548429) (lf 95669055127598) (lf 1548429) (lf 1548429)) (node (lf 1679499) (lf 8707800026287440527368) (lf 1679499) (lf 1679499)) (node (lf 8855513644349823500462) (lf 999913472794427460) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244363)) (node (node (lf 2751782949) (lf 1135039061720793172) (lf 2751782949) (lf 2751782949)) (node (lf 47834326425623) (lf 8560226075896518934540) (lf 47834326425623) (lf 47834326425623)) (node (lf 974935) (lf 8781713142954398154832) (lf 974935) (lf 974935)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 1116999921649516590) (lf 4630683653) (lf 4630683653)) (node (lf 319511) (lf 108856349327411) (lf 319511) (lf 319511)) (node (lf 107598678076773038304280612) (lf 7305649324896429572116) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 9445881521099734106302)) (node (node (lf 1220629) (lf 138547794247776) (lf 1220629) (lf 1220629)) (node (lf 8523341855) (lf 6051171642093026263048) (lf 8523341855) (lf 8523341855)) (node (lf 909419) (lf 108862657576996) (lf 909419) (lf 909419)) (lf 3227941)) (node (node (lf 1335331) (lf 1135009372222488634) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 639588117464072204) (lf 1695823) (lf 1695823)) (node (lf 1153054011731804368) (lf 1071978764487606340) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3342685)) (node (node (lf 1044928033423917192) (lf 806221308240166920) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8255168603) (lf 9445804899425009385484) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315284664) (lf 140753327095916) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 125357412614168))) (node (node (node (lf 10134610055) (lf 1135014320561684532) (lf 10134610055) (lf 10134610055)) (node (lf 3825639465) (lf 13289021510) (lf 3825639465) (lf 3825639465)) (node (lf 61029942616135) (lf 9445669795834234535956) (lf 61029942616135) (lf 61029942616135)) (lf 141304359002353)) (node (node (lf 5838725143) (lf 138554572824700) (lf 5838725143) (lf 5838725143)) (node (lf 6778691653) (lf 8559982879317617229832) (lf 6778691653) (lf 6778691653)) (node (lf 139104127639725) (lf 140748495257636) (lf 139104127639725) (lf 139104127639725)) (lf 3391797)) (node (node (lf 99517145063587) (lf 138554572636284) (lf 99517145063587) (lf 99517145063587)) (node (lf 13893165199) (lf 8559982881516640485388) (lf 13893165199) (lf 13893165199)) (node (lf 2023603) (lf 140750776959046) (lf 2023603) (lf 2023603)) (lf 3506535)) (node (node (lf 1433647) (lf 806234502648332300) (lf 1433647) (lf 1433647)) (node (lf 68725987057749) (lf 7305649321597894688782) (lf 68725987057749) (lf 68725987057749)) (lf 17114816699) (lf 139647305891870)))) (node (node (node (node (lf 286739) (lf 102266125246522) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 9529876494) (lf 1466419) (lf 1466419)) (node (lf 105785658228184424664186958) (lf 7674737325460087685134) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719085)) (node (node (lf 1171471) (lf 16107266112) (lf 1171471) (lf 1171471)) (node (lf 1126004373065261234) (lf 14899634270) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8121032807) (lf 108861986488346) (lf 8121032807) (lf 8121032807)) (lf 3227913)) (node (node (lf 14698373275) (lf 131952939434024) (lf 14698373275) (lf 14698373275)) (node (lf 7047094341) (lf 7674737322161552801800) (lf 7047094341) (lf 7047094341)) (node (lf 13503584176538450182222) (lf 140750105870396) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3408193)) (node (node (lf 2751782947) (lf 131953878368314) (lf 2751782947) (lf 2751782947)) (node (lf 12544308438262509879364) (lf 1071933684510654476) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114389) (lf 8191345275000580702288) (lf 16712114389) (lf 16712114389)) (lf 3375481))) (node (node (node (lf 1335443) (lf 138551552737404) (lf 1335443) (lf 1335443)) (node (lf 101716973625493) (lf 891802894159364132) (lf 101716973625493) (lf 101716973625493)) (node (lf 15772475619) (lf 127552879132686) (lf 15772475619) (lf 15772475619)) (lf 70927023726687)) (node (node (lf 1712265) (lf 117660831187030) (lf 1712265) (lf 1712265)) (node (lf 12685058221) (lf 1071978769118249054) (lf 12685058221) (lf 12685058221)) (node (lf 136905372803241) (lf 8781713113267584204826) (lf 136905372803241) (lf 136905372803241)) (lf 3490073)) (node (node (lf 14832607381) (lf 1135002775152721966) (lf 14832607381) (lf 14832607381)) (node (lf 1695883) (lf 122054918258696) (lf 1695883) (lf 1695883)) (node (lf 141303419363565) (lf 1153035862406725700) (lf 141303419363565) (lf 141303419363565)) (lf 3178833)) (node (node (lf 7046766629) (lf 139654083887200) (lf 7046766629) (lf 7046766629)) (node (lf 118211661586583) (lf 120955675049996) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 127558113624156) (lf 2023639) (lf 2023639)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 1144021519413788718) (lf 11074084997) (lf 11074084997)) (node (lf 1515687) (lf 1466436) (lf 1515687) (lf 1515687)) (node (lf 130307497681061) (lf 9932668948) (lf 130307497681061) (lf 130307497681061)) (lf 2105473)) (node (node (lf 10182836929063844724740) (lf 1035953271707844708) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 139650796044462) (lf 78074452492296) (lf 139650796044462) (lf 139650796044462)) (node (lf 16040943843) (lf 9445624768634053771300) (lf 16040943843) (lf 16040943843)) (lf 3457321)) (node (node (lf 11208532131) (lf 138550008840256) (lf 11208532131) (lf 11208532131)) (node (lf 5436465167) (lf 8117206980551277395980) (lf 5436465167) (lf 5436465167)) (node (lf 1007715) (lf 114362497499206) (lf 1007715) (lf 1007715)) (lf 3408225)) (node (node (lf 163831125229602) (lf 891787497708085256) (lf 163831125229602) (lf 163831125229602)) (node (lf 14967087323) (lf 9445399576558056931342) (lf 14967087323) (lf 14967087323)) (node (lf 8523849851) (lf 9445777921807710224476) (lf 8523849851) (lf 8523849851)) (lf 11543863326))) (node (node (node (lf 13356032135) (lf 954870335869190202) (lf 13356032135) (lf 13356032135)) (node (lf 4362543129) (lf 1071965574978715718) (lf 4362543129) (lf 4362543129)) (node (lf 131407277777123) (lf 129752305074196) (lf 131407277777123) (lf 131407277777123)) (lf 1157564759124410608)) (node (node (lf 31337759285257) (lf 1144050654123114616) (lf 31337759285257) (lf 31337759285257)) (node (lf 6912925767) (lf 90169080578056) (lf 6912925767) (lf 6912925767)) (node (lf 139104396091597) (lf 9445804912619148918820) (lf 139104396091597) (lf 139104396091597)) (lf 3522869)) (node (node (lf 125906229436579) (lf 1116988373153087534) (lf 125906229436579) (lf 125906229436579)) (node (lf 8781650092566125265038) (lf 7305649320498383061004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859763) (lf 8781641079862801956934) (lf 1859763) (lf 1859763)) (lf 3244397)) (node (node (lf 7449468943) (lf 891811141905858572) (lf 7449468943) (lf 7449468943)) (node (lf 1567320846287716436) (lf 8191093037137563779086) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 68727732019261) (lf 783718703467708456)))) (node (node (node (node (lf 1106053) (lf 116559776407636) (lf 1106053) (lf 1106053)) (node (lf 417811) (lf 1062947927880466446) (lf 417811) (lf 417811)) (node (lf 139652943790286) (lf 8707754993589701623822) (lf 139652943790286) (lf 139652943790286)) (lf 141304224653501)) (node (node (lf 1216014782356905990) (lf 138547794247744) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1548349) (lf 15570722920) (lf 1548349) (lf 1548349)) (node (lf 66527500738601) (lf 9445624763136495632410) (lf 66527500738601) (lf 66527500738601)) (lf 3260685)) (node (node (lf 1269901) (lf 9150368779262130241576) (lf 1269901) (lf 1269901)) (node (lf 745551) (lf 8560181037701221892104) (lf 745551) (lf 745551)) (node (lf 13503584176538181550126) (lf 990900775847247940) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3547567)) (node (node (lf 6912532487) (lf 136347495694400) (lf 6912532487) (lf 6912532487)) (node (lf 134705007206549) (lf 8191246158425383026700) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549813) (lf 9445723872015111913552) (lf 16980549813) (lf 16980549813)) (lf 3473785))) (node (node (node (lf 1089541) (lf 878300895061114926) (lf 1089541) (lf 1089541)) (node (lf 134702322458773) (lf 1062947929356861476) (lf 134702322458773) (lf 134702322458773)) (node (lf 59930162520101) (lf 8191345238716696985614) (lf 59930162520101) (lf 59930162520101)) (lf 141304358985951)) (node (node (lf 1812127763) (lf 1144031966183538774) (lf 1812127763) (lf 1812127763)) (node (lf 4362592315) (lf 1071986465699643500) (lf 4362592315) (lf 4362592315)) (node (lf 1117020816129425576) (lf 936838887815807012) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244315)) (node (node (lf 34636696870927) (lf 954862088592457780) (lf 34636696870927) (lf 34636696870927)) (node (lf 1794187) (lf 140746616209416) (lf 1794187) (lf 1794187)) (node (lf 141303419363537) (lf 15838576708) (lf 141303419363537) (lf 141303419363537)) (lf 3391829)) (node (node (lf 92919941079177) (lf 1080990369707769956) (lf 92919941079177) (lf 92919941079177)) (node (lf 1108003719927611542) (lf 130851279847436) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 13872528070710259515448) (lf 127558247841886) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 13087637528))) (node (node (node (lf 1006706695) (lf 954870335466537012) (lf 1006706695) (lf 1006706695)) (node (lf 1466519) (lf 127555362160708) (lf 1466519) (lf 1466519)) (node (lf 134706081079461) (lf 7674737328758622568468) (lf 134706081079461) (lf 134706081079461)) (lf 70927023808609)) (node (node (lf 14295408787) (lf 1144039662764933220) (lf 14295408787) (lf 14295408787)) (node (lf 8657575997) (lf 7674512142180183867400) (lf 8657575997) (lf 8657575997)) (node (lf 68726792478821) (lf 8560226089090658467876) (lf 68726792478821) (lf 68726792478821)) (lf 3309867)) (node (node (lf 29139809902627) (lf 125355869110368) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449862223) (lf 8781289767206029213708) (lf 7449862223) (lf 7449862223)) (node (lf 111830139851395718072385586) (lf 8707800060372300988486) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539297)) (node (node (lf 103915460010125) (lf 9127223304) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967070931) (lf 7674539167076483022862) (lf 14967070931) (lf 14967070931)) (lf 8523833435) (lf 116561319460894))) (node (node (node (lf 9740061028098481635332) (lf 1026927929907249210) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8120639513) (lf 13959618640) (lf 8120639513) (lf 8120639513)) (node (lf 128108608413863) (lf 7305649328194964455450) (lf 128108608413863) (lf 128108608413863)) (lf 141304157634800)) (node (node (lf 10330428896601853558792) (lf 11543511064) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 127008023044231) (lf 9445471630853560107016) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127590573) (lf 1044938474622844988) (lf 139104127590573) (lf 139104127590573)) (lf 3473719)) (node (node (lf 125906229469349) (lf 8486529190285791756334) (lf 125906229469349) (lf 125906229469349)) (node (lf 5839167571) (lf 8191093036038052151308) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 8781650087062056714310) (lf 8389599349) (lf 8389599349)) (lf 3162479)) (node (node (lf 131403384938639) (lf 990868890009886732) (lf 131403384938639) (lf 131403384938639)) (node (lf 16980353237) (lf 846754799835119630) (lf 16980353237) (lf 16980353237)) (lf 68727329366077) (lf 954870334661230632)))) (node (node (node (node (lf 1597573) (lf 125357413204068) (lf 1597573) (lf 1597573)) (node (lf 1466515) (lf 9933086740) (lf 1466515) (lf 1466515)) (node (lf 70925010329681) (lf 8117504219226196017166) (lf 70925010329681) (lf 70925010329681)) (lf 139104127525053)) (node (node (lf 1171597) (lf 963886881576763476) (lf 1171597) (lf 1171597)) (node (lf 68723839311925) (lf 15838666860) (lf 68723839311925) (lf 68723839311925)) (node (lf 136904835916005) (lf 8707800036183045177370) (lf 136904835916005) (lf 136904835916005)) (lf 3211535)) (node (node (lf 14832607387) (lf 9150620980841263448104) (lf 14832607387) (lf 14832607387)) (node (lf 1695949) (lf 114358336749576) (lf 1695949) (lf 1695949)) (node (lf 140203907735759) (lf 1071965570347876420) (lf 140203907735759) (lf 140203907735759)) (lf 3293509)) (node (node (lf 11745419399) (lf 138554572243008) (lf 11745419399) (lf 11745419399)) (node (lf 134154714497172) (lf 9445624755439914237964) (lf 134154714497172) (lf 134154714497172)) (node (lf 9298276040562678857908) (lf 9445732879214366670928) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 954870335063883822) (lf 1409392645) (lf 1409392645)) (node (lf 9002839869819446395028) (lf 891816088298897468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 57731139018789) (lf 9445777878926756741134) (lf 57731139018789) (lf 57731139018789)) (lf 141304358756543)) (node (node (lf 14161191059) (lf 16106913859) (lf 14161191059) (lf 14161191059)) (node (lf 4228341807) (lf 7305541231908302716936) (lf 4228341807) (lf 4228341807)) (node (lf 7315742819) (lf 1062939679261229092) (lf 7315742819) (lf 7315742819)) (lf 3440927)) (node (node (lf 10551816850382935736334) (lf 1144013272942362676) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15906513101) (lf 8560289124092278980616) (lf 15906513101) (lf 15906513101)) (node (lf 141303419314385) (lf 1044956066809086020) (lf 141303419314385) (lf 141303419314385)) (lf 3490135)) (node (node (lf 128105521160357) (lf 1135043461646352504) (lf 128105521160357) (lf 128105521160357)) (node (lf 6241869907) (lf 8781650055176219508748) (lf 6241869907) (lf 6241869907)) (node (lf 136905641238713) (lf 129757942218856) (lf 136905641238713) (lf 136905641238713)) (lf 13086752792))) (node (node (node (lf 9597689991) (lf 1035935128759353396) (lf 9597689991) (lf 9597689991)) (node (lf 1368215) (lf 936857586157355078) (lf 1368215) (lf 1368215)) (node (lf 1099005867797004452) (lf 9445624759837960749076) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 70926889590849)) (node (node (lf 2080579607) (lf 1144040762276560998) (lf 2080579607) (lf 2080579607)) (node (lf 581699) (lf 6936669400828223897608) (lf 581699) (lf 581699)) (node (lf 200119438647396) (lf 122056797306916) (lf 200119438647396) (lf 200119438647396)) (lf 3244337)) (node (node (lf 10773348921001831055364) (lf 138550008840288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14966989007) (lf 693631312992616460) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 122059079008326) (lf 2007251) (lf 2007251)) (lf 3539301)) (node (node (lf 103365704188044) (lf 1062947927477813256) (lf 103365704188044) (lf 103365704188044)) (node (lf 16846119067) (lf 8781343811501069385742) (lf 16846119067) (lf 16846119067)) (lf 16980599003) (lf 125357412614174))) (node (node (node (lf 1269899) (lf 1135014320964337722) (lf 1269899) (lf 1269899)) (node (lf 136351858458792) (lf 1112511167710609488) (lf 136351858458792) (lf 136351858458792)) (node (lf 9076870068535266394278) (lf 103364428267546) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3252619)) (node (node (lf 32437673615379) (lf 98967589650462) (lf 32437673615379) (lf 32437673615379)) (node (lf 1035945575395639430) (lf 891787497708224520) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9298240007368016167084) (lf 8560181066288524214332) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3391803)) (node (node (lf 125905692565637) (lf 837768493180338228) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569875) (lf 103363488743436) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 9445795924111591833670) (lf 8389566565) (lf 8389566565)) (lf 3342703)) (node (node (lf 130853629116558) (lf 1062947927746248716) (lf 130853629116558) (lf 130853629116558)) (node (lf 69825498701915) (lf 8781496933888400261134) (lf 69825498701915) (lf 69825498701915)) (lf 114852675792889672121417788) (lf 131954482937896))))) (node (node (node (node (node (lf 155655) (lf 107214062059566) (lf 155655) (lf 155655)) (node (lf 20401471528) (lf 98415820701710) (lf 20401471528) (lf 20401471528)) (node (lf 69825364451415) (lf 999877188910612494) (lf 69825364451415) (lf 69825364451415)) (lf 139105067180253)) (node (node (lf 17985282052) (lf 13087014976) (lf 17985282052) (lf 17985282052)) (node (lf 138001528627387) (lf 1071971072536854608) (lf 138001528627387) (lf 138001528627387)) (node (lf 66527500755045) (lf 999883785980379162) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 10404369013426501148690) (lf 16106651678) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 7047094343) (lf 1044909887320522760) (lf 7047094343) (lf 7047094343)) (node (lf 1957999) (lf 127555966140476) (lf 1957999) (lf 1957999)) (lf 3309885)) (node (node (lf 8412526037914533249156) (lf 1135006070466150452) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 64327672045637) (lf 990868890010025996) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852433461) (lf 129756331606096) (lf 7852433461) (lf 7852433461)) (lf 3506547))) (node (node (node (lf 1204363) (lf 136350985707640) (lf 1204363) (lf 1204363)) (node (lf 93091568007182266614972436) (lf 98417297096740) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6913040483) (lf 9445669792535699652622) (lf 6913040483) (lf 6913040483)) (lf 9335178535360133824700)) (node (node (lf 1155209) (lf 1117009268907638868) (lf 1155209) (lf 1155209)) (node (lf 12685107381) (lf 17180917879) (lf 12685107381) (lf 12685107381)) (node (lf 136905372803301) (lf 130852219371546) (lf 136905372803301) (lf 136905372803301)) (lf 3375385)) (node (node (lf 1810573) (lf 1035923583350390830) (lf 1810573) (lf 1810573)) (node (lf 1695939) (lf 8781587002582412951560) (lf 1695939) (lf 1695939)) (node (lf 9372026984762365821102) (lf 1044949469739221060) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3260747)) (node (node (lf 2751782921) (lf 131956696973408) (lf 2751782921) (lf 2751782921)) (node (lf 12618104422856248672278) (lf 8707800028486463782924) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040055) (lf 9445795929609149972560) (lf 2040055) (lf 2040055)) (lf 3539325))) (node (node (node (lf 4630814725) (lf 1135002772938129454) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123072213014) (lf 108863664209988) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 107598678058756990325784612) (lf 90169885884436) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 9445881521099733975230)) (node (node (lf 29138736029715) (lf 138551552344160) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819325103) (lf 6936615357632695353352) (lf 12819325103) (lf 12819325103)) (node (lf 16040960235) (lf 8117459195324550135844) (lf 16040960235) (lf 16040960235)) (lf 3309861)) (node (node (lf 303139) (lf 116559775957056) (lf 303139) (lf 303139)) (node (lf 5436465223) (lf 7305550241306580729868) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011597586640) (lf 1071984262045827140) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3162463)) (node (node (lf 1044936279962468488) (lf 806222407751811080) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6376087579) (lf 5682263785514463297550) (lf 6376087579) (lf 6376087579)) (node (lf 1121531563521933496) (lf 140753461313646) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 16107724824))) (node (node (node (lf 11208351879) (lf 1144021519816441908) (lf 11208351879) (lf 11208351879)) (node (lf 3825639449) (lf 13288529990) (lf 3825639449) (lf 3825639449)) (node (lf 108203214782563847118798918) (lf 120956211920916) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 141304358969585)) (node (node (lf 14429642899) (lf 139654084452478) (lf 14429642899) (lf 14429642899)) (node (lf 11953940565910645915652) (lf 6936714436824497684488) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091621) (lf 8707863092075386617892) (lf 139104396091621) (lf 139104396091621)) (lf 3424565)) (node (node (lf 125905424130211) (lf 139654084264062) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040845519) (lf 8707556834106585333772) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 8191345269503022563398) (lf 2056419) (lf 2056419)) (lf 3539303)) (node (node (lf 385039) (lf 76970377764876) (lf 385039) (lf 385039)) (node (lf 12839492374438441861204) (lf 7674584203072756809742) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846119099) (lf 139651063988254)))) (node (node (node (node (lf 548883) (lf 107214867365946) (lf 548883) (lf 548883)) (node (lf 434227) (lf 12013649934) (lf 434227) (lf 434227)) (node (lf 140202699612375) (lf 108861181181966) (lf 140202699612375) (lf 140202699612375)) (lf 141304224719069)) (node (node (lf 25840603750407) (lf 16107724864) (lf 25840603750407) (lf 25840603750407)) (node (lf 9224227824150620029082) (lf 14899142750) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66527500754985) (lf 8117459189826991996954) (lf 66527500754985) (lf 66527500754985)) (lf 3178765)) (node (node (lf 120409073868947) (lf 783718698434543656) (lf 120409073868947) (lf 120409073868947)) (node (lf 5436383241) (lf 108860778528776) (lf 5436383241) (lf 5436383241)) (node (lf 13503584176538450182190) (lf 8560280145480326545468) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3440961)) (node (node (lf 6912548903) (lf 1135009369001033786) (lf 6912548903) (lf 6912548903)) (node (lf 12544200348022960848916) (lf 7674737324360576057356) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712114357) (lf 8560280156475442823248) (lf 16712114357) (lf 16712114357)) (lf 3408249))) (node (node (node (lf 1597587) (lf 139649520590974) (lf 1597587) (lf 1597587)) (node (lf 134702591025317) (lf 936847139790258212) (lf 134702591025317) (lf 134702591025317)) (node (lf 8634112179769926238370) (lf 129751902421006) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 115457138711704186634747966)) (node (node (lf 114358739894408) (lf 1026938375871692886) (lf 114358739894408) (lf 114358739894408)) (node (lf 16980091061) (lf 1062977067421630568) (lf 16980091061) (lf 16980091061)) (node (lf 1117024664621465828) (lf 846766894463025188) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3522841)) (node (node (lf 14832607373) (lf 1144009974407479342) (lf 14832607373) (lf 14832607373)) (node (lf 1794243) (lf 127552476479496) (lf 1794243) (lf 1794243)) (node (lf 132507192107217) (lf 14764703812) (lf 132507192107217) (lf 132507192107217)) (lf 3211601)) (node (node (lf 57727112224777) (lf 1135043453861691488) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609976533143) (lf 122055186694156) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 129757136912476) (lf 2039929) (lf 2039929)) (lf 11543863363))) (node (node (node (lf 11074117765) (lf 837768496066019380) (lf 11074117765) (lf 11074117765)) (node (lf 1515671) (lf 974916) (lf 1515671) (lf 1515671)) (node (lf 134706081112293) (lf 990873288056537108) (lf 134706081112293) (lf 134706081112293)) (lf 70927023841401)) (node (node (lf 10182981044251920580612) (lf 131956697751652) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362592317) (lf 8559928836122088685576) (lf 4362592317) (lf 4362592317)) (node (lf 16846282987) (lf 114360215797796) (lf 16846282987) (lf 16846282987)) (lf 3162411)) (node (node (lf 15235063971) (lf 139649520484416) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 8190993956846249820172) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 8117504250012521594950) (lf 1007699) (lf 1007699)) (lf 3440993)) (node (node (lf 163834346455074) (lf 891811141637423112) (lf 163834346455074) (lf 163834346455074)) (node (lf 14832853203) (lf 6936669404126758780942) (lf 14832853203) (lf 14832853203)) (node (lf 8389615723) (lf 9445777922907221852254) (lf 8389615723) (lf 8389615723)) (lf 95666840125470))) (node (node (node (lf 7305658333200028598407) (lf 963877535123947578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8120705081) (lf 1153030368271532102) (lf 8120705081) (lf 8120705081)) (node (lf 128108608643271) (lf 130851816718356) (lf 128108608643271) (lf 128108608643271)) (lf 141304291885304)) (node (node (lf 10330428896601853558792) (lf 1144050657881211000) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 5839052807) (lf 8117306057544056471560) (lf 5839052807) (lf 5839052807)) (node (lf 139104396091565) (lf 891816085010546748) (lf 139104396091565) (lf 139104396091565)) (lf 3359031)) (node (node (lf 99517413531813) (lf 1080980470479093806) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712209) (lf 7674584201973245181964) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 9445723866517553774662) (lf 1728691) (lf 1728691)) (lf 3260781)) (node (node (lf 3154436111) (lf 936847138179645452) (lf 3154436111) (lf 3154436111)) (node (lf 1567320846489067604) (lf 8707601871202370748430) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 70926889492573) (lf 878300894658461736)))) (node (node (node (node (lf 1138821) (lf 116561320181844) (lf 1138821) (lf 1138821)) (node (lf 1482931) (lf 1071955127135223822) (lf 1482931) (lf 1482931)) (node (lf 1144036915530088654) (lf 8781541969884674048014) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 139104664527069)) (node (node (lf 1216014783430647814) (lf 138551552344128) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 35738222026805) (lf 15570231400) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258153) (lf 114359544709146) (lf 7047258153) (lf 7047258153)) (lf 3293453)) (node (node (lf 1548443) (lf 8486529186987256873000) (lf 1548443) (lf 1548443)) (node (lf 876623) (lf 8707754990291166740488) (lf 876623) (lf 876623)) (node (lf 140203907735787) (lf 999907975236206660) (lf 140203907735787) (lf 140203907735787)) (lf 3195205)) (node (node (lf 11342766243) (lf 138546787385408) (lf 11342766243) (lf 11342766243)) (node (lf 134155184283858) (lf 8560181039900245147660) (lf 134155184283858) (lf 134155184283858)) (node (lf 16443547861) (lf 8560289163674697580624) (lf 16443547861) (lf 16443547861)) (lf 3506553))) (node (node (node (lf 872488965) (lf 837765197531136046) (lf 872488965) (lf 872488965)) (node (lf 6936804533563976614036) (lf 1071955128611618852) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 55531981545509) (lf 8560280120191559106574) (lf 55531981545509) (lf 55531981545509)) (lf 141304358985919)) (node (node (lf 5570256915) (lf 125357412614240) (lf 5570256915) (lf 5570256915)) (node (lf 4362592303) (lf 1112519965682810988) (lf 4362592303) (lf 4362592303)) (node (lf 1117024664621449384) (lf 11006410788) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3277083)) (node (node (lf 52228882915343) (lf 98967590010932) (lf 52228882915343) (lf 52228882915343)) (node (lf 1925259) (lf 8191345235418162102280) (lf 1925259) (lf 1925259)) (node (lf 141303419347177) (lf 15972810820) (lf 141303419347177) (lf 141303419347177)) (lf 3473749)) (node (node (lf 128104447402149) (lf 9150621013826612281444) (lf 128104447402149) (lf 128104447402149)) (node (lf 1108007568553853078) (lf 140746884644876) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872496543863466164280) (lf 129757271130206) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 95666840125464))) (node (node (node (lf 1543626759) (lf 98965375418420) (lf 1543626759) (lf 1543626759)) (node (lf 1564839) (lf 130853897093188) (lf 1564839) (lf 1564839)) (node (lf 1099008067021611234) (lf 108861583835156) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 70927023808577)) (node (node (lf 14295670933) (lf 131956831969382) (lf 14295670933) (lf 14295670933)) (node (lf 11806492703664705601592) (lf 81372987424776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 200118431989860) (lf 8707800041680603316260) (lf 200118431989860) (lf 200118431989860)) (lf 3326251)) (node (node (lf 55528894275619) (lf 126455380754528) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989263) (lf 9445372553860781031436) (lf 6375989263) (lf 6375989263)) (node (lf 2023669) (lf 8781587036667273412678) (lf 2023669) (lf 2023669)) (lf 3375461)) (node (node (lf 130304812884133) (lf 12013600776) (lf 130304812884133) (lf 130304812884133)) (node (lf 16846151899) (lf 84671925010446) (lf 16846151899) (lf 16846151899)) (lf 8523833403) (lf 117660831105054))) (node (node (node (lf 92368171745412) (lf 1035935129162006586) (lf 92368171745412) (lf 92368171745412)) (node (lf 12416622761) (lf 990906273405468723) (lf 12416622761) (lf 12416622761)) (node (lf 131407143526599) (lf 7674584209669826576410) (lf 131407143526599) (lf 131407143526599)) (lf 3162371)) (node (node (lf 1261038683667218440) (lf 16107536408) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1035945575865442498) (lf 846751501300236296) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 130307497500845) (lf 1071960072789721148) (lf 130307497500845) (lf 130307497500845)) (lf 3506487)) (node (node (lf 125905424130181) (lf 9150611976940543574062) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430150867) (lf 8781388846397831544844) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 8707908146763358076998) (lf 8121131109) (lf 8121131109)) (lf 3211631)) (node (node (lf 131404458745999) (lf 1044912086343639052) (lf 131404458745999) (lf 131404458745999)) (node (lf 1135028616763703500) (lf 7305757407988951777294) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 68726792364093) (lf 107213658783784)))) (node (node (node (node (lf 1138823) (lf 126456924831846) (lf 1138823) (lf 1138823)) (node (lf 1482805) (lf 891797393312735258) (lf 1482805) (lf 1482805)) (node (lf 70925010313297) (lf 8191291195521168441358) (lf 70925010313297) (lf 70925010313297)) (lf 9445872513900345131228)) (node (node (lf 14026924173) (lf 116561319559252) (lf 14026924173) (lf 14026924173)) (node (lf 1423172670715281460) (lf 16577822828) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 128108608659625) (lf 8781587012478017601562) (lf 128108608659625) (lf 128108608659625)) (lf 3244303)) (node (node (lf 1220749) (lf 1117024660258488360) (lf 1220749) (lf 1220749)) (node (lf 1679555) (lf 8117504215927661133832) (lf 1679555) (lf 1679555)) (node (lf 140203907735727) (lf 1153030364848504900) (lf 140203907735727) (lf 140203907735727)) (lf 3342661)) (node (node (lf 15503581351) (lf 139654083887168) (lf 15503581351) (lf 15503581351)) (node (lf 1098999269653364884) (lf 114358605185036) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 991351) (lf 8707908152260916215888) (lf 991351) (lf 991351)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 107214061436974) (lf 2483134469) (lf 2483134469)) (node (lf 466983) (lf 12617441340) (lf 466983) (lf 466983)) (node (lf 64328745918533) (lf 9445804900524521013262) (lf 64328745918533) (lf 64328745918533)) (lf 140204578824415)) (node (node (lf 10403111059) (lf 16107724896) (lf 10403111059) (lf 10403111059)) (node (lf 4228341791) (lf 7674476113383164837896) (lf 4228341791) (lf 4228341791)) (node (lf 8255283307) (lf 1071946878650187812) (lf 8255283307) (lf 8255283307)) (lf 3490079)) (node (node (lf 10551960982613777399830) (lf 102266124632122) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15906611405) (lf 9445732839631948070920) (lf 15906611405) (lf 15906611405)) (node (lf 1153054011731837160) (lf 1062970465587003460) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3195229)) (node (node (lf 128104447385737) (lf 1144050660901109880) (lf 128104447385737) (lf 128104447385737)) (node (lf 8255152219) (lf 9445732841830971326476) (lf 8255152219) (lf 8255152219)) (node (lf 141303956185273) (lf 130857453863016) (lf 141303956185273) (lf 141303956185273)) (lf 116561319460888))) (node (node (node (lf 10134560903) (lf 131953476067380) (lf 10134560903) (lf 10134560903)) (node (lf 2023591) (lf 936857582130823238) (lf 2023591) (lf 2023591)) (node (lf 1099008066820260004) (lf 114359142055956) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 70926889394241)) (node (node (lf 1677910023) (lf 136355549110392) (lf 1677910023) (lf 1677910023)) (node (lf 1630403) (lf 7305604282303086018568) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 127554355527716) (lf 139104396091627) (lf 139104396091627)) (lf 3309873)) (node (node (lf 10773348927598900822020) (lf 131956697563236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16040730831) (lf 7305604284502109274124) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 127556637229126) (lf 2007219) (lf 2007219)) (lf 3359079)) (node (node (lf 129753983254668) (lf 1071955126732570632) (lf 129753983254668) (lf 129753983254668)) (node (lf 9224371956933029675162) (lf 9445426598155821203470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980598971) (lf 16107724830))) (node (node (node (lf 1155085) (lf 1144021520219095098) (lf 1155085) (lf 1155085)) (node (lf 4094124059) (lf 1044949474772582480) (lf 4094124059) (lf 4094124059)) (node (lf 9076843046387410583718) (lf 891797393312874522) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)) (node (node (lf 50031738740763) (lf 11543248926) (lf 50031738740763) (lf 50031738740763)) (node (lf 8486466157489704943750) (lf 936823494653018120) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855504637150434525356) (lf 8781541995173441486908) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3440955)) (node (node (lf 125906229436549) (lf 98962489475124) (lf 125906229436549) (lf 125906229436549)) (node (lf 8043744303020015894674) (lf 8560136003903971360780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566549) (lf 9445804931310846591046) (lf 8389566549) (lf 8389566549)) (lf 3482023)) (node (node (lf 130854635823246) (lf 1071955127001006092) (lf 130854635823246) (lf 130854635823246)) (node (lf 53332690034719) (lf 891790796243107854) (lf 53332690034719) (lf 53332690034719)) (lf 114852675792886373586534460) (lf 1116999921246863400))))))
set_option maxRecDepth 524288 in
private def p24080 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa64762809b002a008c03380651d763a8c7558a6f1a3e098470b84411af233340de8ec983c20612762c0850d2e1d2436a831703ca074275dc34b061e347275acd751aae0d546a84d7586960d246ba4e9d8a62149a565ccfb1d3a02ac5654e9d9d3a3532048c09104113aae32084149d37156c2b386269ae735cc7418d669d2f0c5c5ce8d7d1d0635ba55ec317157a2c5c7418b10963718e42934acb9d3a3b140568e9d1d363b1456583571d6a0d647558e970f3a1b6c1a281e11d76082416a8b1b0a6a18e47518965082a19cc2ee8ec78b12189a565cc15168e3a645654ec59aaa2e3c74880411a213b0e2ef828c9d830b8c2b84ebf963206ac6654ebd83ce082275dc3171d7613643b887490d2e02140f38b469d77079c60a4eb988360faa753c3171d4d3ab670c87689d37027474d4e63862a398a36ec6dd040d2c6e7568b1a9d6f0c5c6bd8b9b1d0635b275acd73172a3a645894eab9d562c62759c7790e091a6638486989d631b6c10446cf8d9e1e6c36c473f8f3a1cfa757c01500460a921dac5ad07693ab66be8e9917393aae6bd8e9917353aa618b81e51d4f09fc0e84ea596262c6458d8ea3879a1842750c3cd08293a761a68e9d181d3a7e1a68c0e9d3b027418b8d6109b21dc43a48697069a3a6c0428b469d370c5c6b084d90ee21d2434b8e9b0142021455e4e9b9ac22e4474cc0371d210a96152821f03c2060274bc6910ed60c5c26c8b1717323a5601b80829d2739d43984e91862e39ea747c321063a3a362d685a908211af6129856d08f916f62de85708d6f1de435b40e18206041407086bd0285184631c84148c0b181430885709d1707e42944e89887632da743c1ad1c413a16191831d0a6211c42914e7b9cf6020a741c5f71d0313646f080849cff0c7c1928e7d843a086c0194e7b9bc2136273cc3491ab9387e01b8e1e9cef00dc0f28e1f8362387a73ac7490dbd0bf61808d64832f0b7c6ee826105f60bf40cb832d06c200cc1bd83b29ce7070403b4e71831e11a271bc03d1c67021c6f084d691e31d243b848e986560ccc20948e38a3a145c19c48df81ce0eca462c5a9059238da323c5a90c8d226613d81c6873704a4090839a912b23a446288950c9e2262462c6570cba23c2460c8e311bd224644888c51c662302395c72b063539be34c87090e6517162d385c48d1b1e2c3464e6d8a5e07f22e4c5a70b9139ae34e8e698f3a1daa701c5a71c051f962568e66850b084414247d3856a0aec3e986ed0fc91ea63d587a8912323144484e678b4e09ec2e14e65878e04dc0804e638166040238bc79d0e2d39860808de70d1d1c7e34c87090e3d1b9e3c986e69cbf032c11246fb8f561bea72ec4a31cb50aa603e82a91c5d396e0cd847e9cb311242b84e579c7e089271ac5a704f638d272ac5a70956170a729c5a71c69393e2d3827b0b1212b42e14e41895a1e02715c5690c45389e1658524917722ec46f8661111923262c88e40910b221471346bd848e38ac35e4885910a2322376c2c91c9d1a1634286ec844b083c1124e518b52176432147358f461cd2471c8e30cba2232366c77f0d99393e03e82190bca0a4a464c8990cc22322726c70f0f231e4c3c84e4980f63922725c5910c451e5e07b86830f2d221632a86571109392628f81fc9c8f17643104e4583ba13d40c34e4389d6061a720c4e70c4138fe372878e918b38fc462865d110938fe32d8661112938f640c865b105538ee2ca86228e271a1438946ab8d5603da3b1c77f0ec538e62d3858b1c7209342e147818b4e163c13c85c28d0f1a1c3c085548d531b943544e39885611fa372c7a30dc938de2f286468ddf1a1c37782468ebf1eac3af4df7848e37dc35346ab8d561e4c3874e358b12170a4e7c56b04c11ab618089ce8d071a0c35648ed843216a42f285708473085c11c423d842e08f2474c8e911da194c4484e338cbe23a2718c4c109b11cee3d5873a83ff176432241fd83fa095c0ff41a1829a0682314c377073908de10b82368c4b18a42ac86249c5f08642ef82908517086414544618b4e38ba22dc45b0ab61182717c27b0b1a171a4dec99b137a194c4df4e2d8eda1c663c587189c571e4c37942fb85be0bea714c5a704f61722713c8ed1182196444843a18b5a145c19c8379081e178c1d982590c8d0e661cc855d074107262ac8569072d07160e2824d0391389613d85c69c47162c2e04e21807e387e0418e1d840e386e348879d0db538663cd86ce9c2f10e426b4e158d2a384e3bc87408cff19fc36a4e11898e0ce233ec67d0e311b1e3a486c69c1f0f542b84e0d812e378c0e746d18f3a1b42705c1ed012d382604b8de39bc61b42703c3d9067119e634786790d9e381626281e9039d380e2c485c49c03011c0d6843d02b937fe13d81c29bfb1e8c3c1467d8cfa1a4c0414dfb8982135a6fcc2470dc637de3d586ee9beb0c146b24df38d9e1e6c3474df180b6025a6f7c69d012d37b604b8deb862e073a6f4c68f0d371e6c34d4de78f361ac26f2c6b31bc71e7434e4de18ee21d2434b46c58f161b126efc43b09ad1d461f2857f0bf50e9e3a9875086eb0dd41d34ddd8b56066c130428f859217941474ddb86d6026a0bbc16702ee00ca6ecc5a90a42375e0cf8482930309a413789809bab022c0f14469884e11a26e9c16302e200ca2d8c59f0b6125862cf85a312c1) (q (ReplayFast.packedGroup 6 0x9ec72a449d893a38e264ac5a71c4531862d38e24822301f408842ff85be0bfa17bc2df05ed303603d8dda813701ec04d46438b52190a149c21905250a4610c82908c9716a432546458b5219121bfc2e106fd171e2d385c68b87169c2e145c18b4e1702324c5a90c91030e10e80c28477085c11d447f8b5611fa35ec5ab1bad120e2d5848288f716ac23d447d8b5611f2240c5ab09010be616f82f8885f0b8c21743b18b5a0ec21d9c5ad07650ede2d683b68acb159435e4b298cd2393a3e9c2b90fa52c960598e61010d2c7e1b183388ef30f443bc477b8e921dea565c4c11c6d0556316851280c30554066405f80be01841304a858976144a540c36714fb0f34209418b848e15546fe86f0830706f4130401b8316006c0c14779879e15c23b8ceb5069e0d446cd41c18382098235cc67f0d711dae3aa86f9848e1c5437c47418ce23b1c33946b38f3a1aca38dc5bb0ce91a463ce86908e0b0b8419c46e199e617bc67c428f84320a3a36fc8871136195444946d58e821de438d46b18bc6191a313c5f709b10a9670d8208812307844b2406581220d1c680809106a60d1c60d809d00c9038638486e080cb028404883470ee20d3c18b8065157e2c8459280e11d062c7a070c34501420c5c7518b290be23a02032c0e101220d1c1a78065054a36345d18d990bee3a62152c09101c201941a3877100f60d143138d91174e021434b87490dbe1c1c104820b03ca068c0d5809b19ae005401182a50be635ca313c09101c201941a3877100f60d1418b8627068e0d1418b83150be217dc5d08d95010a184434b868f07b21d243cd8c99181a1b5435881a7820a00340e94065868e1dc403d834f068a069c5d18a7b14fa366474c80850bd617c434b8d9d0e921b7c104820b03ca06c404d8d9700ce019429886710c7629ba0d3c3470ee20d1475181a7060a34a20d3c34700f60d1418b81a70c4f3a6426c876b0ede1e743bc86db0e0a082410581e5034606ac04d8eaf16dd069e1a385f1192903860508091068e1dc418b8c6101c22afc58f8e83164903860488771068e0284630834f062e2b2c0488771068e0d140508c61059e0b4c16a8353069e0c546b9862715022a145d38da70c721844042833307b21a5c3478c9d0e921e6c13f86df0d6203840d382070616079474e8d9e8c4f02441a383451d322eac31c861107ae3a3c31385891cf219ca747c6711cf314c46d2c30b174935ce1a385eb1ae617dc6d386390ce214c41858d9e9ae70d1c6ca86390ce214c41858d8e98c30b541a78347068a31845908ea3165131861a783471ae62e8c6cc8e99010a0a64347879b0d62318408c8c9a98c30d1c1a78315020a02cc0918c609ae70b541a383451d4632561828d2c8ee30c5c1a383511b4a2ea41a280a1164e00dc04186970e921dc426b84310d1e1e6c35886df1d323a0c6c9807b192a082410581e5034606ac04d8ebf19b135461bb8570992b0d441a383150532323c08280b30246318a647c119193d1e0e3c18554981b09fc64c4acb9b1a2e8c7418d988d7f1d4c35f4abd8862135a52fc63f0ae1296e39f872e812333ec6b08acb14be024455e8d5d06ae303a35acde1010d02460938abd159617ac52d833b079a0fdc1c08c0d182a2e64042868f0f361ac434b87490dbe048c08c8c59192200f40598e630d6a0242645c53306e51ad614c829d0d6a0344352c78b0d491ad618a86930d6a02145af8c5581660412606c5f11aca0d141e68611181e0d646b14b178f221d3a0fdc19903f52af60528a5a851b08641464a618a7a0dca52dcacb14b6358452fc5f71ab5296e0938acb068a0c5c52d8a5f162e0d341a5834914c23adc6068e9718aa18e430880a106660f6455e803701061a5c3a486d519163a0c6488ea90a4e14c41898d7699170d146478ea90a4e14c41898d6898ab0c5c6b94c0d8be217cc6b54b179aaa17dc6a74a61982a17dc6084a5f973217dc5c94a5b9596296c58b8eb51cf235545c78d5106ae303403d8a610666297c6884a618bd60c541fb812302320e045304b178bd60c541e683f7024604641c08b17171e298662a8a6119152c5e1e68345069a0d2c58b8c15182e17c475d4b1786960c5458b85f1173231646488a61810a00f4059868f0d261e6c3c586b10d4a298258bc34501420f341fc83151d1e3a9404280370d1e1a4c3cd878b0d621a947628ea318ba2c5c64a4ec5862a316c6498b1781662986082829b01a1296e56583250646296c75a8e791aaa2e3c6a88d1106ae303452fc5f11ab2010452e8a610bd60d1418b80830d2e1d243b886df0daa385c6a9853114be149c292863b08e629bc0328dda94df09842df867494bf0c5c0f282090532074252dcacb14de35545c785f11ab234440208321068a020c34b868f0e921e6c36f86b114b630341ac86111aad296e1fc8345011a02847518b0d1aae07a452f8a5b062a082410382d305320b3c0d380e10232322a537c34d14de305468d80a1061e2c5a75fc01500463b22537c34b069a0c8456583450be229bc60b8ebb8c223062537cacb0be20d2c1908345014229bc747cb9d0c222e6a537c34506960fe456585f11d4a0c9418b80850d2e1d243b886df09ae10c45378209041607940d181ab013600540118ec91d7e3a8c6664a6f862e021434b87490ee2135c218834506422b2c2f88e8f064a) (ReplayFast.packedGroup 6 0x4dc6ba4fa79a121104678494d8af216d235bc0b3007a1adc082493388e214940fc806907660bfa38dcd611a6a0c046c3460f8c1e1c6a498c931129a24ec14b8944926324c449f829b126524c614c829d12613e967d28d4d061e344a7d2c305061234827d1cd351ac20c145984fa1869a025a7cfcf9f061a0c4c4e54f9f93b20c3c52a4f9d940601544e44f8d807600e45134f839f063e3457f4f9b8e5a0dc23c4cde70d360d5c3c44f998a5a3d3a7cbc4490ef13e5607380328d6f1adc34a80868a5316ac2d485289f2701540494f918f521d2a7c7c34d01313e36188830b1a213c662bd8f189f171a143d34f8986660ca47c3c5ab0b52148a183c307060634827c2c06b05f53e0e1838313161d39967758de51cc9247e18683071a25246648c891f092e26e248cc499092624627c0c05f00ed3dfe1af853506e53df625d834b0de93dee6fe8f799c2a0fa27bbc3c107d53dd61dd83490e413dce1ec84129cdf39bc1b84f718982074a7b7c04101011c6616d80410712020434786930d2a1bd438c8e131d2e0b9a7b6c181030a129c3c045058aee16c227ec4fd064614127b5c301060a2c727b4c0f7084a3d9e35787549ecb037407b45db8bb6177419c4f63890e11a2011c015004606227b0c1e903a13d7e031851c9ebb19cc338858918c138ce01f843b1c653d6e2bd85b69eb3175c142462f8b9a18ba7abc57f04da0a7472f4f558cca0b2c28f81fe9ea70aec16b4f5185720b5a079c0cb01e5393632e826f0b6a393416b4f4f898e14027a6c5d90c8d3d2e29c8f49867a0dca75cc3bb1d713cb609b83c71e5a02527a3c3cd06ce0ce27a2c03f01053d0e37a876909b11b3636686e89e830ccc27f4f3f8b4e12c2773c50509fe176c7734f3d8cf61a4a399c6a30e651b2636487729e771d4c088415d828e057279cc3c10e413cde10380991e6b1a6c36c4f3380123c6a798c02100ed3cbe26385269e5b1a8c3954f258b323c926cecd9d0ded0c6e18d81049e5717ac2814f2989763c4447886f69e4f011c22082e69e4b05ec11c4f2389821c82790c1ed01313c7e0f381cc9e3b079c78dc4c1039d382e1ac8e0a9e3309a42d94f178bca0b243224727874e1c9a704ce091ca93c563ac85f89e2739a40e04f118882070625d84d6837306e40e04f0f8982385a786c3550de93c2e17288889e1307d40fb82609e0f0f341fb4f05817a0eac1bf470182da00ca2aac2850e021552030c0610ced3c0e26281ce8e6f1d6c39b4f018046061a77fc4c103a637cc0424efd9bc60262779c2df1de53bee03682609cc7398c04a4e07898e01f4703451d86c6147277cc1e7028e37b277bc14702b6031c33d4ef588e212ca779c4c7163d3bc638f8dda9ddf163c76f4eed9d8a35ca775c357026e0262774c4cb1dcf13242b84ee58166399272ac4c5028e3952771c4c51d2a1a643954ee18ef215c426583389b1b131c1b1852b1b193b7e13c85c49dbb00b40c24edb87b615c276cc33f09f61c1630b86070ef21c142b84ed78d1e1a6c75f4ed58712033a769c60d0ae13b4619f8ecf8c2613ea0c8c6970d1e19fc34d81909d9b00fc0a38679010d3b2e75f869d1d931a440424ec78d1e021a762cde9010d3b0e16485e50c9539662278e589d7f079c6b94deb9bd62c9275dc31d065613fa75bc7630de539861ac8e6086371adc18d4eb5898e14ac27f4eaf875e03aa755c69901013aa62c986229d4b18e47424e5d8a62184431c8e5c9d47032c03a4e9d8bde137274cc59708bd3a5e26a83ec9d1f051c0e74e8188e20bda703c3671c0d39e603180329ce717bc26c4def83ce37bc36884c103ce1c8400881ce8f3b079c704879c9ce3073c36b872a9cc301547054e5d8666148a225c14f0895396e23184b29cab07cc0e74e4f8e1e0b5a71cc68f010938961dd872a9c47053401941038782040a6fec03d010d37c61ec86109bb70e241734dd78c7219c26cec77b0a2136666f383c1020a003c37a4d8d88e214926bac055012911b61b182f88897112c236842e964b015404b47ab86ca1e8e034809a8f43020c00080968f3b13043cdc1e703a11e4e2f282c905191e2e0f68d728f1304dc732800701291e1e25d81ed0a25147623882fa8323025c00481ce831b06440c68206874314741d04785807a2c923c1c64d0b891dfe0258e728c230d9c308477186ce3aaa2d2c5a31ce111a62d1846888d7168c23544678b46119a173c2db05cd0dd62d283748b6b167c2da45b98b3e16e22d9c59f0b6516de2cf85b6875316941d446318b4218c2317c5a10c5d088e1078222844f083c113475384323b0a392c771068e35d238ac3671d451c0638a87008d831c5436046af8e2a1aba384c7930e491bc63c986f080271c2400946d78e121b5a364c7090d911a8e38486a28e431e7439046c38f3a1b0a39ec7530e791ce63a987388eb71dfc3ad47758f461e0a3acc7a30f411d263d187588dfb1e8c37e46bb8f561aea383c7490e0d19ee3c5867a8deb1e6c37a46778f3619da3a3c79b0ee91ca63cd87468aab1e242aa47278f0e1552392c7850aa90c6e393831a8e471c9418d47218e460c6a37bc72906351bd6390831a848f1bdc12346f38dea091a378c6f3048d1a06378824680271a04009467b8cf6004a33bc677002535ce1a98df099f316ac72d4c9d8b56397246fc37b11bd07fe2d481fe9933))) (q (ReplayFast.packedGroup 6 0x3de2028630816b00dc7628b24812b02c40a485ed0162021c347869b1bce00240068095026a03f408080b504fe0ab451f40b58162084c2f680870d1e1a6c6f38009001a025405a813501fa0404136807900f61bbc35380f700e2398405782ad04fe0c9403c832d1a16078429783728397163c06f4101810e1a3c34d8de70012003408283151fb903f605880870d1e17b43c48de7001a052413680b5042603f440681050dda0aa41e5882f1056168432986f10f5903f613685ed010e1a3c34d80b10f12206405b80fd04fe0b5a07ec0090e220e9c21281cb1f4102de326865f0cc220ac41385951dbd025604a81008163021c349868f0d361a5c33f85ed016e073c3d987af0e0e0a5415782a71056204410882b50ba609b405880b501fa015402c81ef045208cc408826d01ee1a9c34186ef0e22167c16b8783104d07be05a826d146209c207ec2a70f5e17b433d80fd03ce024a058c211052a17b403e8a25050a31e437f823118820a0433d80b10de207bc6f6428180ae016437840b59bce1a6c05a41f183e20a040e64707839e1ecc043868f1bce1a6c2f6881110321f343e9826d01ba1c1c32f87090f12284407b8f690d5e1a0c1a687550e22108c16b83c120163f92384c5eb04da1a3c34d86970cfe0c9403e8a2318fa1c2465482991cc23dc46538f9919491c1e3d980dd04da1ebc347869b0d2617b410f807d10560aa440682110e0e1c24508c1e70e9f1a3c34d86970cfe37aa384ca2515c603dc05686a7192e1bbc1a680591fb91c1e10880dd1d6603f451f867b00aa1c1a138cdf701ed073e04385ed055a40440e782708e0f03dc02c8df6839f0ab480885ed0d1e1a6c34b867f002e007c0f381cd039e09fc18b8b2500ee2be2138c68f0d361a5c33f807d002e007c0f381cf062e2c9403b8ae283170ab40f040f584f208ea06fc2790b8d02d606f80b4816f03d4156821f010e1a5c363815f01ea0abc4158811054e0ad414a8707104e087c04386970d8e056c0af80f5055e20ac3d982710316204415382b50f5e0a540a9868f1bce1a6c33f86930bda09e42e2823d0c9a031405b86fd8e1a0b5a05bc5d3042215f437e8759050a17e42208f1b086a293c0f780b68e0f15f4726418b90220a9c15a857d052a163c726882681eb021c34b86c7043e057c218815b02a617b419b832500fa03d42fa8827092a062c38387090ab216541488503101a09fc7d347098862054c192807d0472092c145880d04fe3e9c6838eb51a151c1e2f680870d2e19fc72a418b8d2e19fc72a818a8beb09e42c78238831701f46538431064a209c24a8ca31d6a32942208c8281eb054c03c81dc816f02dc02a80571bee03d205bc67b016a02dc0c545ed80f617b45f4803f028e087c00b801f01061a5c363815b034601dc0d58acc8bdb01ec03e8bd70bda2fe41188bcb043e02cc80980870d261a94068812918520e2460142a7855a0a9c40645ed80f6284403e8bd7141a087c196827f0e0e30bc0428eff0d1e000c006814b1bce3acc08285ed0bee17d42f883c7079230a461587091d421d3c376842310e11c1e03d807d17ae087c38385eb1d66010460147079c7a0cdc19287070a0538f671e8017003e05d403b470780f601f45eb827f043e0cdc192817b09f6021434b867f0e0e3d8414f8c3105aa14b46194e3d80f601f45eb8337064a01e45668037015e405480b85eb1c7a2fe413f80870d2e19fc7b08c310a5e14040bd84fa9c7b01ec114823303ae403c61985c51c7a209a80bd01500f62b3401b807d17ae087c7598bf903ae0abc415500f866e0c9429d900e9d6709fc04382a31d661a5280ac07b159a00dc617808309821a5c47884d900f62b3401b80830d261a9403e8bd7043e40545e580b301a20e042f58335064a01ec1fb8c290bee0f945fc82ad1031405603d823117f201ec2fb81231851404e01e803f179608c45f440b581ba02d404ac3150129404603c816f03b9403e30a8500a01b0b1c145500b800e3f72804c63d0829401e103826b041140160a38e048c37186c2b85003879a0d7420a50018356081a05ac0b501ba04027ffc069006535d61ab8d749ffb079c7fdcfdd1e6a081a7fcc1e7040d0a8616a82a09ec313147b04ff78c0615c27fac1a31c413fce26281470a221b5c0e74fef9fde025a6ccc27f098a36627f8ca5b07d53fbe350877b0a253fb632c85128daf1b5c3be4feb86b63fa603182fa9fcf07b470e8084854317cc15041d38cfe074a7f2c27f02093f8e034851c9fc306d40a681809fbf02e406c4fdd83ce025a7edc455089a15c27ecce6f1bf93f5e20c834906e13f561a583491a893d061908f409fa717dc25d8e7a9fa3063c7e7c42708d53f361b5806908ee0bea7e5c34b06e13f26263833f1e8e1ac419c47ad8f5a18c27e3c4510682076475a4fc583ce387a36ac6d507cd3f0e22884fc9ef30fac755ceab0e89152e1ec83ab01820dfa1c9c33d071f14ec1b943758c2a13f2120cf79010903e61c9854b071d03ce13380f281cb03941ba40f181f209040784fc184d216d277dc06b1df53efe7308dc29f7b022c0f04fbb892616da7dcc6cd044d3ede6c38fb31a692c7e16f8b1e9f6b01a41b282f89d030d8c7404fb3861e2cc275ece751d793ec62db87490f1d005600a8f009f5f38fc1134fad80a203647d5c02d030d3ea60f682069aeb) (q (ReplayFast.packedGroup 6 0x40361e68770a01715c422985bc9fdf09fc7b04fe586d2026a7f0c51f0a4212c23aac09d0ea93f7e25d8d9c9fa312ec2884fc1965e3f8c58743e987820e241f44fbb8bee13727d3c1e9098a051c7384755861e1d527c9c7210eed16f613081830b7a12c23aac0a115811b0636087549ee312ec1a887209ed33c8c3974ec189823b027adc47905fd3d6671f846305f53d0e25d84d89e7f18fc2f44f3d83d20822799c02d03113cb615681869e530f047be4f1f8ed2000c786ce191e350c6e1e3831a9e070a742f64eff817e00ca77ec2170436061a11bc16f04ee0ab411b4ef1837606d41304ee18dde1b2c0d94edf89823a3a76ec77b1c7f131471f4edb805a06020fbc1f70f5537ae1b28dea9d8b23c46fd4ec18be21362586cfa51ed62c32759c1e90a253abe25d8f4288e713042394ea785b63ca20c1c1b703053a8e25d87771cba144a736c30117213976315841488e7397472641a188e6068264cc1e9193139767568e8e9c9f39a436d4c9999323ab47884e4d8882135a71fc1e90a21354e1808d5e96472c8c181831116192c8e6a98305164538f65d28303171d389e518830f1c470c345974df78e8e1da2380c30d1761017603d805d009a39f20bfc17f0e0137ce00c8edc9bdb085c10d818886670c8419985009bd716ac2d6806905fd074e020827f03a6021a1a3c34b068e2c6259fc419083e2cfa6edc5ab05fd32660a38f0299170cfc7704c41869228fe1e386f4946336141888b1c941b0eec2628f0c93ab0d2c637474f8e9e283405289d514e128961ee8eda93ab0c3c05089d494470ccc2814a118e5e3f5a4a6ce6f0101237e00e8031030121ee18e832b0a050a4e08b829290e315642b3845c90af16ac79f415586aa0552427c59108b9211e1ab8f2c8f430d343d041cf83e6073a419c3671cb917b613485ec905f0f047f24017992a005a413c5771f7501ae0358eae808b01146ed481580963f7a154c26905510b060268fe081630b0405847ed89163f423ecc2691eb51f4e1608f588b4b122c2d244cd86d20b2c04d444b899a112a3e7c5ad11bd1f062c58c9883a71a5c26281d28e9f01043a78df3010508562cc84568427085410980411e7a3dba3dbce270a451ebe10a820f007a03423cfc0411de237f23c1c41f06e11d3e10882131e3d1cce3a286991bf91c7e0f68e208e230d8419c47098e5a1a6c39786d103ce1c1e7998fdc8dff380436286d28dfb1a1c3cf85fa8de30ce435fc2e11d811abe1af8c8a8d570764281468b8b1a1702344c6890d361a2c3688ef88d4f079c6f6462f87763c320b0cea302c117b61548e3f1e310c6e13f84c50635175e16f806d1c45167e22b833f073d0e9e2e985fa81cb100c072439381ba09b43558f5083e316040f8432d8f4e098c38982d6858f12b471442a98af6088a11cc59504710a9e2bd8fc0854716242e0429f80fa4032142c2cb0c9109c6163829283e309c41114149858e149a00bc029002e3bbc714818681ff01ec61880ff1666052403c8bb50002021c34b807d194e1a3c0568d89069a002433f81f10d36016402b8aa51542007c0fe81e7106620e404c82630f6e091c3418f64829303fc5998079176a38e434d807b18623f741a680ad1b1103fe07f8aa5154201f4653807b186201e45da801f006e015404386970d1e19fc34d81fd03ce3f744198f930e9e201475381350266052468588390562098c42386f10cbe393a07fc7d900f630c403e8ca7026e36e403c8bb5003e0cd4196841510ae1bb43e0887104fe03fc6858121025231bc6d880cb1ef509c637286fc83a30744434421f826e1f3a0e8c84f053a21ea00fc337064a01f403c807b043e007c5a58b6104e20a5413f81e7020a1c0c14f82a305aa17ac5db81d104f2163c2e385f50476048c5d685f7176614dc22884fa83a319bc33a86ed1c9220da082ce191bce07440e68319001a0412138c079003e2df415687b3102209b415382b5055e20ac06f88270b1e09e42e2864d05ae1c2c3d4807d16c204845ad80b300f62d2c0f3880503fa141c317882f0c7239945d741ef8eb21e3a0e7c3591dfa39520c5c3591fdd04fe3998eea82030104041871f1e4d03f6041869701ef23c471840df8aea393205bc377072d02c62eb8630812b166c314401f81be02dc00f807d024202c45718ad7007a0252058c0df024202dc07e85ed00fa00dc02a80f7188237f4349868d00ea04043e680b1102103de01b809481bf02dc00f80de812b1ecc04a881081bf20443e687b30bda0cd403e832d0fa6037c0588ae3026e09fc596880d0dda1052058c26d01ba17b403e803700aa021c05880950d1e084c0a48a250d36091c35f813f06ae3f7206fc07d15f2037c63e40b7803e03f415680b681bf00dc04a40b7a02217b41928079065a01ec0f380af03c21fb47368372803f005c00f8077016e0ab480840b784ee01c43d9810110221f3440c80b704da3d9435386af0d061ea43cc871105ae0a5407b880d053220ac2ca823b0472035c0df881501be253441340f780fa1bb4148882f0b9603da080c7d3102103f62f681e7034603f40c580ad0bda01e4196807b1d9604040fe88050f6e20e4156807303c22be41c982d51669062e192832d06e5040603c852f0a6a14cc3c0810103162012080c01f065a147c28d888505f6359207ec017003e01e403d8077015d) (ReplayFast.packedGroup 6 0x137e30384df0c2e1bc26bacee51bca35d238cc35d06e51ae6220905a8bff0eec1ab87188207040c35c81cc8bfb12540ac8f02847309dc11c45498bfa15242ff503d842e09dc1304e5786e602ba4e0c57b1cae3c624ded03d137a27044cf508d80c601da827d04f20bf06ac0d88cdea09f2bec0d68ae6a027404c67a503d8c56425a77ac6572129388e14d905e836f413c7114067836e019a591c5331de91e1e81e8b2289930d643c3444d889a13222c3c58721191d860258760a11f0d048474f0587aa3c12621c041188539962c680b69507275c541493386c624ca030c04300c1065e77d81968d4f02cc732444f8002000c35344498892113a264c14f08ee132284dc7b703f11ac629187b70d610cae19584fa9e430d64790509988ca12ec1a885109e5b3cb40c2508b8a3e0b2c32245578aae422c778443da03610f284bc9bd212e270632b89c0a12f193c4ce49c18cba270284ac64f0caa265a2b7c2550ade0eca79ac1e71e6a3f72383c1e70e0d424e0f580ae8e230f6403e82df0e21424634d8e0a9d8f010416d83c10dea3b1a847c1db1f3318547cc4f038cba3c0a366c2230d9a06ca846c2670196089a2b1c4a71929155e2ab8562a11715bc2af83968463014411881889b67422c6d984191b15422e20d841d1b0142266dd8d83083e36aa264c4c9085d3c0625787b704f63bea77fc04d1e0201da02fc04d030a09dc778805f1dfd421e19f86131f31039e1bd80e7018542162c685c4952b01a41b282fa8113094c1248a95011211440e349d793ae2932841c0031c0942061ec8219043a044283fc3671635022610d8217011141f61298249038e2a544fc408983b202240c4507b8b8a12c283cc21b042e01440c34a958436085c02781d90301275e54a89d6a0eb06ac7104fff80f6086c10e82df1ffd2a560509075061a2a545078f0715452a5654a8f5f14c941de263833f1e8d081614b8204a0eb029c4f95073828e06ac367ce0503d21b3c10350718e5e1cb4348869b0f4141be0f4906e9e6b3cd4102506f83ce285a836c0551fb911ce0f38472a0d7378c76f50698d3a39a46fd506793be06ac51b506586320fb2024c0790091057e0a3804302bd01260248e7894cb299452646ad861e1ab2831ca4d13af0c3c4eb5061867e3bca73cc21b043a0b7c73c505f8b020e9a82ec219042e417482f898f052e261a82fc219042e0a6414e897ca0bb086410b897f13120a6c4cb41d38082021c0e9868f001a379c417444f889e322a82dcf451bc337840e0504f861e413a711ce23160141660058f7ca0af181482ac6750ce216fc31e8260a0a717ac73d442d885a11f2828c5990ae1413e1898d329f2f113c7cb504d86020c245804f1b80063c6a825c80b02b220720afc22102bd41266218b5900862daa621c03f007a310a823c04d16e14046180830d1aed213e171831f0662140442784fe9c7b38f41808e2b861a2e5a6a9d011061a354a6cec3b91b392ade55a8ab704c1273e2ae8e2a87f70fec6ce461b82b2337a305c60b0c3515862b089ce94cb0c045325045855a036275cce611b712cfe2c4862296772cfc59b841d1675069e18a8317034d3aae0208eab0be63ae2783c4c51e0d410e2f983ee882f0f5420b45638ac60e5a820c4391b091d8610e87609e0f0104783503f842e086c0c041af8d1609f20d0c1af02b9019e03381a0a07b0c34180830f162940ee52e830513a52cb659683051ab940e61808d62a06f360c1808d5ca06b36241878b32a0673dac818cfa5161d40be6c1830f165937d66fa8b34a05b36b4815c3031ab540a6814902b06062c3a815cb2f20530c441828d5ea04f1ad426e502586ae1bd2811c781030d40866e08b351ebe359280fce1307d9276e4ed89d904c1407677d83af05fd406e220843919bd406625d9014a02f3bbc0c350158be239ea6a9cd532021404e2208cdea02336141818d4c9fcb169c2d486728d6b010435a4fc19b020e2462f4f0786b23b760f981918322020a586ca250221298660d8301181d1c1e04186970d1e19fc34d870694631d4c3c98670820b09fc0828ec68b4316842d1850c8eab0cec530462f86763c1a287c05305f507ae0f58d87014207ac5188755014207ac16d8b1d1b123a5425d86970d1e0c444788e750ef6361426c8b0d00d20d9417d850f1b0628fc3178c9702323602287c4630bd63f940f282090a1e18ac3298d8b0ce212843374cd599aa3d7c6614ea381061104318cec50d2d07ae76e84850eaa010416d830f06023f048088ea301422ccc0f58b2d069601a41b282fb08c618c2751c04101061a4434782db06d2028459981eb0f560d2c7be81e507723a8a808c0a11f6d3f0624280a11f813e4613f81049dbb0c3c18680a1165d39de73b87aa9c2f11046fd443d9b7a10f46704b198976385a56fc5ef1cf527460418de11e1d273676e86968ec3085c06c46318976020c34b868f0d221dec7be872f0a1a0ff41b843c98b22117a1a3c6311f22108a0f5c04101061a4439786970ef623c434789d1139a0b6c1a38b1906e212ec7be81c109b2174421f843307c62c441e48b1307fa0f0c542850d0eea07ac3b08fce87930ee425d89d1139a0da4751841503d618ac2868fcf02321d8456f83c90ee93f461a58fd0a01f0a641044a31961a01a428e8a308eab02743aa4a3f86aa28fa3aac755173d)))) (q (q (ReplayFast.packedGroup 6 0x9241298023038e3fac0d182510402157c04f853b1cce00d40e1d06f02e305c4244848d125613ac4bb4171924e25e4275849312e9027e04481a10346008c1248253038e0aec7f58035013e17542d08b1906061dcc50480e11f51027e52b830314d900d65588a13013e29a2011c089034606842b5855f04a609441248255095212b429e85390c8a070c0df8023156e2aec4ef80350c42290c16a85f113463bd44d04035806a086c4ff4035809e07546f640238112068415d84a9095a14f429c81c3042e00d41ad82fb0046014c0df82510ad619140d1806f138e05c40ea89e3043741bc70e8e9482e3286450a856b0abe188450282d50be241744d18655134101be0f683591ff500d60d181a10a72022425484ad0a7a070c0df85a10976094c128820104aa01bc2b5864520de068c10386db0d2239a426c80ab006a05c410d87951096213473e47958c9e19444b9421b94023a544f040358436085c0c4892b125e00d432780831401070e1298249015a070a2eaca07013e291a2d0ca15013e29aa15dc4a30ac9070647881c082bb11040ae4099869612ec3b487470b421dcc070869b03da132470580990412401c15d905908120a042ea87ac8b9b0d2c25d85a10d3607b42648e0b0132082480385cd0576416420482810f591b760268efc8c633c444e5452f85aa08220d0c9d714e5027e02d835303da3fea044c09f0a5e134c4eb8631106e02245178795162e29fc6b9890f0862068404e86c50f0e1b72487c09f0a5e275c318883701121e5458b8a7f0a5a09242af85c304a6071c04e825304a21e1c0fc8914813f20dc31887950abe094c12489d9150635cc5578535038e170c48b81b114d6243c2af856d08b22abc541809f0362094c12881f9142a079c48ac91109262452487cab904a6094410d8217009e06047ff81d503f228540f38d0905aa243a4ecc8370c621e541298249038e303472189d914fe02745098055069a3c6c58b8ffc9e3728ac2188e4f9bf639ac7ee4e43981a20dc3ca8f9f13a60c445244c0d815618c248bc25305d209242af85c3038e15b4129847f0abe115c48b4837814e18c66068a0f0f2a18c472789f303ce275c53f883714ba016c1a98ebf1ff61a7472186910da22a0c78d8082906f1e5460686311c9e27cc4eb825304a207e441b4de39bc63e8241bca7f03ce08647438a2f009a39e403e8805106e288413f8d0103ae2a0c22784391491393e31887951c9e27bc4e2831313f1393e3188c0d0f2a393c4eb8d7314fe1e1c70f4e4f8c6230343ca8e4f14fe1e1c70f89d29c9f1e546068e4f13b2284c01b89b69c9f1e546068313138e418c2274631815a18c2554c0831e8a010451346318a6a14bc60687950c6227f45578d731f8a2852318caa90c6227144e3844f9bf61da43b9869b1c321a6422780828c63393c31889e29c9f393c4fc86318c623a52727c1b103ce37ec727820695532acc554906384a60944124825513b610e44e54aa9a0c627e474a869711e213045544ab3942610e45034aa989b2418c5598e730be22aa40948a40a0c710e47e289e8981b1e5483184d30a5e275c53f80a11ae63034034830b14b930364eb8c0d13dd3a3e36d86d11d1d303670f81e51819390e4eb821b042e068c0d68a2f009a390c0c050638f2a029405081eb1f3e29227c1c48d11a135ce4eb89d30a5e277258bd05f04a60944124825513b606b44e44a2b809e3bf23cac79520c614cc53949b7869a1c1a3cac52b0a662a0c3ca80a7014201340df8efd08623d7c4db878703ce28241808a06936f26dc4f78a5d1416292402083530e0d26de4db89ed1412291c2608041069a06424dbc301140e41a46b94795814e3d7c29585330f2a2a0c05080850d2e1a3c33f869b141e3afc51581e71dbd1e5654189ed13ca26dc3ca89e2936f07ac4f4479583ce41ac75f478783ce282a33ec2c301ba1bba173c0410cfa0b9a139c273093216da39ac04d162d15464db87871f0507be0f783a6871b1e543c7875b0e6a111c2a8838c9dbb354c6994b17836a3b7219bc325066e140a511c31f0662140a43dc87b2152288c20a43478b9a1014162834682830fe40a049b58b622c5c21147a9a1521c62058c7a90161247648e89b4a1630d0427d50af801239c2855c4190e1142a618e8321082942266868d05083a34026d9cdb321113d6e03683631eb53b760a6818493770d6425d8edc937306dc7138d268cd7169c2d4866a8dc326e43708d08937317cc2f88d3e936f1e1c8548d190612349a23ec5d708f9247624489ba923742ac4704917922e122424b84931239245e48b848d0922246a48bc917093226da4dac9b5091a26e24ddc4931375340e20f8d02a15b12544ad50ab892a1ff2854c787160d429e29e8b7ea14b12ec74150a38776106482d50a189ca189284fc4cf067142762e08c950b1213ea384c34d0e120dc2794c0851e522be41878cf09e5333c434782db1e52342c7af830119f5425e0f9818aa12b17843214a0d85b6283282dc3891ef53c662978f489c2301ec1b58e109e2b15ec78c8f150f1d3a26220843b1a79265e7448d32930f261c14b8996834300e40d04de58ab2159c22f42f58f9e00cc17a80e9076d1bc6686827f19551b2624b861a8d87095c12581c2820704dc0f3810282b73f7479a869d0d861b440ad8297039905760ae86c91bf5) (q (ReplayFast.packedGroup 6 0x37d469c43698b22115a0bcc36900f60f5c84f416982d205e40194a1380c60be21e9c07d07a64182078c4231ece03c2504c02f05560442502c41f2085280e06b83f6843b08740608fda94030d5c83646d587121b5402247338e660fb24ffcfc11a4127f61ea8fda93f30f5c7ed49ed836e27a67138d2093cb079c60549e392c6259c32a895893a7275c5248a7f0622274a4f0c0d9208a17d24efc1cb08c203624eec357077637ba375c5d90b12198c310439187ea3aa204cc0991e8509162c58456844f212432e884483ff19940ff40ef84ce16140ac8497044e0e4437582450d0603ba4edc5750cb616d22d2c08b03bd11161358427031e05642c282230dc61ba43af875b0b4a11ac222820309760d445428df709b127660c784910365273677d82fe939701541a68ffc8f2f06ac7fe413d84ea1e5a071c15900e6027a047c08f01c604f24e4ca611805271e2c281590d9919f62d181930cf91e5e3cb85b6833f148c0cf8526935717bc20f89aa938b131c2958522938334fc7448cb88e0f079c38380038982000c0008e0c93673b2c602413f827e3f5a4d8c34d129926ae748894c934726a44d5865d132526862e68f42933314ac7a741c38702070a4bcc30d194525de23185a092eb1ddc0aa400b8d3612ec37a800b1c1525ce19d8e56925f16b42d582f6925714e41ad8f48924f0d5c04b4917810637a470549159cde3d12489c9b1136619744cc49118cb60f9471144e389c613cc19c4329879e0cd41948448921f09a44e0484b8c12186435f48379d1e081a3d3c59504751e563a987930cdd1dce15b80de8e8f10647ec473983ce3a1a36ec6d12009103e1bc840f07bd1aa62b880c1161919161d582fe8c630d5c0f6862d0a2911e6036847905f5189e0f48ff28bab0f8c7a145a1939a020a261c4c308d503860f687690ee623c404c874701c21cc426482090b1f19647e545878982189a2bfd083010515b62fb8f788acb0d9c2968b1a8a9f083c15c8df904850d1e1f28651068d14fe3318f4c8487160414e8222847f08fc121865f05ad03ce2c386a901e511961eb841088b30abc71d40ef80e603ba07ac58f01e9113e2c78279047910ee2bb85b681d303a47ca43918b0a05647dc81b2862f15fc11286eb0d0a1ce43d383910a9e17ea15dd0951ca2140210dc34b0f0508061a6834b16a9070e21882e682e312ec1ac872a809327bc0248a5c82bb118c7e840898c721d02027c33b0e3100d6245861a8047008c05281a08047094c1288089040206842af824904aa0574027848520de00d40118171156d008e01a80890342008c0ae804f03863fac10d906f04a6094410082bb062e27b47838a46862f12142af824908ca244c4938a9b0a7613ac2e18975092a25e215dc1a10152070a01ac0890342008c0ae804f03863fac10d906f057602a426984850ada157c18b8b1908ae291c36e846500690c5e3b487730e8e424434c90990002020c4f642bb84a6094410082bb0dba10c4054844f13fd0aee26984850ada157c22c8a37035a10ec488421b834205740e18feb009e008c129825101120804504906f0112285c2328913124e06b450186dd086213ac50a90991e261dda0e1c15d009e12141298251011208040d0855f0492086c15d81c314290aee10d815d009e12141298251011208040d0855f0492095415d81b100aa01bc55b81c38a76170c0e142bb84360574027848504a6094404482010342157c12489df13ba07b40b8c53b0b8605c210dc15d009e1214044821b05760c5c4ef9063138a137625d84d70ed21dcc34d86991c16000404143178362015403789ff20de387a15dca17138e2acc4f18de11d29086e0ae804f090a0224269802304a60944100856d0abe086c22b8a2a843712140448b1704360aec21d8a371f3a01ba15dc08909a612142af856d08b22c5c83789108437271c1888a0682bb283c0d0808904a615b424185650a72126c231802302ba012436e8035156a079c51a83591fe500d6044821b13fe28dc52b84410069086e0f68359097614443bb86911cd22aa44f28f1113d105760d080890aca14e424d8463004605744ef89dd03da0d6425d85110baa1ddc4e28e69145618c44e4415d84a215ac04481a10aca14f432285390046094c1248255062e2adc55d815d13fe3a54347869b0d2e23c483784c105762c920aec56504a214e412a825304922adc24d8a2b20ce28dc7c6815d14ad013e01181a10112094c128824904aa086c29f853d0a762ac450989db155e07b41ac8e6100aa3fec34e86a1162e1a447348e7504123a544fc8a2b009e10c481f84dd0f3a075414c8a40862f01540f6806f062e08240d585a08a7f086c01181a10112157c124853f142e284c4e38539142a12ec05589e3006e020c34b88f109ae10c42e284b48a7f0224837821b0112068429f89df0baa02ac4e245d59e0e272a29fc21b004602240d0853f0a720c5c104820703562a8c2d0ce610d3a1a843488e690ef63a542d080ab13c916862d084bb099217545008abd145517563298f428b432ae44fe82d5009e34240ea903e8a7f01540448ab10a7e01bc58b907d1e0e295218bc05504a215ac32282530492095436d86d91cd21a6c7308097156e2aec18b82bb86ae39cc55690031555086e05681a0813f063c36640358112113c55a8f071a69008e0d080890576) (ReplayFast.packedGroup 6 0x12d235eceef03011aae26c882c8c9f162c22f44d9805618942c4861f0bbe0abc158864f0d7a1aac40e82af0562202c15782b1006200742c486bd03120a5413185851a6a20944078b290fd6412c65c822309821b8c26c86fb0ede1f4c7098f768d7b0b8c22b845f0956237a355c5890056187c2ec8625056220c2327c5890056187c31282b10bb2285432c883081ef03dc3a1461b8046182c37544b581963132247c2df14a903ce06e80f288ff0b8c16f884e8423200446986c910c907ee05385508057084444782110056224c50a84b509de210a015c48f03f612d40eb8295042200ac23f861b09de13ac29c84a1112e2224445818f0c9e1a1e15688528c9f0b7c132858102b232cc65a83090d99186e108888e896b084440941fb8422204c04581dd0422186c44b8a15044e0cc430d831f03f605ec27d8781094207ec0bd802b03463bbc25a461b8422193a0fdc08b0056068c018801d1c8a00ac0d18a1506620c7c018801d0c36061c0fd84eb213a29a230dc08b03b9089e36188928423089c50a8211088b11144798659118d111632f8653119508461138a150422110e47282cb8cbe22fa108c62b059600ac50a82d5044e11fc2bb84a1094e084432f88db11a611141d2ceef10c9084611388c7059600ac1138577094e128450a82d1040609ac23f84d305c20b7c41f88b9116e422c2d1818f0afa109c2e585e5088621cc3ab82110ebe1bbc34387ed01b60e941da88ac8aef117450a42cb942a089c165845d892a10ee4758661118d0b2e50a847f05aa33d401582270f021174165865f08751176198831f05c6140427d81d708b910ee3c088590f021a2c23f801d005e0364628889f01961f0a165c82d10ca13ac0eb861b11a5089e1138a51149a212a113ccf105aa28520fdc031003a11440c3402b83f6089c2c485a708760cc418f82e3003a0b840158327005e380c777824904f61ec442587050fde1aac1cb87f10fea036414b80cb1891089e21d81fb044e28541658f550a13238433088be85972854269847f091e10ec165850903f613bc171822705be14ac35e882904de195c46a88dd0aee109c7d884428a130cc418f84ff0a122382165c43b03f628542738a4303f6123c11382e10b520b2c2ec8e5904a616bc05281f8887707ec247847f0fe6213448d889309a60b8c16f888f09ce3274444888b0aee109c22187490f1e1ef413a843a909b07ec327c4ef111d07ee2478a150c9e201c0fd88931087225c361c65b110d07ee50a848f0c9e201c51181fb0a1223bc32988ea83f7089c327848f142a201c534852b03f5193e50a86c30fe5089e50a82270fe6193c361c8010cbe1fda327c2270ffa089c32746ab8b4e0cc418f82e300560c9c2ef8705167d142632e865711e613bc4734227891e2854355850910761b0c40382268d872854361884d0b52212c01188428d87195c42184ad10891426355848f142a0cc419386c3140e14242d384ad1096149c0f48a56940f009419385a91096026c0f38a068a130b8c16f8a49111e226c011852b193a212c445850914b12926524865711c213bc4144a4991ce13bc41846c3891e00941938a4901362792355c48f142a1aac55586c30116288a403c331063e12b425584fa8d87285424786ab1556201c3618752900f1aac50a848f100e2aaa557c27b1c05201e11c8025064e026c0458807101e28640f38bf49557077448d881314d720a4330881a8d57123c0de8451006200743558a6b03b206242ca811f047529ae0df8a6b064e3d2a355c1bf08a20cc418f86ab09f614e4535c0af004a0c9c04d46c3814e1b0a524c331063e0c9c2958525093e13ea511c331063e14042548a2292370cc418f84ad095613fa327c4ef0fd516be4eb8a48892b197432f88c2891f11fc69941fb859607ea23fc485091e16bc23f849509de20a4249864e909f146423d464f89ce285417182df119a11ec28c88d50cae222224ac47f0b5e123c2428a1505c60b7c427891b08f614645358aab092a234c32788d495572aac50a4a7f892e12644684a6b8b5e11fc27588290932213a48dc49911b1213e23f85af091e121450a8a6b05c60b7c427847a8ff30b8c16f88cd19f21fe2427c2e305be33e428c87ff1002193c401447f890a0b8c16f884f08fe09342e4484f8b5e123c42784ef103d213e24788db1116285432f88b88b5f121424782e305be235c67c847f049a29fc48d85af111d123e247888f091e1214198831f213a123c2d7848711c116be4708485142a0b842d7865714d2233c47384f50b5217644278a4d1fb52aa62d485d90d7d090e1318242891f123c554848989123e0a554c2c715512ab624488a09553123c24884890ff1123e275846315521214542848e955723ac477865311252aa63e084eb08c629b24f2c1e913c9089e113883a950b0b8c018801d1eda11762c5845c94ff0cc418f8e530b86162c27d4a6b94d6236a536c829091a207a247c829103e123c3f54a6b91b219744454a69917e239432d88e094ab3e945804a4784fe320a521c8e70cae2382433c8590cb2219a520c3530e0d28de25d818a94133b5c7b74483865e28220cdc19b090528d6429829b10d528be78588809457204c14c882c9433204c14b880a8b5716ac12d825f0b523a2a50aca19142a34e41808d8a94330b7c6b24a178af216c250ac2df015a))) (q (ReplayFast.packedGroup 6 0x1fdc01a829904d6063c24582230f8601cc4e3885903ab09e406b823b03aa08f2157c8d505ca22aa156c577142a197c221883f058e12d201ac035116e077e0ef82ac806b10c43fb8031003a1e0423f818710b200d445c42ad8f82129c54241df89d6077a132c2df2065089e3ee82e50fa9088e0158a150886227c25381ff85ca22da097c8cf05ca2292096c4451136225c328888681f30f2444740a3844e1b7a04fc59305c20e5a015c02b142a0b8c018801d05c2028c07c812d013e04bc22e82270b52176411188c303fe008c30588c904ca0622111ca15014603e4096809f0446117411385d90b520fd4242815307c20b8c170826f0cc222fc44f80230af2182c4648245071a16da111c02b142a027c11182e308ae16442664223825e027c09680f9142a00c400e81870312088c22e866105c60b7c67c82b1048a22e424382d519e9088e097812d006200740c480a30056088c1588265824e0782111c2e305be04b400e812f0062061c67c809f11b2234421388630b0a054c07c88eb04861ba43ad8489088d08561718214825f00ac50a809f01f2088c22e409f825a00ac018801d025e027c80b81df85c6162c2538456813f027c07c802b142a077c37583c883bf04bc096815301f200ac1718031003a0b7c77781870d86162c24e845711ae21843e387fd090a063c131829d0b0201cc366412f942a0b1c07c81a3092a04ba04fc1df01f20ab40968eef0d860a540a9802b05c600c400e82df1e5a162c24e8457090a07543e388610ffa235c039826d0b02027a0efc12d04ca03e450a82ad025f04b416586c2825b028c09781df0bea04b422741df825e03e40158a1503be197421d8223942a0abc2ca8e47044d077e01581de825f088c0978a15099b117407c412f844603e450a812f0a1107fe33088e0825f285407c82230146089c2d4812f00560b8c17080230c1607fc3308829024e078a0ffca15044e3d5442c88c3107e07fc25ac2030fed07fe7aa883f004616a42ec86bf0ae600ac69a8a1505c60b7c64e88b9090e064c25a81ff0a660b5480941ff9eaa20fc01281ff1ca213344f244b585c60b7c64e88b9090e098c2db878d0ebe3d8c2838542844f089c46586571185089e330865911dd088e07c802b142a088c2c48227055a1bac24a87e50fee19644014495955e1ff21e4c8e70cb222fa156c5a701460b8c170860b0492380a113c2230b12028c097843101f200ac50a82270ad6289c31082b12095089e2c485a705c60b8430586bf0dd6177c4338159195e0a5c439865910fd088e097843101f22854113886504c6161415688010422056424b88e50942236c21384470eba1a1416a8222855b028c197831f07ee16343f288e4844f089c50a802b1a6a17c409780a3055a169440542ad82b204a4657422781f2285432f88bf01f2285432f82c70fed04be07c80a300562854113812e84e712a422d422785c6089c1e48245916e1984468422785c60b842d3864f116e1964467861b11a904be07c8a15025e234c32f88b6825f00ac327812f03bf1694414412f942a03e432e84d9105903e640980f9014600ac09780f900563752097c12f03bd03e64478031048a007407c8f2d052a222411388530b0a09cc449826583aa38a2113c2ad102503e650a80f9112e099411342739112054c1718031003a0b7c429818705523274374888b0eb6121c213844684cb03e4447824501460cbc18f8031003a0fdc2c68eef0fca061a07cc24501460f841fa88871102223c44481530062007407c8265112638d481142658b0600ac50a86551136176423f8621111616542438853071a1f6207cc8890b06054c0158a15090a03e4449865511360e342ec87d90c42165442940f9890a22242c181530062007459484a1030e222c07a8427018a111c39b80f8848b00ac50a82e3048a09942c88621110e115c2ec889b0caa223c253889284cb00ac50a88971a6a17c4678424582a600ac171829510260ac41568173112e214c3f9858104ca088c372878f111e09cc22b858b048909ce0ea824584e6224a051c0a3048a225c01586250562204a122c02b142a091424a845b111227042f78d34892b285401582450df61b8425a864f11121a1c24a87f28d0f12b444744b5844e285224ac1590d0e204a122ca15044e285401586e105c6223c0ea8245142a00ac44786e1006200741638f2c83ab00c400e84a7095a3cb2051ca15096a197c45f8a15005612d437086bd055a1254364812103aa1b8c018801d004a0c9c69a85ef170e313c4d98acb013610c40c3827b095a06642a380a3038d125624a8a148d93285432f86c9117d1bee65e85ef19711b8e16f8d1b0bde3452364c02b0c9e285432f8d350bde32e416388b710b205643fb46bd942a00ac35e86c90c9e1b8c4128d35095a17bc65c8e8910391b8e0158a151a6a17bc65c802b0c9e1fac777904a8d7b285432e86e3105200c400e86bc8dc700c400e86c90f82062472088248d93285432e8828896b12d4364802b0c4a0ac45358a148d9312d421d8a148d57166422f44d98056169225ac4d90d561b0c25a82ad0be912d636188650d9209ec2e2801d005e163445487cb13c212d2364c8650056193c469880102b232da327c2e30c9d1b0e01582e30d86162c22b84a711c91b0e018801d005e3bbc432818704f6421445487cb01b2) (q (ReplayFast.packedGroup 6 0xcc418f82e305be140c0778c9d103e0a9c7e78d7708ce065429e806f03d63052153c2d905d60bc4391867b018e1ed2139c025064e0b7c04582ab04e2342404d853716fe33f45fd87731dd908463ac86e5142a0b7c45b88590486206c220808b0bf2174c2e8887304820aac5bd83010939032e3ac86e50886008c12285fb0a920e9c2e780cb0486214423c81ef84e21dcc41a40cb9e4e38b4726406184ce085422180230552091450a866505c60b8422782e500c216740718577130223b41f2857d03de111a030c2a904ce08542278023048a01843d286e70f2203247ab82a70f91032642c886304de15f2030c023055209141338215089e084406482e5063e0cbc50a866507ee110c2d482e305c20b7c2fd85490b96134c2b880610196218c42e848d1b5a14f42298cd10602331a065c31f065e0fdc13182731e060c5c06587c884e70b7c81540c987ca0e24461885911721234487406182a60844221845b04e6121403088590fde0f9410183a7101620d4138885080c30c7c1978a150cca0fdc131806111861ffc1f282031c4620a4422827110f101860a982d90b72243c3c680cb071203243af8e230bf615242a685cf0ba2393471b87690eda379c3528c55092a207c3f5818f00c21bd4179846a892b022c0f1811716c5113e2218023048a285433285a9003a0094453885504de16d43c786e50eb2090c0a9844f092a116c139853d102e022c03b9092892b0b7c29b853b1aa5117e43885371bc9113e22182e305c2167445085710882172c2fc421584ce008c1548245042a167c22f88a704de15d4227445f8aee15e4137844f8b6a1e643898f51044d111e43682e510e909b613682d681bf0ad406f421580460aa412285a9042e17942e58267042a21e415a88c30b320b843e4826d05ae1c343ac87510b0a229a10ac5a9042e172c2cc8023048a2854171801d004a0b7c13785750b6a1e3c3ac85f909a6117c10a81750a7a0ade03b903284cf008c1548245142a199447588c704de15f43c787990dca1c4c15b844f04ce111c43e4267942a19942d482e305c2179447682170ae6165c43288a904ce1f2a227c665052a113c43e82c90f29113e14b8a2b089e219215bc023048a285433288eb118e09bc2be87990e261e3417088d305ca22a415b88650907166c2c24447856a0b5a15bc26f142a1994416844705ae0adc15a884904e221f2223c20f04de0b8c16f829710fa09c442487e30406200464e88db0cfa1f2a154c0230552225c2668583145d0aa644388930cb6111c444845d05ca1414440878d0f1e1b943ac82a90b3e120a154c75f11120b94440865b0aea0b8c16c82e105be179447682c90b36214c40982711076126c154815908821fcc10585f90a92327436d85cf111612d40c9850b1ec5111e443865b0aea17ac2d482e305c20844445848d0b621e3c3728759088e179447682c9042e165c429888107ca125424dc29505191256154854902a6134c40982ab1ba9111e44b8575005e19344358447092a113c51544958ba61d441d3888107c2126a223c86b0ba6214c223849510a621ac171844712220aa444081531d31167e2cd82e10b0b035c1ce448390a621ac22385d30552110478a42718bca1e4c241827088ff0b7c6a9445d890a126423f424588ba2aa42668591048a0b9444f8661114d160e2c88aa88af716a417182e10bca23b410b859b0af511fe23f80348afb2854332882713b616e4469848d0422236a26cc0230cce1364017444f89d6113a2bdc8a70aef0b94468456b85ca1f12284c509111d13662c48aa8899b164c55444b587c61c8224ed0a71a01126e170859b072d113e0bd844e892b134c78a42698af609a21d2c3a51001121e469885b053a222223cc80b0bda20a2227c2e30d55085e17182e1042e4142223c3c91469066e17182df03351116127825d038d09d619782e1064e0b7c20a83b084d309a47d782a684db09d41368892888716042ba886288770b7c76e403589121fe424988d8805f00d40178896884f0c1c6884403880622d21e4c29d053221421d2c7ef053a1fca11dc25504750b0e05c806a811f0b0c047426784ce397a1cfc03d20310e361af8f1880cf07d4033431b86c611e2017c5eb005d017e10b805e85973f9482a42c78d8a3bda156c355063509ae01e9014847b00f456f423b849e4072109c2db042507fe16e8f7083ab165c2cf40efa0961faa071c1ff113d00be01a826b111e077c444802b005e0754077402f806a09ac443885301c600ba077c2e5110100be429888f003a00bc3de80ef110203641f280cb18cd03be0ef888905c216341cf87e5018a1fcc03980ee81c700d4135888f03be22242be823d113608ec445832f063e0fdc09481190b1a0a3c3de87e510d6099c3f984910536038a135ca1504d6196c01a888684f312a4275817308b509ae01a8892847b18ac096c12d142900d650a80350c5604b2111c8a905ca234a01aca15006a1172108c49b08fd00d601a821103be2392108c03511ca00d4479823b11b6234c01582e305c20844256880105ca22a42c688ed044621f2108c0350f02234c0158031003a0b94454858d0fca061c108423b894211fa111c7cb04da01cc1d2848b031e0a5c4e341d58b1a07543c04035942a0b8c16f865f0aee0ab422284431bb2422c0ef88b90ab2179445b87e510e6) (ReplayFast.packedGroup 6 0x740128485006214d423d808f00c2068c01a827914d9023e00e801309b2050413a81931a61018601280610932124446c40618ffe12343fd403180c20092017c4bb01c2135a012c02f0142023c00e801300560b7c012809f0a6227240f68030813f004c6994025813e00bc04780250026007469980a1002600ac29b85311a6a0b7c0a089c9006218ac0ca409f80260b7c689402f805e023e009802b013e0072012c025003a004c015808f013f14f4699408f80263482012c08f013e004c699836f003a004c01585370a6234d401780310142004c16f8d1309760d2400982d905da300c01281ed07f60dc2047c08f013f004c698408f85c20b7c04783b11159023e00e80130056023c69985311a6d023e2838419003a004c01582e105be0ec4697819302523b0c3328cf1110621bc14c88b2804b12ec1a8872f0e621dec286840703fd0076012831f064e0dcc064801300560cbc690801d02b2198c3018275082234bc6988419117d007618f832706e6004c03082df1f4a0074015864d05c2238445288bf0af2285c3c6873b011e22c41da80db027a1f1a047c0e50fbd018600982df123e109a012c01d065e0c7c1fb8013114a22fc01288e48063004c69b402587ca34ba00ec01d004a0b84091839c804b009400e820f07c2004c015864d06620b6417082df0ae6164c2cb859b0b1a0e5476881ef0876037c25b8715037e0ec404787c7189a34846988a4b1a26293c65b83490086239446788b110c2135421a83a305de031c0ab82210dfa19ec2e88722805f004c2474025841e0b7c2a8801d002600ac19382df0eaa295200ec2e1072e163404f8060802703bc00e8025006203e4197831f05c60b7c64e802f07ee038c0cc80cb1abe00bc07c80310446004c07182df004a0cbc18f83f705c632740cc902d07ca136417682751139032e07c80310446032c16f831106062ab41f280ad1621066607c88a305ca2332017c02508c2004a00ec01d004b00c4017853d0195007600e802505be01dc814419580b628da07cc0f901de129c009412f941a1cb207cc01d004a0b7c00990290b16318403b40ef80620c7c19383730195028e0cc8524806300c4009406f81562eb2018c06f063e00c4193866906e500c62c4806f063e0c9c2e08031094e0dca018c2df0b12171413d8eef014600c400e8025030e03e403b80ef03e1028e051806f063e0c9c1c740a3814601bc018801d064e0b7c2d381951e923d2c01184ef09ce2ca43c0884b1eda03bc0978cb10606337a0cac2190bbe05662d385890d7d04be50c880e81f30ac47de406f8026032c2c4801d004a0b7c0ac8a15025e1f040ef807701f201bc554412f82b2032c00e802505be0adc009827b1652421409741598196004c197832705be198c20a82750329032e009801d05c20094017864d04ca01c4053807708fe16ec0df84ab100e12b441281e3052a0e6c1138a2f0726032a096c58104863e2c2fc4013842a004c0ac812d09ce0b8c2c88457095200740128076842b004c0518159025a139c171859108ae14f4132419b9a020c340cd420f864e083a0f8caed060a3312009c01303e108460f680411dd9028e00980a31429083e18f837282b3056409683f5013d07c62848673142907be17182df090a29fc24480350ff233e424987fe833734041808cfc832b40dc0c9c1931196100c3f3419383261f6c20087d68327101420588ac825b004c337812c82b3038c00982af05c20b7c0a083b102b2100445782e51139056616f9037015a2cb20a0c32f064e09d420840df896e066c25740cb8ad61efa037c6ad2075004e009806f00c1023e16f871a80df01bc009808f064e004c18f837301930b7c5328a72811f1334097406f80de160c009831f064e275c1b98a730b0501be009806194d219d450a40138552099c009829d05320184431857b10f1018613382a900260a7414c82cf05a60a540118245142a199417182df00c20f2440580c90bca0b2414782710f1a03ec3e888350ebe1aec101808f074a327442e848d032601bc2348279090d01be283806f0282192a030c5750046091450a82e1019611742d9878d0e76120c03040cb8b52085c2f2845f02f6203a030c5750046091417082df01c61174223822700c20b941f289b501ca0fe41d888ae80c30a3c40b8271107a080c3fa8113046d004e13382150886008c15482450b520b8c17082df00c2004c431820f04c6032c43c88ed0b2e234406f82d70e1e1c2c373824302b220a43ff8271193a211446c87e10cfa1f2206fc2a905721f82065c263056a174c06588d1065a17e422081f081970ad450a802305c60b842cb857108be054c12186e50e1a09b43e4401384ce085422180230552091413785b500c2099c10a80230552091450a85a905c60b843c787990dca1c4c009859711da15c422f81530486214415a826d0f71004e3c78759055201841c08267042a110c011824508ba032c108801310b6037c2fc85d310a207bc40540df888211e40f780df10a1004e1f1878f0eb21b941378243044a004c022871d1d8a011c50a85f90ba621d4139881c80271e3c372826f044a090c02387590f1a1d7c50a866505c60b6416f85fd0882055c2fc85cf0ba6065413987f1193a21dc11f82eb05e21cac00980c70f7508fe3cc87130f1a1d7c11f8fce832b10dc0ab8441008e))))) (q (q (q (ReplayFast.packedGroup 6 0x64e0c9838f0481064e0c981290482064c1ba83d31ebe01c402182ef061a0e546da8225201a0a2c0ee880d05d609fc6514395a0420e2c65142ef85de0e54112900d05160774406839d948e33c21cacd3106ea0e54639838b19810e5601f89b1083a34e2177cb6b17162de45ae81ad07262e24112900d05dd0e4e1a6813703ce3cda0c9c24103260e3e7af8307985a0c34601419383260e3c120804307263d7c0388117072e0c3466f8ca31e8a0b2434790210f120c1c6da4393871e09047af8d330e7232da0c9c38f04820e4c0c9839d04820e3c1c98c0303273d7c0388043072a0e5c020830d19be341c6518f4505921a3c81087891b6a064c16943959ebe34bc6998cb7007e020c3478c830f123a1c1648d3103ca0b4c69c439384820e3c1c98395073b3d7c1cdc30d18590e567af8395072e0c3466f82c91b810e567af8df1072a0e5e1868dac872b3d7c1868db508320eec82d811318d50e4e1c78c031a5e0e4c6f88cb7059234e21c9c0850d221cbc7eb8d30871f09047af83858e022e12120c379070a09040218b911a2604a40218c0f0a56010c1ba838f1aba08940ee8820871f010416b8d6487170d3420e87891f350bbe0ee828b05dd0e16021838100860dec6a9837d97fe346439c8cb284830de40218cc500860df45c88d1300e2010c1208d5b0086303c2428f4505921a3c81083071aba045c3c48c8c8483010c6ad8043181e3dbc34780410a5612140388043098e33ec1649021048232343c48d5d032641fa120cdf1206e10641dd82410712044c62b437d80860df41c0cd531a210df6021837b06fa010c1868d5e86fb131c5ff8d1919663454164803f1d0e347c0f289b10a5a41fc20c8d1686f738ac5c0437980863532196c349069a304a194c1e7054309fc1508f910e050c9e0208104860f14b430a8dd685bb385407742c789f2085471d420f89fa3d0479d40cb9ede021c01f8cb48087010c1078fc7060d010e0658043023e083e163832681c7091472c8eb48197032c163820f01c6027419640e386022d244f780e30651032e065820f858e083c1bc805b06a60c0416e811b199e2c741bd8c5e86a3029c5cf420f898e0cfc163832700f2083c1808d83058e0cfc1be832706020ba41a88d010c3a076c4cc855086a3041c180835119010df6163837886f700e403a435186020c1457042c786020b1c60d830106a1070e19f84fb03860fda163c0a1058d0dd60ee9086858f3dac163436b806e3b5c041407583563f7434480750d3d055e1c2838b0ee9010e0ab8ecb0085055e0ab82c7860234820abcf6b01970c0469082e901422982021c37501960de4193830706f6055c7e3836b0086016c1a9830105ba3f74344869f15fe06ac03ac2c700e9055e29584c706020df41828ae10782055a1bec341098e0c04113830516420eec0abc15707121cfc38b8045086242c42f583ec86f70c0456a830518950de6053832681970c04065809d1835032e18080cb16910dd61808d8086d70c04667430786020c1c6c2435194123482157c2af1fb90ce67438cb48663028460d40bb817a02ec1ef432fa1361492196c30118350ca61808da5157d0c9e1808b9e863f092412981c7207d05e611f817913f90c5e0898cac862b00d47e543099c2a0b62180c30906020a045804303898a07a404286970d1e1a4473a877b0cfe1bd43978207200e082471f85131ec23f2c4ec865901630ff405886ca85eb3bbc77f428186020a0476582aa830300a400f818085db075c1764279867e14b413c42f3861e2b0215ac0191f550a9e26582a685030ad414042f1898a3aca177c27f10190bb6296837485d704a468342e39b6210646dc42e19eea284216fc6910da215fa16cc5f720ca3a0a16bc41d13610b4e2638564859300fc20f89b0856f3b5c7a242b5814e4132158ce6b1c610abe75e86a08557028460142a9877610647f88fd681130224122c36704890a9e1eb81ee85030c045c2424587ae133c0f740e386d60cfc263852b047e3e1c0718f97048909e62638ece84eb2fbc0f58cbc84e70d9c7c48e8c84e30064798426f97ea36645e8426786ce0854133426da00a2dc2133c3671f0e383c0f74265803a0dc2122c61d09f505a67f682088027004c0b44179802605e2121c01309c503a600980e8847f004c708423780260bd2113c0131c0d017e009805e844b004c83b4223802611220bfc01302fd0176009805c8433004c645421780263f2210ac0130bb5083e0098f4683ff004c47141f180260e820bbc01302ed07be009833883bf004c6e94033802600ca0ccc4c11dbe3ab46ef419583ae3f0a0c9c1e50209038e009852b067e384419480e2820f079c083412d883a14bc7498370820f09fc1e381371dd61a7435986d1025a041a0acc4c503da3fbc33f8e190da21a8437b86d90eee3c847058eeb079608248038513026a0a0416a87ac82af1a7475f414181a2001c705413d8e5e1cb4368869b1c160024702412d801a073207cc5e7052103be1dd841907d503961be8fda81c707747a040e183e6378c72a40df8c023b4a06dc4c503d23e4c0aa40cb813a2e7a064c37906f63bcc23e40c78b2e354204fcfd9062a3dea047cbb30e122d2a030c0131e2e41dc46240358baa3df2018c95712aa122c485402b853a04b2012c0ab1709007636e872e8027004c01582e305be) (q (ReplayFast.packedGroup 6 0x11b406a83770766054432090a909f50356010806301aa11b4263836301d6044c01c805101b21f3c32087710a4e3d7407c81e502b606bc680825505aa325c13f898a835f0c346978c8319e20a8469c415b9b0a056c6838dc105aa264a0adcdc1083e36b2051cdb30722028a075c02100c600e4263805101d60536069822300ed03ae01c8363098e3e1c01080a101d60b0c0a68ef10aae1d820a6c0511dfa061c7d6814d03f2098416981ae81d700e40288363098e3e1c01080a100c6113406a81b503f211b4797856f0f9e3bc406c89df075a0724122864681ab00e4028908d0041028e0518987131d028e051829d05362622051c97d053225fa010c2170072071c1b184c7004208b405181cb0399008601c81c706c6131c0288249004222640ad8fac804300e402881c702260a2c01080d501d50926126814d0146061a075c03906c6131c7c380af00f601a404d8033152a148433980eb02c60bba075ca950a420794034827d1e1203ac2c98919137a092468642ef8ce60bbc49c8943052e252a177c9e31a19008601c80510226036401083630072054c057809b03ca0bac33981b71a02095416a88fb120e260c079899085d7148454a4255994234b41938baa849332ac5a08d49178600ec08241c784a6071a0cfc19f03f2149a0eecba503ba349a122c6750c663b4a0e3c249038e41e20adc899002a056a111c16502de00cc19284fe842f07dc05740a3888a028c0e341cd923226e2051cddd014507165d58d9518ca1e7c696419d818e0be2075c0b701d5056e73282f88117056c045830d15ed064e31c867282b7022c57d41518b2602da077c9ad1352195c4c940e386260c345854097926e257414e894881170c3c1898cf4807300e41bc82eb068201e426383631de6038c11283cf011614ac23889c50f6e025c10b40e385d6022c03c83411de6038c1d080690339038e2958363098e11c43db807906823bcc1ec83db02a2025e12a82531265022e0c9803913d101167138d2c8073064c01c8043161e3e9401cc2eb00f200e411289d70682131c1b18ef3079e0bbc295808b1f0e088c13c40398326010c01c80ef05d6025c84781db13ae0d0403c8ef3008a038c04540458072064c66f8045061a2ba204bc0390326010c04b80ef95d60c3c659409793ae0bac1a081c5044e025c0ad819c812f0bac0e289d70072064c077804515de2b9c5628341044e2b6c04b832915e907160c981c5007203bc5628aef15e22b9c7eb872d0d361cc473a872f0da20d240f38fdd041200240e682990551071617589d7008a05460ad81510339056e03c83411de601a419983a0808b0e3c01cc9d70072011417581db05de038e1a084c700f20d9c0f783d50a563e1c071404585d600e484781db02560d040c9804302b62cec0228b1116262b4c1dd81c5162a3ad44cc8afd086217ac36a41c5861a2bf2022c19305d600e4847815b068201e4779808b008a2ce41868b02808b064c175803902b6423c03c83411de6022c1dc8b3b03b604ac26381c51fae1cbc398873f0e2e39d404e8245160e2b64022838908623cac1f34245835a0c347fc8ac8838b2cf41868b0482b7056c1758043013a0cb40d5830f038a2ffa0adc2eb0072423c03c83411de6022c04e830f20be272c19c408b86c6131c29584710d6100e60458375007203bc0458043072609141a6815a87270c3c677415b80aa06ac0a381e702b509161878bfe838b01547fe408b83260bac1a0808b044e03bc0ce81b6812f14b4122408b83260bac07783b1033a071404b8393074e06b41da852d1676022c48543b5811624321c9cac71a0a2b748278392833b01e41a08ef306c6131c6c6852b03390ec607782eb13ae0bbc0a8c07906823bcc1ed83dd06c6131c29584711f0e1ac472c815121610e9e5678b3d020e2b92146c79302920a320a8c60d02a22892199c07906823bcc1ed83dd1bd614ac72c808b1e81025e07780970a5a14ac19943a58cbe0a646864097812e03bc175807906823bcc1b18193098e0e940db432f80da0cba122c363098e3e1c03c83411de60f5412286390a4611dc2b8860d0cda162c85843a59b1a067623883a1033a0cba1d1c51b15290e861b18471138a0bfc2f1840e812f025c295852d01de0cce18783131812352467a834d00aa0b54157425d865e09741d98f5a812f0d8c2638f8705d601e41a08ef307ba0f644eb83a109fe0ccc2c885eb144a3f34187809680eb015403a43a181160baa0a8c36308ee10bc0a8832e81df02741754097898e3e1c4eb83db144a3964215852503ca0ce41a68055012e1a7439f83131a8603bc69e433986263022175c2eb199e0ce4175837886730bac5cf83391b1a07941758193007e2c7404186971cea40021caca251de50ce61758b9f03260bac1ca8aff1a4e3a5434b868f0cfe1a6c19c8c0100aa3be219cc2eb0f56079419c43958326389a1c7c31319bd0dd60218193161d0bbe0c981b6842f131c2958f87067e07bc10b8f9704f10bae0c982eb15da0c3c65b82eb832602bc175819306ea0bbc7f18b2e85df0bac17787ab03ca41d21bac2ef05d63a1c0f287aa85df0bbc1878b8485df064c56042eb83260bac18780431a250bae0218b0e832702840c94241923e354c68c4193814e064a0eecd8f1b463aac6cb41938326306c0c98241173e333c7af87391b09) (ReplayFast.packedGroup 6 0x11b405d86190c1215c406484ed12b603ac24989a6817713f428c81ca817300e40518019003e0bb471440a3807205244f6409b8a323fa200fc03913da115405e801903ae3e6405d85c3017200e40eb844d08aa01341b18063038e02fc0ba81b5003e008c27380a301360acc7ed877111da11941d78560803f00e4026836300c6071c0eb80a7017e059c7cc8431098e1404304801f004e0cd445d8771024207144eb806b032d02fe0eb84c7207e026c0c08b1e8173036427380390032075c05e8f9913da36cc22a80bb0b86029c2188819017e072c09080b881b3006405e803903ae3e6406940d5837608a413e40bd93da02f401c804d00c639fc1908363038e42a431f8fdb0756104a05ec03908aa02f400c85c709d213cc33a80d39b66075c4ac40bd8072006427981d704520acc12584e9017a19c42f28292817b00e44f68019017708a40dd8c9504f902e60e280b79b820c3469c40a386c60eac1ea841281370f544fc408b8f0238a400d4051847e011603c80ae8063022c022402b9b66268a00cc0190043029c4f6401f86c6018c0e3804d1cf200cc0728ef2803300c40108019007205d40a44019803e00c401c804d00421154226801909d2014409840198062028400f8063007201340108455089a131c098807d00a239e419084f7003205dc23681af0055006603e8019022100ae1b18063038e013403b846d02ce03a4778401f805600c401c802100c601340b680d3003e00ca015c031007201340108455089a054c26384d30136028c29684e909ce01442b180b712621e4c07c8291163e172c4428809102200ac41540b79a1a224405f814c8147026c01083630226028c05b84f31c96208410a40b786c6008426380e3126234046868c951a06268a051c031014200e404d82c106c6018c0e3804d0042028c30080b71fb609444eb8e790f0e07e440240b780c6013422a80bd01b202dc17c40a38226026c338828f1262040a04dc03100c600e4026802102e601da04bc0d503a101461b18063038e01f473c80f2806308b41b184c71f0e00e40108455089a02bc03d8069013601444e98131144a090c018817f0212028c10e4031804202bc03d8363007211342638f8700a2274c22a8131144a090c07981f70172054c01889310f260a3451890a90ad2075404b4051815e01a403d802100720144069817e80a3131c1b18039015e044c07180b900a20c7c034807b004202ec4988030817700e40288363098e3e1c22a844d09e6090c13382150176067406c40b980721134010845506c6131c7c389d309ee03cc09884f502fa05ec0b58173015e01ec034809b03ee08fc0bc803303ea02ec05c85610bc609f4338909c8033006476d40f380fa0e5205fc06306c614640f882fe80bf1f3c236402d9316260c14d899c804300841b184c700be17ac098807d01e600b427784ed044e2c7c10a810d08b202fc085cdb3128224dc14b8948805b03cc010813100fa017c01c84c7021e013403180a102b6042c0dd8f410f4e0624016811082b700e40268021026201f41b1815b0f4e0b1c1258df3041d056e0108039026201f4263801b056a13e40888227021a36cc081898d13260a5c4c2410f86c6131c7c380f3004204c402f8039015e1e8c03481f703ea1d4c0878445207a042c10780191e65042e03e84c709f2042c0ef410f8072274c1b184c71f0e01f4226810f0b2a0b1c6f98b0c821f00e44e98363098e3e1c22682b5161a16240e640f3804204c403e805f00721134263852d1fca18343008df101e6013403180a11cf211b451287cf022103ce2968fe5026200e422680af03ee28c44e986a8817f340468282a91a1e0c34679405f80420d8c01c89ed00c6071c0b7852d026208d40dd8fe90a36146405f887b00be172408740978492025c84488f5126e24040798950812f025c0ad88ff128e0d1c4a74249927623e44a980f31209056e14e893d11fa0d1c49a405f80fa01340b2805f00660424166410f9b66056a085c10b163d02fe03e802306c6018c0e384f103be3bcc08780bf059a3bc211ac149007105be4f680630072013401084c709f613f419283211cfe0284098811102de04c405f836300c6071c15a8ef108da06be3b887ce82230d8c2eb81110f260a34293828903f10526031804d00ed040e0a88d0081c71e4c0a4828a81470bac2f4408b81c635241878b408063022c6804021804214b40518363006213b471d801f042900c6010852d01461e0401c823500460144226836301a6035c089822d00c602840e381af066e00cc0a2816500623c1452f887a806336cc01881cb0206242c856895480631464018895d12b619744a440318062040a0d7c01f002505be0b7807682a3054468340a381460964124811300c600841b18fe908da146c28c82cd01f20a4420a85690765056e0e581ae82a30c34678414d9a02343468181ca814700e41248113098e0534010852d00460a2c0ad8ef1102a018c1b18fe908da0b0c28c8e6502a207240518db303963432126c3d71e7d0926010822d86c602bc0348216820730f465586f11b9a040c6e742178746026a0e5c9131dea26bc3298994838f16b46ed41af812e34320adc051211905361b18deb0b550356446829710bd008601c8021098e018c028814d01a903ae6518c2d1b6a04dc48440d58042018c26380eb04b2))) (q (ReplayFast.packedGroup 6 0x764057803380c6013400cc1bf00ed005600a8127003200ae00980b70115007e1808bab184e28246964019802a004c02489bd118216a432185690ab2159c10c836d067e004c4de82bb212a13ec0b5817d0c92190c2b4811904b2230405780630066048c0614017975228246124015808607ec0158043003e004c03d8649212a190c12b824b0ab2178c24085c3015e004c1b68019118207bc27b891d002a005c14081dc80f702bc0218095009302bc64a8048802b340418080148057010c057807b0056006204ac9bd0033004c00c8281011736a46138bab1e0e34b2021c08b03b2010a045c043015e02540a481b502c6022c009804d00c63fa417c842d09f60c9411b409580860254057408b863a0caa021cdb312b1007e09480d28027007c0508013008640c203dcc95011501ae1b0823a80c31bb403040678cd629ba028c02309bd0116131854e8073406c4cb401f8072007c033804508a214ac0df84b70072007c228827900d5011600f80390a56019c0df84c700f601141b38639033e064c1b38039003e114429588570896010c00980510b76025c3008e0f2011025e00f852b1bad011601c801f00ce114429581bf096e01ec00f85bb0b7e14ac01c845100ce06fc17688570896010c00980510172096431d83b7013618042b88045144a030405e837f01ae3bfa022c043002600e400f8fc708a201ec17680450086004c00f852b00723f1c03381bf08a201ec176805110ae16fc05c863b013638bc2f58097017502f607a8399056a0dfa04bc013003e00e40df804d012e079416640bb9a2234545c08d1705ba021205cc1bf009a3e0204dc01f0a5619c403d4045808a2dea04bcf6f0d1e1a6c03b805314c2249c81b407b8072007c228852b00ce06fc25b8039003e019c228806b837e0bd2033c039003e3f1c057401b9dde380c0de801a80bf01044d8405d883e10746b3405193ae2972024c7811c523bfa022cb95168e041c5af402d85aa00b2013cd6f173a347c3cf8c5c803f004c0218241070100666ac8d1f061a35e200bcb971ad235c468c8eab19f900560cd8cee802700e4009801703420d8c23889c50bb214ac26387b71f0e11442268019047618e40c184b11dde162400a86450ae100662958363098e11c43db89c51f0e11446c6844d1e9a14fc7f08245037a060c1d689cc802f0684009852b098e00e4228836308e227143db8f871f8e3d7c2268017047618e431f818309623bbc00a82ff075616f403380ae802f004c29584c70072114427d83251f860d8c23889c50f6e3e1c7e38f5f089a005c31980af08e20d8c034806705fe1f3c0ef84b10b7e16ec13083ad0ae1005e1b184710f6e191c2b4855904ba0d8c23887b700d2019c17f89330f9e093c0ef907a8027010c00c83d3003e004c112807b002e187401389d7009216bc5108787064e3402013c3630026007c03181c70032005c3038617007211342b883ab14f9005e0d08019067e00e400982250052009c00f83d3089a131c094900d051609341e683f7201a0d8c03181c7009a01ac5408ef100be031c0c340138072007c026801907a6004c128825313ae017473c8a7b1442282c3c381f9043d004e00f8019008a00e4009802900a2013400b84e709de06240c2827702461e9a00bc019008a00e402880130c26005c04b83d300f622ec05c409791763432022c019003e011401c8279210e02560b98148808b004c0288019067e131c02284fb012a343403d801907a602e204ac039002e007c1b1809b1129017e1fb8a030129011601c84550026014400c83d306c6131c2e0804502f613ac07188c1012e3432022c03908aa170400f8019067e3d3c1b1804502ea3fa428c88951a1a20ac408829d1011011602f80451a1a20ac40882991019011644a851f0089017e14f8044802700e400f836300c6071c00c833f098e11343828b1f07a20f3c7ed82790a061de4009805f03bd004e19f83d100c6071c1e78fdb0a0602ec05e8271002502f61f8859c81770f4403181c7079e3f6c05e85c8817330cc65481071b75028e1868db480a304a400c404590221fa41018804803f006400f80450449007e05180510072094412c80bb03b2007c2ae80c8803f007c05c40a380a202ec00c833f098e02fc01184fb07e6028a05fc03900a202ec0ec8019017e111405183cf01930ecc7da80ae814700e40ec833f014502fe01c80510176006426381d9003e0cfc1b180b90c2e13ec05e8efb042e02ba05ec55d049e08bc1d9801505f102e601c81d900320cfc22680b8817700e400c84c7003e0cfc226836309fe140c0118705008b01ec022401f84b6007a05cc779014708fc05740518072115400c833f089a028c12d82510ef20142051c03908aa0064226801f0146274c3bc40a380320cfc028c05120c1007e1b184c704be37ac0fc8528803300e44f6804d0032075c00f8ded05da0d8c03181c7089a048405183990116035405c80bb06c6190405e85710756105a05ec4c70c120a1c12640bb809a075c6f6873506c6018c0e38261075e0be205cc2330c321672051c0390032007c08b812105da36cc01c801f00320bb405180b71b15028e05c80a30072007c4f680bb02ca018c0268363098e3fa423680e70066088c28c8884817727b401c801903ae007c026836300c6071c05080b9031200a46f6844d1fd2) (q (ReplayFast.packedGroup 6 0x3c7c73d40478bee0242016c1e905be3ac200fc087141a1a3a00dc01f003600b40248d250232011c64d80131b36010402f8d0500d3021c34b867f1fdd017e30e805f01422c8202fc0131b3607a470f90731b2e065466940498036007c024809d17120c3c0508ac28093006c00f801300920284817404986023f546a28d1705be01a41b287771eb100b600d8d83003e006c016809d175d00fe1a58042805b007c009801b005a351404e8b8900be00fa023c09d174500fe7ea87831a7500b602080830d2e1a4473a877b0e5e36e41a584c503d205a47e5401b80360464023401b807e006c316864d002600b468082d503d201d2016c01b008e00fc19f802d05b60d54316864d002607a4024805d01760f1c0eb8c76808f011c00d803f003e02745d08b8307760b6c024c35501b5011e024803e805b348400dc01f0c9a004c016801b050a02843d59032805b00fc20e8355003e19340098047067e006c3248ec3212a394414282bb049613ec3d5830100f63c940168cee80f702740eb8b81122a32ca024c4c503d20b7c4ba4047807e0d5400f864d0026006c14287ab060234543c1872f013a011a00dc01b007d011e16f8b80807f025c009801f083a0d2401f809d176a01044a6403f813a2e341b8872f0d223a540508b08803f007c01f864d14f6005466980131b36011c5d180a720e62c82023c01f007e004c6cd8c1f1e0e349201fc01f007e011c31681e90c9a004c0248d0105aa01d64b58285133d012632680130181011e01f801f0c9a004c5438d2b002a33640098c2506ae011c68082d5014e2c9c02a81ab1e69011e0238013184a0d5c16d812b014e318c03a8b26807f007c01f862d06aa012405e807a8193011c11080b3018f055c06840c39e8a386c29740bd83d20176262805d200901ee326807b141600545f3407b80f63c1c5b7407b802a3c1c4f74049807e0d54316801f0c9a16bc600801500f632d201fc01f0c9a004c5438d2b184a2ea400a804119b23d14347869b007e012468081e7020a323a024c01303ce3bac08e8c9e807f004c6958f450d1e1a6c6c980490776416c63181e71dd6044c64f401f803e049c01f864d13ae00540098db9017a30d40618bec817b004c32689d7002a007c01f8db9017a029c1a580c70f060c3c59b40c78e5e1cb4368869b1cc2401457840bd869634ec65d801d803a1e0a01fc01f024e00fc316801f0c9a275c00a8013017a03041a4841d06e21cbc39886d11cea031c16a8f3c818f40145f040bd8c5a0d2420e864d03da0c0406080c706e21cc43968e750ef61a6c39486310a263c8470585a308520c6409d813900b21034186846b0eca1d9c39e80bc818f07b41a4812d19e63f5c39680a70d36398457b40c18682076c05dc2bb12cd02e60978fd6807f007c32689d7002a004c053803f18160c3c568403f8026029c01f9035014e0d2458480550f2d00fe65f830f15e5007e01f8baf0c9a275c00a801f007e004c6dc80b91d9a2fb205cc34b0c9a004c0f680b91e8a245434b8e750a5e0824844865f0c3a07f44bd40b99e0e32ea04dc2a51edd00fe32689d7002a004c20e8349007e0994009864d13ae005401f8b71069210741b8805f85be1cba01fc349083a017c05d841d176a00fc4d8405f96ee32fc02f8bf0803f19344eb80150026007c04d80b9069603040638b4f186a107c48a40c79e0e2ee4061c01d043503065ba8f0717d902e66748bbd1b960b2461d409b8172007c32689d7002a026c05fc349083a099205ec3010752154c80386f8817319344eb8015003e026c16d80b900622faa05cc64d13ae005400f809b069210740f683710e621dec05c409b869210740098ce3013602ee48a8b548137004c5da804705ad007e32689d7002a004c00f8fd506e21cbc348809b17123d1465d409b803e004c32689d7002a026c7ea83710e621dec00989e5017313140aa409b971a302c6a082c9197d025e0098d8880f713140f98e5500bb1b5c2894043883e253200dc41d003500c626282e0805701540f98fa0803718b44d64015802a006c03c834103b2049408a81271c5e00ac686803108a23aec10a8459021500c600d802b014e00c2015c01b024a00541a08013024e273c0ec8e5100ba169c2c480431dcd006e00d80af009a004c01581bf01160c04846807a8057006c015404388a2325200dc0430246006a04acd891e0e348200dc0430036004c00a8e5100bb03bc02e86610cb226fa02ec0ef133e19544cd4029a11a354a00dc0150c3a02bc07a801b037e38d200dc5a7015e013400a801300ba114400d818709ca00a40a780951db1017630b85c08087004c00a8e5100ba048402185890c46380c2e08eef037a11440e48fac80bb004c00a8e51008602bc02680150026162402e8451037e006c0eb90a109f203d431181870bba00a40f78095a11a0db202ec2a3002901266c9841b1b35010e6d980ee803f107c20e8d3a802b00547e181d900260124021801e8093004c00a845100ba0cfc27d90951f8607640ca80af0066012416a899d133e19444c9405d802a3f0c0ec81950026010c02e801f803e01ee5ce8c191afe3c1c68f405d80921c940fe82d500ba005c0f4896a802f355c00b8d2a80bb0b540fe830100ba0dc44b5899d0e5e27942f986911ede2e4a024cd01060233bc5bd8cff1e0e2fda021c0151f86) (ReplayFast.packedGroup 6 0x5ce1e083e106860c04044817c8073078c089804b014205cc1b08039211a3d7c7f481a3093e06045b3831718f61c7c5ed418183c601d44af844118f100e601c8ca482ff078c22d803912be10f469a417d9ac217dc032882302f73abc6b1408f8602323201cc3e10072023a0b9cbd316be32440a4c34d0e0d04fe1808bd3143e31fc6488c75005e324a04ac0a7012903e6509813f1fd102565cf8095014203e209fc3af0756037e237847501be0b2a09cc0011a5503960098016812b2e7c6c580a11836039404a407b80f61a5c042407b80f6340207ac07b0d2d039600a80e51ebe375c2f58d871b0a348421c902681cb02840728c231d963552072c3311482353205ccd911a9e30741a980e48147369c6ac8bab1482309a044c611066a022200ac0a7002900c61808d5a802b0054002801300622e145d78123176a0b6c5ad812902322df45b080b3055900c600a8b85002a2ebc00a80050146004c16d8bad00622ed2051cb9f002b02840a48005002602e40518173000a004c09f800506921d3c16d84850602275c009817b002a30cc6e38aa719ca07b47a289150e3e1a5c34781a9034a39d43bd869b04123c8415c83ff080a04e407a417b85b6275c309866b0232048c7b7868f1bce05e40008bd7188212e47688f97038505e66378c311dca329a051c149000a02e400980a302e7300c0a6c0011a6d028e05181191ede1a3c186814d185902e60028013017204fa0b8c3011aba30ac6dc811d211a07b47fa8cdc827f30ac0008db88173052400280b9027e0d2462687471a5d04fe0098c031a5e34dc0f6813f0226320a05cc149000a004c0b880b900960c040b9811d181e3c1c6b1417380960104180817302de30a46ad8cdb0e3e05de0d1908c82e730c46718f450d1e1e240898ca682e305c40a440b982e602e40bac001185105ce63790a31b6105c6020839702df0d2420c894c82db0c346df4149814203e4002400183da0d6426282df03221a7400040f99836004c04a40f58df21bd428a8767098503be37984290ec611aa048c1e91c1100160028127000a04a40a480f501220784077839d128503be0f0879301de03e20b5ce750ef61a6c04341698e12300a0b3c707180501d64f28074826f300c69b84dd1fce035c24b8d3281eb03d409b8fb3026e07ac617813701ea040c053812d1ebe2ecc7838dc282cb0c3c0b1c1eb159904de0028127026d056e5f481579e2230c209bc13701ea07ac0ab830f1599055e09b80f503d6055c0f5815a82bb0c045a3415b809a0c341808c0f023a30b20abcb4b061a010404183010d2e23c46078be9185a3c447af8c30826f04dc849414f81ae371a09bc13701ea04ac09d414d8f12328a0a4c119000904ee026810f023a1c0209bc0f50122001484981190252078c4ac890306020d2409b83ff18f23234753830d19463d7c653412b808226da07ac0f51b0d04760df908c81eb07ac60d8005024e03d404840e99c9e1da40048f0c8033116c0f1895e800b001469a8005003236ba000c0011c150066074800500323eca088c11d18d9006605380e9000a04440968063009a0c3400c8dbc823b044c6524111800a0244074871b02063d7c0958bb282070c346de40e99b0e00160818d2f012203a408180051fae1cbc7348111013a161c0928bf4822303a48558090820704440f580e9012200140538c29061e040c384411181d202441dd82db06923da47eb40e99a4203a46c040f383d6306a074c1eb1836024416d8357077613040f38e710012277202fc2db00be398206dc1fd12dd023e14a85f712be259474d8368800b023c002809101b603a4075c301170103a61808d151fae3b2439740db811e024400281eb01b60b6c1808b930832047206dc34900820c04088894c811f0014048808f03d603cc047809103d6036a047c0eb000a02445c18d11069e02843838c00800b04ec5d6813b000a07ac07480910832023a09dc005027603a40488349061a01047b7894d0d2e1a3c20c8e750ef61a6c0f58149185236c45448a8b010d05267af8707186d04ee849800581d202440028b871fae1cbc1dd8419069222f47914005812203a40028d2e825f1e7c1c48e9681d3024409780e881d7024409780db01d62afa097c1eb1a4104b61808d6082570d2420c8fd7122a1cbc16f8cea823b0c04260870905c23042088c4191ab500161a4841907763f5c4a6872f000a3c8a087c301172104367a185eb00cd042e5d68bb5021312ec170410388322caa07cc1e112b103ae5a4805501d503d606c8b9e81e72d245c7805b01d703ac5d040ef920610144b340eb93ba2d22072c0e5174103a606d8b9e81cf01544ee40e58e0e3072071ca7114ea306c0438d8881b7306c06cc3570e0d035631b86728123360c048830d1a6102466da8091014e0302048c0c11b6e360c04880a101aa30aa06bcfe70346035a06acf5f01aa06fc6dc8baf01af07b426e84310966118c7e887770efa1a4435187a081ab33746dc81ed175e3d1426e8fe70d2e10c40d1877b02ba12ca048c0911b0500be220802e81a707b47e840c1a05e34c205dc6970ef639d43478a53180e17346a2409186023572043c4bb03da0d6426e8fe71c1613243c58f21200e14440c787ed00ae0b1475b407b8cfe39d4260804903ce403c3cd407583fa24a202fc6a302e101262608e3103ce)))) (q (q (ReplayFast.packedGroup 6 0xb9a017c0131b0204846808f6f0d2a384c34b88f11b0e0b641728fba80373dbc34b8e751ff100666618be70422336200ac02f00c600640098015003602841b081c70112025c05381fd01de34dc6018001170903be09480f318622d2c0778bf881e70d841e68129067e275c32680d703da21044b882a703de23a41d58ee90232185c148896b12f60e944b440d7976a03946854097814e0054044802f00320284009809703fa035c5a58bad03da107c4b840d7802a006400980a1005e022404b80d70002301416f872f0435035e044801900260054050802f01ae07f404b8f0703d200b449482d503ae2fe206bc09701ae2eb410d872f0da209b206bc34b01420004614841f122a2fa204bc0a1012e013408e8064812f30c45da8ce3059236c2044c0a7014202245cf80011835022604b8018805f0064009801501ae00bc053812901420c040448b47182e2fdc077c2d50059022605380f30002043a004c301014e02240f6834d060241c41b880f91886020c34b868f1cea1b1c3bd869b0412401c70582d505a21964004805900ae32c46778a3b147a14542898e0101dd03e6180804b00ee3312079c301014e04a45cd8cff1a3a039616a81e70135035e00a802f003202840098301014e035c5ff8b471822305c020803e81af00640098015005e0c040538b91069a00041808d1d1ada010402140d5883e0352065c34d0602107c7ec82c9188900be0508c1b003200bc053801301962e0c5c78ba91c7a0d4c3c581bf08a21a843bd8e5b1c7d032e05380a100020392017c019002602840538c1b1b122e7c065868f0d361e2c6a64019814e006469a801901ae2ecc08181eb185e0c046b08f5f0002370a00cc019005e2e1206ac34b122900be00c82ab0292035a00cc0d703d6006473680d5169600cc7af89f116e200bc5da40d581ae006438040c596e62eec4fa802e81330c041bd401983d6006406b801501e602640478f5f00663dbc34b88f102b604a4062409981ae0c340f58098803300645c280d701aa006606b8019002a07ac07c8b7d002a07ac07c810d009a0474736410d85aa043207cc12b01f22fe200cc0d7002a00640268701061a3dbc34b8e750602341c6af82d502ee082a086c1e3129503e67b7869711e23b02079c0411355037e2f78dfd047a1a5418c901e81af029c6c380d701e6348206bcb9f01ae005402485ef0252360206bcb9f002a34042f88048802b029c00a40958602303a018c3011a2500560188015008f2edc00980a1186600046e34015802a00c404a89d7008e037c1c280470062004c04a80d70029037e0318361038e03e206bc06306c2071c4eb80a11fd20be41d783ab01be0c1c043c00100cb05b469b4047812a0c045c8809500620c0400980a1008e0004032407783da3d14710868f03461a6c03b80531c1500e61808cff14762682018c095002a00e40188a831a6a3714096806306c2071c6d783cd061a40246de8a1305f60ebc1d580d6806302540508087002a025401c8031170a02845d683cd021e0d848048b4b01e3043c0318361038e27c44f9830d1762284c7af83af176a06e40179047211900c604a8015007200c406ac0d50555035e23a846f01ad03561a680a102cd00c6050830d1ede1a5c4788031079a03541b0900902920d8403180a1141e30b45098f5f05f60ebc61884750219035e033860f1fed03561808e9f0e0e2982018c39700623d7c61480c581ae36c201cc095002a00e469a8bb30602028408184851ac230bc1b08f0700e900e604a80a10072021e5db8d39060201c418680c52042053c6194039802a025401c8087170a043c1b089f3061a2ec45098fe9075e0eac23a846f01a9021e00a80950142023c043836100c63f940508a4d1fd20be409b8477075618146eb4087811e0d847b786970d1e39d43bd869b018a284c7af8fe9075e0eac23a846f01aa08344e18a0f010e2a8a06acfe520ad03161868099829230b2047c3010292303a01cc01507c200e41cc8095068602640318361038e023c5c280c50e0242041ec87110a963dcc80484150bc20ebc7f481b908ea11bc13080670ae216fc2ca827c818b0f84098408f87c202840478137016f0b6c7b786970d1e1a5434888f11c261cbc18a8c6f1a160e2416c4099860233ec5c883e11d06023c25d903901a9023e6f88130811339b45c0406594c22ffa023d0391a3900e609080470072025400a804b018a0fe40448071016e019408e81e281130c040918d6e808f00e46e283e10c4a011c6864019a036006203acfe91b8611c46de4039802a00e406283f900e20784032c95901e223da01cc0950602012c01c806519f604740a8406580720f841a1809500960054050808f0782019408e808900ea040c69a40758bee01d406a8b45171a279c04c40d59d0612ec69b40758bee0b6c03a8201061a3abc5e0407580820c347e98dbe80cb005404a83e1068600e40478301014202246b085f700ca01d41e082db02f5023e089804b018a023c08e8089022225e45ae90a5191101d65228bff0132347201cc113012a00e46848b7d19e231f41868f291a0d00e60f183e106860254180801500960314050803902e6018c1b081c7011205fc509908d1fd21dfc1d7849f094a01d454181970c7a03543a0407583c617dc03a896312be25942208269047224e2044c3e10111) (q (ReplayFast.packedGroup 6 0x40a00dc0a1001200740538015004e025c00d8537011600e47668c2503ce030c01fc1291a01006e00d803997ce3c1c66c401b828e006c78390050dfe308200dcc251b4206b400d402780820ba40098f5f004e335c4e88cd4804f008c6cf803f1d0d00260538009007200240508027060200d65ff834d0e0e000469a80131a39009e6008d11056e32d2004c0a1001100665b78ba3175202f45d54009803200d400e80a7002a009c02180130a6e04a4053800880870c045a38b6d08e62e62013c019014e2d245b78b8f00b611cc1a98ba7002602445d44019814200740948018804701047514019806a005400c8043004e008a021c04101061a5c4788301002614c40218be5136e3322021c0431c2e3422021ce17182a03946be4019806a029c00a8d010086005c00c81e9012e14dc061808a8087004c29880a30082020c34b88f11cea14bc760803f83ce308a01ac0a71aa6028401a8099170500e60758b82806b00bc180837c805f30040448d268017193405381232092020c34b877b00160d847f4846301a634da005c68f0d361a5c3bd88f1069a34dc0058f4309923c8420480ba801305740538301173600245ce4027802a14dc1808c0f2072002417e40078082020c34b88f10c9a001c0ab8c2e800f010404186930d4a1a3c6f3869b0d2e39d44788071136200bc35c81ed0e3e3c847058d0915322a7404d9007034606940038057059e043412380270d0608847b280cc805f01041f08aa11b86342c5528e4d097a12fc08c8123194e05e401380c90e9a108a011c3010082020c0118d630d721c6a011ca2d14522f9466480ef1995007605380a1003a2e1400e8c03004600740a64023803a300c00e8013005e052469a401d803a2eb4011801d0069008e0118041005e0c0400e80131ebe30444db8d6a806b05d46d84023803a0e5c017401d805e008c09d8023005e00d400980150e0214dc1008bb716e200745da4035804600bc00a80350402150c0878bb316962ed425d82db03da042c5d7836101e23fa480484631b3900d6011802f021e00a67af8700804700fc01a8033007e00540118537002600bc0148047083e00e40218389013d010e4ea8915179100e61a68fd9188e0b246384035802a00fc0118537002600bc180802905b601c401a81530072305c1a583028073004c180834d00723f6420f804680733c1c62d4035802a00fc0118537002600bc18080290086032c0234023807e00bc02082db004600e47af8c2f1862020c1a586970d1e253447880348073008c04a802e804700fc011804d023a00e2013cc6d143a286c0138c6e807300bc047812c804f03bc0414023805e0d3401f8485002a00a4011802700c63d7c2a1803900923f643cf8dfd0712106421886930d4a1ebc1cc807706c2284c0e38fe907560ebc250847508de181433786350c7a15c4130822b0b3901de6dc8db7151e03ba024cf5f188e31b435c8c6e807301047b7868f0d261a6c3528039071201241b080b700ea338403b8d0880930e247b786930d4a1a3c34d80411362106468280491ba201dc6734039816e31b2013c34d0602032c7b786970d1e1a544788e750ef6384c01385310172031401c80d5022e04fa06ac3c11d8e04bc7838d7a818b0e241808f6f0d261a94347869b0082012466480771af500e601c8d0881730c046228c5b0d723162013c0271afa1104666403f805e00fc009839b010b0c347838dbe807f00bc1cd803f005d01de110814080970c3466f4029824200a2021cc19182e03545f2403f80820c344db8dbc805300fc5d6803f185200bc180803f010a004c0258043005204746ad4029802600a2021ccdb00ee36c201fc085002600bc00a80e3007e14dc1008113021e04340d184a31fd20d8406287311cea02e201fc015010a038c29b8013009600bc01f804318622fa406a8c32807f0c04009811d007e3592021c34d002a010429b8043008d038e0178701005e0214009804b073600a6032802903463f9a05cc207041602e45a182d516ad02e60f680b8818b1e0c7eb8bbe81732da45de838b178900fe20f804113620c0401f8c16810b012c0178015060202e40428d5b1ebe047408681e3094612b46d78fe912c20d141b080c500823dbc4a6869705c6038c0e040c5818a2d32071c44105c628cc0778bea810b02e4025802f002a02147af810d09463fa41b080f316fa038c5d940f3808205bc0b840e38bee01241548bae810b00bc1808cfb025a043c024c5f7010a012418440b9805e0e5c01780e302061c0474183190171038e1868d06817317dc05c83ed0e8a1a64042870081731c04024c2e5204d00be05380a101722e0c60080e3017230045c18d23005e34a42f780488173028405c40bd8c5a02f205ccb9f017203cc0178111002607f47b78e1b01f1044600981e903ce309207cc20905aa34040eb8121073227fc49140f38172004c7b786970cfe03cc07c80b8821b012c84640f980263c1c6c440f397ce401461240b9802a00bc32680f30a863d7c05c8d87005e01042f780fc81e7151c0098544805f00bc69040ef8d2e05ac34740e3802604e2044c739196900be00a802f0112038c0f54089973e00540178089012e038e29b8d8a812f3dbc347869b0d2e1dec73a80e31b0d02262988d8a805f02845cf802f1b123c1c60d402f8026361c01789ff2082) (ReplayFast.packedGroup 6 0xc4dd407586760dca035c25900d501961c6801280a313b40284063815a001a02ec06b04c10086010805d0156005a02ecbad0043049c010800f169601747a5835b00b702b402d405d8042003c056805b06b61d545608bb3176e015425d81ed031618ac3169003175d016e5608b85060a2e42005c00b13fd0166005842080af002c68040538016325a026c00b14f1012e0058a768093002c21240478016361a021c00b1b1d00fe0058d948073002c6c1403580163482019c00b18bd00c60058d88805f002c6c5402d80163612015c00b1a9900a60058cce804f002c58e40238016306a010c021015600845d880ad170a0c4456040218042003a00dcf171d41005e0058d80801f2e7c005c00b06de001a005c00f00162c0200ac1e701d237ea005c1b7002a049c0078d2f002e0d3402a809d001e002c0b4906d003637ba00bc09d001e300a00ac00f0062003c5c2800b001e005c00a401980e6081a00bc019001e3f8c69b400b8602005c0058b0e802f002c1b78fa48017002c0078b008017009c0078017004634d403c800f06de004c1a0811f03b204944f28127022a00a47ea802b0016302c6298c890d4e3512005c00b0e5a1a6c730826e8057301469d8cf3020e3212005cfd7180e34140058c868053003c1b7801313ca07f41b082a7052200b40148cf700563222014c00f005100b66798c85005709fc4904029980633c40058c82804f0274011c36f015e003c69a836f0026003c69b8019801e0d2c54a8b8508c600dc2d04017801e34d4007836f002634dc8398cb6801f003c0938019002e008a007c30f16560c34007802300320d341b790331372147402987091bde3f7400dc3e30561005e09582f2801f0c3c5998017024e009c007830f0a0e006a013c017024e009c08a8016804f008c0f6801909760c3c1a582db06de40cc5958ae306c20f0479c8fdf0d3a118c2878fa08047003c1b781648033003c7d94017861e2b04783800f06de058a007c00f061e005a007c00f0046049c00c812500450066011809d061e0dbc0098e2716562be456681ed023e0e6456b838900322cd429b80da8047008c007c30f001d008e179830f00463c1c5664023869601044bb8a94803b2d6c1c48bac80370b6c1b78fb7206a03040848b2a8033086c52d8a04802f0c04587400f86de004c599400b87820d2c262802b0d3a1acc390800f105d00162988004801303bc6fe40078142002400380a7002e002c1808033006a2e0200bc0170012029c5c240178016007400480170252279408c808717ea2f447c88e38802f002c00480131a6a0056601834d02cd002e05380091706300409c8009180200740948009002634d4053807b1705002600480070016005401980a71cd900560058009014e1c02005c3510013028402082db000e01340a980710012002c00a8017023a0c0460b834b005a0b7c2d084c5010607a436d872f0eee144c34b868f040e401c7e586590cfe1bd44ec80b11ec1005e00a839b001100560048007009a005408e848502a6079c180804100e2020c34b868f1cea1a6c1038209200e3e3c7d082b900b2015c0d986cb14ce298c377401580160214004400b80120c04009800b07363d7c0478c1480170024009804100163d7c4db812c80170104009830d0a0e002c1b189b700e9002e0a490108013010400e8009001630940f4811917aa041401f400b8012001c026801d0016047400a8541022200fc08c80411e0e041464f400b8012029c78380168013004c0048f5f0016308c61086b51e1d002e00e8013025234046c380f51edd002660d8a091a99001e0538009000e002c5b580a1014e279c4f58b8305d22d141a681e700322e2c7af8b8d098a4014313805d039e038441b86d31c32118c0c782c500ae068c0d486c50db23fa437786f3021a08241b0870b0ec62d645c487ed017e057c7a94019968a079c0a381ad03321b3c69a80131719002e05080070012006400d800b17c63b34605400b800e0054004801d0032006c4f2800b004614dc0008cbf1a96030c0948cf68047000465f8e871a8d002e00a8009000e007400c801b1a6a002c2a1401b80263d7c69a84c1029230247198be28033001c0048cb5005e3d7c7668d2a800f002400e80a70142001c5b88015014e028400c8029003608040118b55098a07a464c90050c4e2d4c36884630a6e1ddc7f48b5702aa0d845a74023802a028405380190052006c10082db03ce008c29b8027200a189c02e8fa7027a073c70c84631f960ffc36c8fe904120d8432c8bbe804f029c5da4023814e11cc5d9401b8232080400d830d16a1006e16d830d178227ec4fb8b6502b204a45bf401996de2d240a38473174e004c5d483591caa189c36984630d8a38045d285371fd20d8400c40078036010400a80710046009c24280070e9e14dc01c80830d2e1a443bd872f00862fc45f9834b005a163c17840438082020c347869b0d2e39d41a681e71e0e3fe47ee8209200e28e4676805900ae0b44770403980463d1434b867f200a30c47a286970cfe401400a8027000e14dc011801d014e04a406b8046800f008c00d80410012007400a854301061a5c478867f0252001c01c827517e22f847a1802d05323d8201cc0411e0e26dc67540278046006c025804101061a5c33f900500c9008e00d80091ebe012c7af80130046))) (q (ReplayFast.packedGroup 6 0x40178025166600740018c6f0012048c6d84009805200ac0048dc3125600c2004c0250012000c6378113194e00dc04086951c261a5c47883c1154a2a841fc802d0242342a016c5f70ada0fb41c182e5070e136c74e84bf097a1c9c024402b860a358a012c001015a00a200ec02f1a6d0026000800880330d642628024801300740178db906ae079c05a4005807a3b52001c003000a015401e8916800700a40028055007a00b40178003122e36c2001c033000600cc01784d300562a8455280390012006408b8d0a8073134c06f8389001100ce0028dfd0d1e1a6c01c803b00560f641ae8415000a37f4347869b00fa1c640ff8fbf00fa0f641ae841503fe00ca01dc0051bfa1a3c34d803b005e3ae201dc0051bfa1a3c34d8a0080730cf40178fbe805700e4016800500aa00f4017800905b63dbc10986970d1e1a4c34a8e750d36379c3528e131cc2370c0158aa51b62329c1fc83890166398c1f480df019e19dc09a8133009203b40c6876a801300bc69a80091a6d00e600280551bfa1a3c34d8039005e382c01540399bfa1a3c34d800506ba0194019cf4b1cc234dc018c3111b7d00b6016800500aa00f408c802f122e329a016c03d01020014347869b00623f140164031800a1a6c07d8e6106761abc00280ff00560d741e687551e9607bc6e38dc3097209ac0948d0a805b39840178dbe805736e46ba8ca6800b023c0568005160100a601780308013293c5258008803b00bc59940199bfa1a5470983890bfe1e7c2fb801c800b3c1c0028031015a2cca00bc0230017002c04e800e8017002c269801183d600d2006c03706aa0eec7718083002219e2005c047006a0104018800b0252015c0f481050071002e0188007004e002c016830b1cee00aa005c0351d9a00a402082df03d2020c36d86970d2619fc3528f611c0a003400b80530226045c005803300ae033c06880730409005e01a804101061a5c33f8e05028a003434986a505be1b6c0f48451002e074c02b81d70462002c0198019019d00e608c8052805f001401a80ab170a023401780851a6602b47e28b00800b01940178005007202b40468b31010a00ea01cc013008d00160178043000a02b4046803f010a012c02080830d2e23c42608123007239cc03b804480970234017803f0086021404a403980722caa022cdc106222cd2021c03f000e134c03f9092807f00bc046803f015602b45608311010a2ec201fc005023e003a017c03f005e010c68980ad06d62c02021c03f0082010c0028045191a079c082812119f50116504803f807e00ba021c113000900fe055805a805f00d40039032804b0b6c712400580ca001200ac0ad158100160028d35000a024400a8e950d2e39d40128d3303623fe2012c035011a29040428d12802b00140128034800b00fc0028c6d002a00bc002809100e202ac5d98a9b0a6609cc1af8fa300ea1c6418d84711d0236bc191807b1f0a148c1d5879f0c7e10c40458088805f00bc01fc005012200ee1888dbc805f001463680150a660d7c00282db012201c4055802f153636dc54f809f1b5e37f43cf83bb0d1e10c47d1902508e2147459184b91e0100be0028bb2802b011c002c091000a0054017808d060a021462b402f862231aa00ac033000b00140488015007e00bc188803b00aa020c34b86930d8e1a3404d8153008636b41c480df00ee3702021c0830d1e1a6c34b867f15262a5c0f38f1d012604640228ca2807f0054048802f062202ac5d8402f802a0244188802c802b00141b38015005e14cc520803f0f3e10c403b804308e224bc591831b095e09ec2e2855f00ba01ec38c40438712037c6b2403f805e14cc00a8005011a0214520804f1ab500be048801500fe01c4849401d887e10cc0254015800a0d9c0488071002a14cc055827313e600bc1cc8bad003a0c145c884710a3a01ac357808705ee01b4191807b176e0eac29185ef0c7e2694045861f0b220222017c533009d00560028091001e0c140158127002e002c2388833005e17bc08a8053078203dc1f64005800a00546344005812e024400a803f000a010c3cf84391b69012e1f783ed00920efc1de872680870c446e44005812200fc00a800506be01c402183890f3e04042188a8d15222cb466e80df08e22c8c6dd8f851efe060c31d8e848087005404b8daa807f005400280ab175d005606c801480730c446d640158122025c00280e700dd001601c809701220154188804300aa00144ee8055009a012c01f835705b601e43ce8def055e00541e283c305aa0b4421f84330aa9025e04c8091012e0c4406c809f1b69011604186971cea0634099813501661a4c352868f1bce19fc0f38707034e03f40a5900704120a0c02280c70d01027e19d86ae813700ec80d905f19be05841734099812e036401c40978122025c055831100e22ec41af808d0a6625ca04bc127001d02460318b0100c6025c0488a09161d025e048808f012e2c045988f6f0d2e23c40468f0f010a2cba04bc0ad011d02567b7869711e21c1c78783571b69024604780ad01562b02047c007004d010e4ee804280f313040f380788117112c80540678f6e019a044c31b08e214cc5918dff095d021629986af06460212043cea50d5d02161af8471065e147203dc641215101e61ab83c7215e211a03bc5350c721ea2001c35903e6) (q (ReplayFast.packedGroup 5 0xc44013800900930c1401d4009801600440558039000602140178fd3024200b2002c00b002a000c1e0800b07f2014c02a80b3003600e474a86b70f0a1a4c15f86a500560e2482d800501be0024360804880ab002c019405380220146056804e800700440568003009f002c01140038006012e005802a800700441ae804b0006002c3aa806a8097002c00340038016001c0058003008b00e400dc0ab0021000e00d807f000604a40f040038022000c40c835d06760dcc1fc87b300b21d2c35d90030dda39244068805057a1f34004c0dd00a9000e008833b06ba0f340f7800306e6145c801400380220cec00d835d079a000c0f784b9015a012c022800909a1011602280110ab6414c31781230c51012e02080371601002619d835d0012400a022c00b00360052018c00b0029006e0088129009e0464005801b00a20894018804b00e20112028c129001600b4008800b009e046400d80650062011416a827f10d1013e0309002803700441ae800b0a0e07f4027801b00a5013e1ae833b079a01a40f781291d1a34340f4804f125224940288539125a016c32d865f12d9013e270804e80a70464005806f00a6015a037c1190016141c0fe806900de01c613f83cd00220d747468071128224fc32f894300a22512038c01106760d741e681ef09c21c62037c00b000101a6094800b00d200b40f482d5107101a603e80571a1a014e034812300a5002e052800a80d300f4034406d815a008a035c311004d019e055801c80bf14cc1af86af08e20c6c7c2832300cd01761af897280b71a2c151862e8027001c01c802b0f3e00ca008c01d0017002c0098010800300045eb405780022f7a02ac0010285014e0008bcc809b00045e3404b80022ff2023c001179d01160008bdc808700045e9403f80022f6201dc001181d00e60008b4a806700045e54031800230fa017c001186100b60008bf8805700046014029800230e2013c001185900960008ace8047000456640218002283a005c00b003b000401140178002004c00b4019800230aa00ac001185d003e0008c32800f0004614400391d207ba000c0070156000c000808d004200bc5da400987ae17840f74003800602ac0034003800e00541ae8001170a00240178bb5176612ec0078ac100be000c1dc8e5c802b00045d78009005e2ed45d98b850776003c02f8ac0801f02b40034009805e00040048baf001e2ec40038539067a1c62007c001170a00040038311002900260038001015a2b045c280091cc21a8c00c400980022ed2003c0070002003a003c0070012015401340098052049402b8e0b0d3a1b447f7811500a5000e02a90968003) (ReplayFast.packedGroup 4 0x400180168003000c01a81eb0001000e0528001803a02b4027802b060a000c01d8001003a24ac0134003800a00aa000c063009e002400a802b00ce00e416d8007001a3a54347800b005e000c25d8019147e046c000400b8056013c00480670622009c00e80070a660172004c00b0056007402780090622009c0428048801b000c006802b00760074182806c801b004400c801b004200340328014801b00cc006802b003a003c0278f5f0152009c21c8012801f0eec1c4801d00ce00e406f8733001e01ac2f5805e8037003400380190066019c01c803d0056007c0174011800e0036015800d008a0054008800b0036000c027802f0032007425d81191d2a1a3c16d8a3f009a0c140948043008e0d6c1cf875500ad006e16d800300363a54017868f09760c440148a3f023200fa00dc05100390046008809f00390046005806b009d0036005804f060a002c027801d007624ac035400b815a0072004c04f00ce00e4017800d0032000e02580090016000c008835d015a3d2c03580248013002c002c011015a0c4401140038016006c01c8015000a002c01581130016002401680330006002c1c480df001d00b60058df1005d0026020800300163f4c08b802c800b002c0008053001600ac0058011000a02ac01c8031006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24080 : (runProg 6 (evenMask 217) (s24080,get4 s24080 0) p24080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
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
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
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
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h36 h38 h44 h56 h72 h78 h80 h85 h98 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4308,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1199 u88 88),Z6098,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2388,(R Z7129 u98 98),Z2388,Z2388⟩,Z3186⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R Z4520 u96 96),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u21 Z1461 21),Z6617,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2645,(R Z7354 u98 98),Z2645,Z2645⟩,Z3327⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R (R (R Z5215 u22 22) u79 79) u112 112),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u36 Z1819 36),(R (R (R Z6841 u44 44) u98 98) u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2803,(R (R Z7705 u44 44) u108 108),Z2803,Z2803⟩,Z3596⟩,⟨⟨Z930,(R Z5602 u96 96),Z930,Z930⟩,⟨Z2117,(R Z6992 u98 98),Z2117,Z2117⟩,⟨(R u57 Z2953 57),(R (R Z7797 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4354 u22 22) u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1324,Z6262,Z1324,Z1324⟩,⟨(R (R Z2457 u16 16) u44 44),Z7148,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3206⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4600,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R Z1524 u14 14) u22 22),(R (R Z6645 u44 44) u108 108),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨Z2678,Z7376,Z2678,Z2678⟩,Z3388⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5419 u22 22),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u101 Z1891 101),Z6858,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2850,(R (R (R Z7741 u44 44) u98 98) u108 108),Z2850,Z2850⟩,Z3661⟩,⟨⟨Z985,(R Z5750 u96 96),Z985,Z985⟩,⟨(R (R Z2169 u98 98) u108 108),Z7010,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7813,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4406 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z1365 27),Z6518,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2560,(R (R Z7181 u44 44) u108 108),Z2560,Z2560⟩,Z3257⟩,⟨⟨(R u65 Z450 65),(R Z4662 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1566 27),(R (R Z6724 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7530 u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3467⟩,⟨⟨(R Z748 u16 16),(R (R Z5447 u22 22) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u101 Z1941 101),Z6880,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2908 u88 88),(R Z7757 u98 98),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3746⟩,⟨⟨Z1035,(R Z5871 u56 56),Z1035,Z1035⟩,⟨(R u37 Z2285 37),Z7032,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3099 u108 108),(R (R Z7829 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩,(R (R Z4094 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4456 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1393 91),Z6572,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2593 u98 98),Z7267,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3283⟩,⟨⟨(R u27 Z524 27),(R Z4712 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6771,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2783,(R (R Z7549 u44 44) u108 108),Z2783,Z2783⟩,Z3551⟩,⟨⟨(R Z909 u22 22),(R Z5500 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1995 101),(R (R Z6925 u44 44) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2935 121),(R (R Z7779 u44 44) u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3786⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z6026,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2329,Z7084,Z2329,Z2329⟩,(R u121 Z3142 121),(R Z4244 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4318 u22 22),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z6134,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨Z2398,(R Z7133 u98 98),Z2398,Z2398⟩,Z3193⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4532 u96 96),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1489,(R (R Z6629 u44 44) u108 108),Z1489,Z1489⟩,⟨(R u36 Z2650 36),(R Z7360 u98 98),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3351⟩,⟨⟨(R u78 Z650 78),(R (R (R Z5294 u56 56) u79 79) u112 112),(R u78 Z650 78),(R u78 Z650 78)⟩,⟨(R u36 Z1825 36),(R Z6846 u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2824,(R (R Z7715 u44 44) u108 108),Z2824,Z2824⟩,Z3613⟩,⟨⟨Z934,(R (R Z5656 u96 96) u112 112),Z934,Z934⟩,⟨Z2135,(R Z6996 u98 98),Z2135,Z2135⟩,⟨(R u121 Z2973 121),(R (R Z7801 u44 44) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4360 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1344,Z6365,Z1344,Z1344⟩,⟨(R u57 Z2499 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3210⟩,⟨⟨(R u72 Z392 72),Z4616,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1533,Z6658,Z1533,Z1533⟩,⟨Z2686,(R (R Z7382 u44 44) u108 108),Z2686,Z2686⟩,Z3433⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z5427 u22 22) u56 56),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u101 Z1895 101),Z6862,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2858,(R Z7745 u98 98),Z2858,Z2858⟩,Z3668⟩,⟨⟨(R u24 Z1000 24),(R (R Z5847 u56 56) u112 112),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z2194 u44 44),Z7014,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7817,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4416,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1378 91),(R Z6538 u98 98),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2568,(R Z7238 u98 98),Z2568,Z2568⟩,Z3262⟩,⟨⟨Z469,(R Z4670 u112 112),Z469,Z469⟩,⟨(R u91 Z1592 91),(R Z6738 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),Z7536,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3496⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z5457 u22 22) u96 96) u112 112),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 Z1960 37),Z6893,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2915 57),(R Z7765 u98 98),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3756⟩,⟨⟨(R Z1041 u88 88),Z5974,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z2294 37),Z7039,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3103 u108 108),Z7833,(R Z3103 u108 108),(R Z3103 u108 108)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4470 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1398 27),Z6586,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2616,(R (R Z7273 u44 44) u108 108),Z2616,Z2616⟩,Z3301⟩,⟨⟨(R u91 Z558 91),Z4722,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1765,(R Z6796 u98 98),Z1765,Z1765⟩,⟨Z2791,Z7559,Z2791,Z2791⟩,Z3568⟩,⟨⟨Z914,(R Z5528 u56 56),Z914,Z914⟩,⟨(R u101 Z1999 101),Z6930,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2940 121),Z7783,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3810⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),(R Z6062 u98 98),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z7088 u44 44) u108 108),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,Z3155,(R Z4254 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4326 u22 22) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6143 u44 44) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2429 u112 112),Z7139,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3197⟩,⟨⟨Z320,(R Z4542 u96 96),Z320,Z320⟩,⟨(R Z1498 u85 85),(R (R Z6636 u44 44) u108 108),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u36 Z2657 36),Z7367,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3373⟩,⟨⟨(R Z670 u79 79),Z5334,(R Z670 u79 79),(R Z670 u79 79)⟩,⟨(R u36 Z1834 36),Z6850,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2829 u56 56),(R Z7733 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3618⟩,⟨⟨(R u27 Z947 27),(R (R Z5721 u56 56) u96 96),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z2140 u44 44),(R (R Z7002 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2977 121),Z7805,(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4368 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1350,(R (R Z6375 u44 44) u108 108),Z1350,Z1350⟩,⟨Z2541,(R (R Z7156 u44 44) u108 108),Z2541,Z2541⟩,Z3234⟩,⟨⟨(R u1 Z408 1),(R Z4636 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u78 Z1546 78),Z6694,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2695,Z7513,Z2695,Z2695⟩,Z3441⟩,⟨⟨(R u78 Z722 78),(R Z5431 u22 22),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u101 Z1899 101),(R (R Z6866 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2890,(R (R (R Z7749 u44 44) u98 98) u108 108),Z2890,Z2890⟩,Z3694⟩,⟨⟨(R u24 Z1008 24),(R Z5851 u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2217 u108 108),(R (R Z7018 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3073 u44 44),(R (R Z7821 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4424,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1383 91),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2580,(R Z7253 u98 98),Z2580,Z2580⟩,Z3267⟩,⟨⟨(R Z484 u14 14),Z4684,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u24 Z1615 24),Z6746,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R Z2748 u85 85),Z7540,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3519⟩,⟨⟨(R u65 Z872 65),(R (R Z5474 u22 22) u112 112),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1970 37),Z6897,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2926 57),Z7771,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3762⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5995,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z2310 101),(R Z7058 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3111 57),Z7846,(R u57 Z3111 57),(R u57 Z3111 57)⟩,(R Z4204 u79 79)⟩⟩,⟨⟨⟨Z141,(R Z4486 u112 112),Z141,Z141⟩,⟨(R u27 Z1402 27),(R (R Z6601 u44 44) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2626,(R (R Z7277 u44 44) u108 108),Z2626,Z2626⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4730,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u36 Z1775 36),Z6801,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2795,(R (R (R Z7690 u44 44) u98 98) u108 108),Z2795,Z2795⟩,Z3574⟩,⟨⟨Z921,(R (R Z5568 u56 56) u112 112),Z921,Z921⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6952 u44 44) u108 108),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2945 121),Z7787,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3816⟩,⟨⟨(R u21 Z1162 21),(R (R Z6073 u44 44) u108 108),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u78 Z2362 78),Z7093,(R u78 Z2362 78),(R u78 Z2362 78)⟩,Z3173,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4342 u22 22) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6166,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2437,Z7144,Z2437,Z2437⟩,Z3202⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4550 u96 96),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1504,(R (R Z6641 u44 44) u108 108),Z1504,Z1504⟩,⟨(R u36 Z2667 36),Z7371,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3380⟩,⟨⟨(R u80 (R u78 Z701 78) 80),(R Z5404 u56 56),(R u80 (R u78 Z701 78) 80),(R u80 (R u78 Z701 78) 80)⟩,⟨(R u37 Z1885 37),Z6854,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2837,(R Z7737 u98 98),Z2837,Z2837⟩,Z3635⟩,⟨⟨(R u91 Z967 91),(R (R Z5737 u96 96) u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z2165 u98 98) u108 108),Z7006,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),Z7809,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4378 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,Z6395,Z1355,Z1355⟩,⟨Z2553,Z7163,Z2553,Z2553⟩,Z3245⟩,⟨⟨(R u65 Z434 65),(R Z4656 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1559 27),Z6706,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2700,(R Z7525 u98 98),Z2700,Z2700⟩,Z3447⟩,⟨⟨Z742,(R (R Z5439 u22 22) u56 56),Z742,Z742⟩,⟨(R u101 Z1904 101),Z6870,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2897,(R (R (R Z7753 u44 44) u98 98) u108 108),Z2897,Z2897⟩,Z3713⟩,⟨⟨Z1025,(R Z5857 u56 56),Z1025,Z1025⟩,⟨Z2276,Z7022,Z2276,Z2276⟩,⟨(R Z3077 u44 44),(R (R Z7825 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4444 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z1388 91),(R Z6564 u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2589,Z7262,Z2589,Z2589⟩,Z3274⟩,⟨⟨(R Z509 u76 76),Z4700,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1659,Z6760,Z1659,Z1659⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7544,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3545⟩,⟨⟨Z898,(R (R (R Z5490 u22 22) u56 56) u112 112),Z898,Z898⟩,⟨(R u37 Z1974 37),(R Z6907 u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2931 121),Z7775,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3776⟩,⟨⟨Z1140,Z6014,Z1140,Z1140⟩,⟨(R u101 Z2317 101),Z7064,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3132 121),(R (R Z4226 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4504,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1424 91),Z6607,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2639,(R (R Z7313 u44 44) u108 108),Z2639,Z2639⟩,Z3318⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4964 u22 22) u76 76),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1813 u100 100),(R (R Z6832 u44 44) u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2799,(R Z7696 u98 98),Z2799,Z2799⟩,Z3579⟩,⟨⟨Z926,Z5578,Z926,Z926⟩,⟨(R u121 Z2102 121),(R Z6982 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2949 57),Z7793,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3823⟩,⟨⟨(R (R Z1195 u85 85) u88 88),Z6086,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2382,(R (R Z7121 u44 44) u108 108),Z2382,Z2382⟩,Z3180,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4312,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1206 24),Z6114,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2389,(R (R (R Z7130 u44 44) u98 98) u108 108),Z2389,Z2389⟩,Z3187⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4524 u96 96),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1467 21),Z6618,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2646,(R (R (R Z7355 u44 44) u98 98) u108 108),Z2646,Z2646⟩,Z3337⟩,⟨⟨(R (R Z642 u5 5) u14 14),(R (R (R Z5218 u22 22) u56 56) u79 79),(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u36 Z1821 36),(R Z6842 u98 98),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2804,(R (R Z7712 u44 44) u108 108),Z2804,Z2804⟩,Z3598⟩,⟨⟨Z931,(R (R Z5604 u56 56) u96 96),Z931,Z931⟩,⟨Z2122,(R Z6993 u98 98),Z2122,Z2122⟩,⟨(R u57 Z2954 57),(R (R Z7798 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4355 u22 22) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1329,(R (R Z6265 u44 44) u108 108),Z1329,Z1329⟩,⟨(R (R Z2458 u16 16) u44 44),Z7149,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3207⟩,⟨⟨(R u72 Z386 72),Z4604,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R (R Z1525 u14 14) u22 22),(R (R Z6646 u44 44) u108 108),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2680,(R (R Z7379 u44 44) u108 108),Z2680,Z2680⟩,Z3390⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5422 u22 22),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u101 Z1892 101),Z6859,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2853,(R Z7742 u98 98),Z2853,Z2853⟩,Z3663⟩,⟨⟨Z989,(R Z5752 u96 96),Z989,Z989⟩,⟨Z2181,Z7011,Z2181,Z2181⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7814,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4408 u56 56),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z1371 27),Z6526,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2562,(R Z7205 u98 98),Z2562,Z2562⟩,Z3258⟩,⟨⟨Z455,(R Z4664 u112 112),Z455,Z455⟩,⟨(R u27 Z1570 27),Z6726,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2712 37),Z7531,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3489⟩,⟨⟨(R Z749 u16 16),(R (R Z5450 u22 22) u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1957 u98 98),Z6890,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R Z2909 u88 88),(R Z7759 u98 98),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3747⟩,⟨⟨(R Z1036 u88 88),(R (R Z5927 u44 44) u108 108),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z2287 37),Z7033,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3100,(R (R Z7830 u44 44) u108 108),Z3100,Z3100⟩,(R (R Z4096 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4460,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1395 27),(R (R Z6573 u44 44) u108 108),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2594,Z7270,Z2594,Z2594⟩,Z3291⟩,⟨⟨(R u27 Z529 27),(R Z4714 u56 56),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6772 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2784,(R (R Z7550 u44 44) u108 108),Z2784,Z2784⟩,Z3563⟩,⟨⟨Z910,(R (R Z5503 u22 22) u56 56),Z910,Z910⟩,⟨(R u101 Z1996 101),Z6926,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2937 121),(R (R Z7780 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3789⟩,⟨⟨(R Z1147 u88 88),Z6030,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2332,(R Z7085 u98 98),Z2332,Z2332⟩,(R u121 Z3143 121),(R Z4248 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4320 u22 22),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z6138,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2401,(R Z7135 u98 98),Z2401,Z2401⟩,Z3194⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4536 u96 96),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R Z1494 u85 85),(R (R Z6631 u44 44) u108 108),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2651,Z7362,Z2651,Z2651⟩,Z3352⟩,⟨⟨(R u78 Z651 78),(R (R Z5320 u22 22) u112 112),(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u36 Z1828 36),(R Z6847 u98 98),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2825,(R (R Z7716 u44 44) u108 108),Z2825,Z2825⟩,Z3614⟩,⟨⟨Z935,(R (R Z5659 u56 56) u96 96),Z935,Z935⟩,⟨Z2137,(R Z6997 u98 98),Z2137,Z2137⟩,⟨(R u121 Z2974 121),(R (R Z7802 u44 44) u108 108),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4362 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1346,Z6366,Z1346,Z1346⟩,⟨(R u121 Z2516 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3211⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4620,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u78 Z1534 78),Z6666,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2688,Z7394,Z2688,Z2688⟩,Z3434⟩,⟨⟨(R u78 Z714 78),(R Z5428 u22 22),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u101 Z1896 101),(R (R Z6863 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2886,(R Z7746 u98 98),Z2886,Z2886⟩,Z3670⟩,⟨⟨(R u24 Z1001 24),(R (R Z5848 u56 56) u112 112),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2207,Z7015,Z2207,Z2207⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7818 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4418,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1379 91),(R (R (R Z6541 u44 44) u98 98) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2571,(R Z7249 u98 98),Z2571,Z2571⟩,Z3263⟩,⟨⟨Z475,(R Z4672 u112 112),Z475,Z475⟩,⟨(R u91 Z1597 91),Z6739,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2734 101),Z7537,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3508⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z5460 u22 22) u56 56) u96 96),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1961 37),(R (R Z6894 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2917 57),(R Z7768 u98 98),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3758⟩,⟨⟨(R u21 Z1053 21),(R Z5990 u98 98),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z2296 37),(R (R Z7046 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3105,Z7835,Z3105,Z3105⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4472 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1399 27),Z6590,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2618,(R (R Z7274 u44 44) u108 108),Z2618,Z2618⟩,(R Z3311 u112 112)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4724,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u36 Z1771 36),Z6797,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2792,Z7564,Z2792,Z2792⟩,Z3569⟩,⟨⟨Z916,(R (R Z5538 u56 56) u96 96),Z916,Z916⟩,⟨(R u101 Z2000 101),(R Z6949 u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2941 121),Z7784,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3811⟩,⟨⟨(R u24 Z1155 24),(R Z6063 u98 98),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2353 u14 14) u38 38),Z7089,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3158,(R Z4256 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4328 u22 22) u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6154,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2430 u79 79) u112 112),Z7140,(R (R Z2430 u79 79) u112 112),(R (R Z2430 u79 79) u112 112)⟩,Z3198⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z4544 u96 96),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1499 u85 85),(R (R Z6637 u44 44) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u36 Z2661 36),Z7368,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3375⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z5335,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u36 Z1837 36),Z6851,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2830 u56 56),(R (R (R Z7734 u44 44) u98 98) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3619⟩,⟨⟨(R u27 Z954 27),(R (R (R Z5734 u56 56) u96 96) u112 112),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z2143 u44 44),Z7003,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2978 121),Z7806,(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4370,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1351,Z6377,Z1351,Z1351⟩,⟨Z2547,(R (R Z7157 u44 44) u108 108),Z2547,Z2547⟩,Z3239⟩,⟨⟨(R u1 Z411 1),Z4644,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1548 u96 96),Z6698,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2696 u100 100),(R Z7522 u98 98),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3443⟩,⟨⟨Z735,(R (R Z5432 u22 22) u96 96),Z735,Z735⟩,⟨(R u101 Z1901 101),(R (R Z6867 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2891,(R (R (R Z7750 u44 44) u98 98) u108 108),Z2891,Z2891⟩,Z3696⟩,⟨⟨Z1013,(R Z5852 u112 112),Z1013,Z1013⟩,⟨(R Z2219 u108 108),(R (R Z7019 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3074,(R (R Z7822 u44 44) u108 108),Z3074,Z3074⟩,(R (R Z4062 u22 22) u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4428 u96 96),Z88,Z88⟩,⟨(R u91 Z1384 91),(R Z6549 u98 98),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2582,(R Z7255 u98 98),Z2582,Z2582⟩,Z3268⟩,⟨⟨(R u78 Z491 78),Z4688,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u24 Z1617 24),Z6755,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2753,Z7541,Z2753,Z2753⟩,Z3521⟩,⟨⟨Z883,(R Z5479 u22 22),Z883,Z883⟩,⟨(R u37 Z1971 37),Z6898,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2928 57),Z7772,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3763⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5998,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z2311 101),Z7059,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3112 57),(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4488 u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u27 Z1403 27),(R (R Z6602 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2627,(R Z7310 u98 98),Z2627,Z2627⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4732,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1784,Z6804,Z1784,Z1784⟩,⟨Z2796,(R Z7691 u98 98),Z2796,Z2796⟩,Z3575⟩,⟨⟨Z922,(R Z5569 u112 112),Z922,Z922⟩,⟨(R (R Z2058 u100 100) u112 112),Z6953,(R (R Z2058 u100 100) u112 112),(R (R Z2058 u100 100) u112 112)⟩,⟨Z2946,Z7788,Z2946,Z2946⟩,Z3817⟩,⟨⟨(R u21 Z1164 21),(R (R Z6074 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u78 Z2365 78),Z7094,(R u78 Z2365 78),(R u78 Z2365 78)⟩,Z3174,(R Z4272 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4344 u22 22) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6205 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2438,(R (R Z7145 u44 44) u108 108),Z2438,Z2438⟩,Z3203⟩,⟨⟨(R Z352 u79 79),(R Z4552 u96 96),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1507,(R (R Z6642 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2674,Z7372,Z2674,Z2674⟩,Z3382⟩,⟨⟨(R u78 Z704 78),Z5405,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6855,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2839,(R Z7738 u98 98),Z2839,Z2839⟩,Z3637⟩,⟨⟨(R u91 Z971 91),(R (R Z5747 u56 56) u96 96),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2166 u108 108),Z7007,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2982 121),Z7810,(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4380 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1356,Z6497,Z1356,Z1356⟩,⟨Z2554,Z7165,Z2554,Z2554⟩,Z3246⟩,⟨⟨(R u65 Z437 65),(R (R Z4658 u56 56) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1560 27),Z6710,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2703 37),(R Z7526 u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3460⟩,⟨⟨Z744,(R Z5441 u22 22),Z744,Z744⟩,⟨(R u101 Z1933 101),Z6873,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2899,(R Z7754 u98 98),Z2899,Z2899⟩,Z3716⟩,⟨⟨Z1029,(R Z5863 u56 56),Z1029,Z1029⟩,⟨(R u37 Z2278 37),Z7025,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3089,(R (R Z7826 u44 44) u108 108),Z3089,Z3089⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4448,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1389 91),Z6569,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2590 u98 98),Z7263,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3276⟩,⟨⟨Z512,Z4704,Z512,Z512⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6765,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7546 u44 44) u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3546⟩,⟨⟨(R Z904 u22 22),(R (R Z5491 u22 22) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1985 101),(R (R Z6910 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2932 121),(R (R Z7776 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3780⟩,⟨⟨Z1141,Z6016,Z1141,Z1141⟩,⟨(R u101 Z2320 101),Z7065,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3136 121),(R (R Z4228 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4506,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1429 91),Z6610,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2641,Z7317,Z2641,Z2641⟩,Z3321⟩,⟨⟨Z618,(R (R (R Z5008 u56 56) u76 76) u96 96),Z618,Z618⟩,⟨(R Z1814 u100 100),Z6835,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2800,(R (R Z7698 u44 44) u108 108),Z2800,Z2800⟩,Z3589⟩,⟨⟨Z927,(R Z5582 u56 56),Z927,Z927⟩,⟨(R u121 Z2106 121),Z6983,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),Z7794,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3824⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z6087,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2383,Z7124,Z2383,Z2383⟩,Z3181,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4314 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z6126,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨Z2392,(R Z7131 u98 98),Z2392,Z2392⟩,Z3188⟩,⟨⟨(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38),(R (R Z4526 u96 96) u112 112),(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38),(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38)⟩,⟨Z1470,Z6619,Z1470,Z1470⟩,⟨Z2647,(R Z7356 u98 98),Z2647,Z2647⟩,Z3339⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R (R Z5220 u22 22) u79 79),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u36 Z1822 36),(R Z6843 u98 98),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2805,(R (R Z7713 u44 44) u108 108),Z2805,Z2805⟩,Z3602⟩,⟨⟨Z932,(R (R Z5634 u56 56) u112 112),Z932,Z932⟩,⟨Z2126,(R (R (R Z6994 u44 44) u98 98) u108 108),Z2126,Z2126⟩,⟨(R u57 Z2955 57),(R (R Z7799 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4356 u22 22) u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1330,(R (R Z6267 u44 44) u108 108),Z1330,Z1330⟩,⟨(R (R Z2460 u16 16) u44 44),Z7150,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3208⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4608 u56 56),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1526 u14 14) u22 22),(R (R Z6647 u44 44) u108 108),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2682,(R (R Z7380 u44 44) u108 108),Z2682,Z2682⟩,Z3415⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z5424 u22 22) u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u101 Z1893 101),Z6860,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2855,(R Z7743 u98 98),Z2855,Z2855⟩,Z3665⟩,⟨⟨(R u24 Z990 24),(R Z5812 u56 56),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2185,Z7012,Z2185,Z2185⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7815,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4412,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z1374 27),(R Z6533 u98 98),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2563,Z7206,Z2563,Z2563⟩,Z3259⟩,⟨⟨Z459,(R Z4666 u112 112),Z459,Z459⟩,⟨(R u27 Z1572 27),Z6734,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7532 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3491⟩,⟨⟨Z830,(R Z5452 u22 22),Z830,Z830⟩,⟨Z1958,(R Z6891 u98 98),Z1958,Z1958⟩,⟨(R Z2910 u88 88),(R Z7761 u98 98),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3749⟩,⟨⟨(R Z1038 u88 88),Z5954,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z2290 37),Z7036,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3101 u108 108),(R (R Z7831 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4464,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1396 27),(R (R Z6574 u44 44) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2600,Z7271,Z2600,Z2600⟩,Z3292⟩,⟨⟨(R u27 Z531 27),(R Z4716 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u36 Z1726 36),Z6775,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2788,(R (R Z7551 u44 44) u108 108),Z2788,Z2788⟩,Z3564⟩,⟨⟨Z911,(R (R Z5504 u22 22) u56 56),Z911,Z911⟩,⟨(R u101 Z1997 101),Z6928,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2938 121),(R (R Z7781 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3791⟩,⟨⟨Z1148,Z6046,Z1148,Z1148⟩,⟨Z2341,Z7086,Z2341,Z2341⟩,(R u121 Z3144 121),(R Z4250 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4322 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1254,(R (R Z6141 u44 44) u108 108),Z1254,Z1254⟩,⟨Z2403,Z7137,Z2403,Z2403⟩,Z3195⟩,⟨⟨Z300,(R (R Z4538 u56 56) u96 96),Z300,Z300⟩,⟨(R Z1495 u85 85),(R (R Z6634 u44 44) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u36 Z2655 36),(R (R Z7363 u44 44) u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3353⟩,⟨⟨(R u78 Z654 78),(R (R Z5323 u22 22) u56 56),(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u36 Z1830 36),Z6848,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2827 u56 56),(R (R Z7717 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3615⟩,⟨⟨(R u27 Z938 27),(R (R Z5689 u56 56) u112 112),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z2138 u44 44),(R Z6999 u98 98),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2975 121),Z7803,(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4364 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1347,Z6367,Z1347,Z1347⟩,⟨(R u121 Z2525 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3219⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4624 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u78 Z1543 78),Z6682,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2691,Z7395,Z2691,Z2691⟩,Z3437⟩,⟨⟨(R u78 Z716 78),(R Z5429 u22 22),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u101 Z1897 101),(R (R Z6864 u44 44) u108 108),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2887,(R Z7747 u98 98),Z2887,Z2887⟩,Z3689⟩,⟨⟨(R u24 Z1002 24),(R (R Z5849 u56 56) u112 112),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2211,(R (R Z7016 u44 44) u108 108),Z2211,Z2211⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7819 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4420,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1380 91),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2574,(R (R (R Z7250 u44 44) u98 98) u108 108),Z2574,Z2574⟩,Z3264⟩,⟨⟨(R Z480 u14 14),Z4676,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z6741 u44 44) u108 108),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u101 Z2738 101),Z7538,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3512⟩,⟨⟨(R u65 Z859 65),(R (R Z5462 u22 22) u96 96),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1962 37),Z6895,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2923 57),(R (R Z7769 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3759⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z5993,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z2304 101),Z7052,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3106 57),Z7839,(R u57 Z3106 57),(R u57 Z3106 57)⟩,(R (R Z4194 u22 22) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4480,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1400 27),Z6594,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2621,(R (R Z7275 u44 44) u108 108),Z2621,Z2621⟩,(R Z3312 u96 96)⟩,⟨⟨Z579,Z4726,Z579,Z579⟩,⟨(R u36 Z1773 36),(R (R Z6799 u44 44) u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2793,Z7566,Z2793,Z2793⟩,Z3570⟩,⟨⟨Z918,(R Z5539 u96 96),Z918,Z918⟩,⟨Z2009,Z6950,Z2009,Z2009⟩,⟨(R u121 Z2943 121),Z7785,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3813⟩,⟨⟨(R u24 Z1158 24),Z6066,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R Z2354 u14 14) u38 38),Z7090,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3167,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4334 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6158,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2432 u79 79) u112 112),Z7142,(R (R Z2432 u79 79) u112 112),(R (R Z2432 u79 79) u112 112)⟩,Z3199⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4546 u96 96),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1500,(R (R Z6638 u44 44) u108 108),Z1500,Z1500⟩,⟨Z2662,Z7369,Z2662,Z2662⟩,Z3376⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z5337,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u37 Z1879 37),Z6852,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2831 u56 56),(R Z7735 u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3620⟩,⟨⟨(R u27 Z956 27),(R (R Z5735 u96 96) u112 112),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z2162,Z7004,Z2162,Z2162⟩,⟨(R u121 Z2979 121),Z7807,(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3862⟩⟩,⟨⟨⟨Z35,Z4372,Z35,Z35⟩,⟨Z1353,Z6390,Z1353,Z1353⟩,⟨Z2548,Z7158,Z2548,Z2548⟩,Z3240⟩,⟨⟨(R u1 Z417 1),Z4648,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1554 27),Z6702,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2697 u100 100),(R Z7523 u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3445⟩,⟨⟨Z738,(R Z5434 u22 22),Z738,Z738⟩,⟨(R u101 Z1902 101),(R (R Z6868 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2893,(R (R (R Z7751 u44 44) u98 98) u108 108),Z2893,Z2893⟩,Z3708⟩,⟨⟨Z1018,(R Z5853 u56 56),Z1018,Z1018⟩,⟨(R Z2220 u108 108),(R (R Z7020 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3075 u44 44),(R (R Z7823 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩,(R (R Z4064 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4436,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1385 91),(R Z6554 u98 98),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2585,Z7257,Z2585,Z2585⟩,Z3270⟩,⟨⟨(R u78 Z492 78),Z4692,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u24 Z1621 24),Z6756,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2758,Z7542,Z2758,Z2758⟩,Z3524⟩,⟨⟨Z885,(R (R Z5488 u22 22) u112 112),Z885,Z885⟩,⟨(R u37 Z1972 37),Z6899,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2929 57),Z7773,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3764⟩,⟨⟨Z1138,(R (R Z6001 u44 44) u108 108),Z1138,Z1138⟩,⟨(R u101 Z2313 101),Z7060,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3117 57),(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4492,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1404 27),(R (R Z6603 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2630,Z7311,Z2630,Z2630⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4959 u22 22) u76 76) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1811,Z6805,Z1811,Z1811⟩,⟨Z2797,(R Z7693 u98 98),Z2797,Z2797⟩,Z3577⟩,⟨⟨Z924,Z5572,Z924,Z924⟩,⟨(R u57 Z2067 57),Z6954,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2947 57),Z7789,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3818⟩,⟨⟨Z1193,Z6077,Z1193,Z1193⟩,⟨(R u78 Z2374 78),(R Z7118 u98 98),(R u78 Z2374 78),(R u78 Z2374 78)⟩,Z3176,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4348 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6207 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2443,Z7146,Z2443,Z2443⟩,Z3204⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4592,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1513,(R (R Z6643 u44 44) u108 108),Z1513,Z1513⟩,⟨Z2675,Z7374,Z2675,Z2675⟩,Z3384⟩,⟨⟨(R u78 Z707 78),Z5409,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u101 Z1889 101),(R (R Z6856 u44 44) u108 108),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2840,(R Z7739 u98 98),Z2840,Z2840⟩,Z3639⟩,⟨⟨(R u91 Z979 91),(R (R Z5748 u56 56) u96 96),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z2167 u98 98) u108 108),Z7008,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z2998,Z7811,Z2998,Z2998⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4388,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1357,Z6499,Z1357,Z1357⟩,⟨Z2557,Z7169,Z2557,Z2557⟩,Z3247⟩,⟨⟨(R u65 Z441 65),(R (R Z4659 u56 56) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1564 27),Z6722,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2706 37),(R Z7528 u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3463⟩,⟨⟨(R Z745 u16 16),(R Z5442 u22 22),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u101 Z1934 101),Z6874,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2902,(R Z7755 u98 98),Z2902,Z2902⟩,Z3722⟩,⟨⟨Z1030,(R Z5869 u56 56),Z1030,Z1030⟩,⟨(R u37 Z2281 37),Z7029,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3093,(R (R Z7827 u44 44) u108 108),Z3093,Z3093⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1390 91),Z6570,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2591 u98 98),Z7264,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3277⟩,⟨⟨(R u27 Z518 27),Z4708,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6768,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z7547 u44 44) u108 108),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3547⟩,⟨⟨(R Z906 u22 22),(R (R Z5492 u22 22) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1986 101),(R Z6922 u98 98),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2933 121),(R (R Z7777 u44 44) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3783⟩,⟨⟨(R (R Z1142 u85 85) u88 88),Z6018,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z2322 101),Z7066,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3137 121),(R Z4232 u79 79)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4508,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1446 u76 76) u96 96),Z6612,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨Z2642,(R (R Z7346 u44 44) u108 108),Z2642,Z2642⟩,Z3322⟩,⟨⟨Z630,(R (R Z5209 u22 22) u79 79),Z630,Z630⟩,⟨(R Z1815 u100 100),(R Z6839 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2801,Z7701,Z2801,Z2801⟩,Z3591⟩,⟨⟨Z928,(R Z5591 u112 112),Z928,Z928⟩,⟨(R u121 Z2109 121),(R (R Z6985 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2951 57),Z7795,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3825⟩,⟨⟨(R (R Z1197 u85 85) u88 88),Z6090,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2385,Z7126,Z2385,Z2385⟩,Z3182,(R Z4300 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4316 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z6130 u98 98),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2394,(R Z7132 u98 98),Z2394,Z2394⟩,Z3192⟩,⟨⟨(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),(R (R Z4528 u96 96) u112 112),(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38)⟩,⟨Z1477,Z6622,Z1477,Z1477⟩,⟨Z2649,(R Z7357 u98 98),Z2649,Z2649⟩,Z3341⟩,⟨⟨(R Z644 u5 5),(R (R (R Z5264 u56 56) u79 79) u96 96),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u36 Z1824 36),(R Z6844 u98 98),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2806,(R (R Z7714 u44 44) u108 108),Z2806,Z2806⟩,Z3603⟩,⟨⟨Z933,(R Z5636 u112 112),Z933,Z933⟩,⟨Z2134,(R Z6995 u98 98),Z2134,Z2134⟩,⟨(R u57 Z2956 57),(R (R Z7800 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4358 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1331,(R Z6362 u98 98),Z1331,Z1331⟩,⟨(R u57 Z2490 57),Z7151,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3209⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4612,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u78 Z1532 78),(R (R Z6651 u44 44) u108 108),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2684,(R (R Z7381 u44 44) u108 108),Z2684,Z2684⟩,Z3432⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5426 u22 22),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u101 Z1894 101),Z6861,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2856,(R Z7744 u98 98),Z2856,Z2856⟩,Z3666⟩,⟨⟨(R u24 Z995 24),(R (R Z5839 u56 56) u112 112),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z2193 u44 44),Z7013,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7816,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4414,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1377 27),(R Z6534 u98 98),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2565,(R (R Z7208 u44 44) u108 108),Z2565,Z2565⟩,Z3260⟩,⟨⟨Z462,(R Z4668 u112 112),Z462,Z462⟩,⟨(R u91 Z1590 91),Z6737,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 Z2729 101),Z7533,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3495⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z5455 u22 22) u96 96),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1959 37),Z6892,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2911 u88 88),(R Z7764 u98 98),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3750⟩,⟨⟨(R Z1040 u88 88),Z5958,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z2291 37),Z7037,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3102 u108 108),(R (R Z7832 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩,(R (R Z4108 u56 56) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4468,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1397 27),(R (R Z6575 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2615,(R (R Z7272 u44 44) u108 108),Z2615,Z2615⟩,Z3295⟩,⟨⟨(R u91 Z554 91),(R Z4720 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1737 u38 38),Z6795,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2790,Z7558,Z2790,Z2790⟩,Z3566⟩,⟨⟨Z913,(R (R Z5505 u22 22) u56 56),Z913,Z913⟩,⟨(R u101 Z1998 101),Z6929,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2939 121),Z7782,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3792⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),(R Z6061 u98 98),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R Z2350 u38 38),Z7087,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3150 121),(R Z4252 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4324 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6142 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2420,(R (R Z7138 u44 44) u108 108),Z2420,Z2420⟩,Z3196⟩,⟨⟨Z317,(R (R Z4540 u56 56) u96 96),Z317,Z317⟩,⟨Z1496,(R (R Z6635 u44 44) u108 108),Z1496,Z1496⟩,⟨Z2656,Z7364,Z2656,Z2656⟩,Z3372⟩,⟨⟨Z663,(R Z5329 u96 96),Z663,Z663⟩,⟨(R u36 Z1831 36),(R (R Z6849 u44 44) u108 108),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2828 u56 56),Z7719,(R Z2828 u56 56),(R Z2828 u56 56)⟩,Z3616⟩,⟨⟨(R u27 Z945 27),(R Z5691 u112 112),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z2139 u44 44),Z7001,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2976 121),Z7804,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4366 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1348,Z6370,Z1348,Z1348⟩,⟨Z2537,(R (R Z7155 u44 44) u108 108),Z2537,Z2537⟩,Z3233⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4628,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u78 Z1545 78),Z6690,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2694 u100 100),(R Z7512 u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3439⟩,⟨⟨(R u78 Z717 78),(R Z5430 u22 22),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u101 Z1898 101),(R (R Z6865 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2888,(R (R (R Z7748 u44 44) u98 98) u108 108),Z2888,Z2888⟩,Z3690⟩,⟨⟨Z1005,(R Z5850 u112 112),Z1005,Z1005⟩,⟨Z2214,(R (R Z7017 u44 44) u108 108),Z2214,Z2214⟩,⟨Z3052,(R (R Z7820 u44 44) u108 108),Z3052,Z3052⟩,(R Z3915 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1381 91),(R (R (R Z6543 u44 44) u98 98) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2578,(R Z7251 u98 98),Z2578,Z2578⟩,Z3265⟩,⟨⟨(R Z481 u14 14),(R Z4680 u56 56),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u24 Z1608 24),Z6744,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u101 Z2740 101),(R (R Z7539 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3517⟩,⟨⟨(R u65 Z866 65),(R (R Z5463 u22 22) u96 96),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1969 37),Z6896,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2924 57),Z7770,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3760⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z5994,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z2307 101),Z7057,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3110 57),Z7845,(R u57 Z3110 57),(R u57 Z3110 57)⟩,(R Z4198 u79 79)⟩⟩,⟨⟨⟨Z139,Z4484,Z139,Z139⟩,⟨(R u27 Z1401 27),Z6598,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2623,(R (R Z7276 u44 44) u108 108),Z2623,Z2623⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z586 u16 16),Z4728,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u36 Z1774 36),Z6800,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2794,(R Z7688 u98 98),Z2794,Z2794⟩,Z3572⟩,⟨⟨Z920,(R Z5555 u56 56),Z920,Z920⟩,⟨Z2011,Z6951,Z2011,Z2011⟩,⟨(R u121 Z2944 121),Z7786,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3814⟩,⟨⟨(R u21 Z1160 21),Z6070,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2355 u14 14) u38 38),Z7092,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3172,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4336 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6162,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2434 u79 79),Z7143,(R Z2434 u79 79),(R Z2434 u79 79)⟩,Z3201⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4548 u96 96),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1501,(R (R Z6639 u44 44) u108 108),Z1501,Z1501⟩,⟨(R u36 Z2663 36),(R (R Z7370 u44 44) u108 108),(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3378⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z5403,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u37 Z1880 37),Z6853,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2834,(R Z7736 u98 98),Z2834,Z2834⟩,Z3633⟩,⟨⟨(R u91 Z964 91),(R (R Z5736 u96 96) u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z2164 u98 98) u108 108),Z7005,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2980 121),Z7808,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4374,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1354,Z6394,Z1354,Z1354⟩,⟨Z2551,Z7159,Z2551,Z2551⟩,Z3241⟩,⟨⟨(R u1 Z424 1),(R Z4652 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1558 27),Z6704,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2699 u100 100),(R (R (R Z7524 u44 44) u98 98) u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3446⟩,⟨⟨Z739,(R (R Z5436 u22 22) u112 112),Z739,Z739⟩,⟨(R u101 Z1903 101),Z6869,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2896,(R (R (R Z7752 u44 44) u98 98) u108 108),Z2896,Z2896⟩,Z3712⟩,⟨⟨Z1019,Z5854,Z1019,Z1019⟩,⟨(R Z2221 u108 108),(R (R Z7021 u44 44) u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3076 u44 44),(R (R Z7824 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4442 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z1387 91),(R Z6562 u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2588 u98 98),(R (R Z7258 u44 44) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3271⟩,⟨⟨(R u78 Z504 78),(R Z4696 u56 56),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R Z1629 u16 16),(R (R Z6757 u44 44) u108 108),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z7543,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3525⟩,⟨⟨Z892,(R (R Z5489 u22 22) u112 112),Z892,Z892⟩,⟨(R u37 Z1973 37),Z6900,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2930 121),Z7774,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3775⟩,⟨⟨Z1139,(R (R Z6002 u44 44) u108 108),Z1139,Z1139⟩,⟨(R u101 Z2316 101),(R (R Z7061 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3118 57),(R Z4224 u79 79)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4496,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u91 Z1422 91),Z6605,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2632,Z7312,Z2632,Z2632⟩,Z3317⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z4962 u22 22) u56 56) u76 76),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1812 u100 100),(R Z6829 u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2798,(R Z7695 u98 98),Z2798,Z2798⟩,Z3578⟩,⟨⟨Z925,Z5574,Z925,Z925⟩,⟨(R u121 Z2093 121),Z6957,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),Z7791,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3820⟩,⟨⟨Z1194,Z6085,Z1194,Z1194⟩,⟨(R Z2376 u112 112),Z7119,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3178,(R Z4288 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4352 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1307,Z6257,Z1307,Z1307⟩,⟨Z2449,Z7147,Z2449,Z2449⟩,Z3205⟩,⟨⟨(R u72 Z383 72),(R Z4596 u112 112),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1521 u14 14) u22 22),(R (R Z6644 u44 44) u108 108),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2677,Z7375,Z2677,Z2677⟩,Z3385⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5412 u56 56),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u101 Z1890 101),Z6857,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2841,(R Z7740 u98 98),Z2841,Z2841⟩,Z3641⟩,⟨⟨(R u91 Z980 91),(R (R Z5749 u56 56) u96 96),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2168 u98 98),(R (R Z7009 u44 44) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7812,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4396 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z1364 27),(R (R Z6507 u44 44) u108 108),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2558,Z7172,Z2558,Z2558⟩,Z3251⟩,⟨⟨(R u65 Z443 65),(R (R Z4660 u56 56) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1565 27),Z6723,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2708 37),(R Z7529 u98 98),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3465⟩,⟨⟨(R Z747 u16 16),(R (R Z5443 u22 22) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u101 Z1939 101),Z6877,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2907 u88 88),(R Z7756 u98 98),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3743⟩,⟨⟨Z1031,(R Z5870 u56 56),Z1031,Z1031⟩,⟨(R u37 Z2284 37),Z7030,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3096,(R (R Z7828 u44 44) u108 108),Z3096,Z3096⟩,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4454 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1391 91),Z6571,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2592 u98 98),(R (R Z7265 u44 44) u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3280⟩,⟨⟨(R u27 Z520 27),(R Z4710 u56 56),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6770,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2781,(R (R Z7548 u44 44) u108 108),Z2781,Z2781⟩,Z3550⟩,⟨⟨(R Z908 u22 22),(R (R Z5495 u22 22) u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1987 101),Z6923,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2934 121),(R (R Z7778 u44 44) u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3784⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z6022,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2325,Z7067,Z2325,Z2325⟩,(R u121 Z3138 121),(R (R Z4240 u56 56) u79 79)⟩⟩,⟨⟨⟨Z247,Z4512,Z247,Z247⟩,⟨(R u21 Z1455 21),Z6614,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2644,(R Z7353 u98 98),Z2644,Z2644⟩,Z3326⟩,⟨⟨Z634,(R (R (R Z5211 u22 22) u79 79) u96 96),Z634,Z634⟩,⟨Z1817,(R Z6840 u98 98),Z1817,Z1817⟩,⟨Z2802,Z7703,Z2802,Z2802⟩,Z3593⟩,⟨⟨Z929,(R (R Z5601 u96 96) u112 112),Z929,Z929⟩,⟨Z2112,Z6988,Z2112,Z2112⟩,⟨(R u57 Z2952 57),Z7796,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3830⟩,⟨⟨(R (R Z1198 u85 85) u88 88),Z6094,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2386,(R Z7128 u98 98),Z2386,Z2386⟩,Z3184,Z4304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24080 ok24080)
