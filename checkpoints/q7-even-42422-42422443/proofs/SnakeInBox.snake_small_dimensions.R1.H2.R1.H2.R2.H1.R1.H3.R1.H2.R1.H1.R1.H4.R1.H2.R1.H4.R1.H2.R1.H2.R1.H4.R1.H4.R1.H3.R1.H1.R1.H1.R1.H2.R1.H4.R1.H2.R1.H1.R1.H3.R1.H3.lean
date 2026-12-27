import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s23671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963862688898400296) (lf 57349) (lf 57349)) (node (lf 828755251310133384) (lf 990890333708189708) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5436416009) (lf 120958090969136) (lf 5436416009) (lf 5436416009)) (lf 16712114357)) (node (node (lf 110512261111941) (lf 6641584557038233780252) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318524493969) (lf 999906877402497092) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430052505) (lf 8191237164420267802660) (lf 14430052505) (lf 14430052505)) (lf 141304358756543)) (node (node (lf 3825410057) (lf 9150359766565317345310) (lf 3825410057) (lf 3825410057)) (node (lf 16711688377) (lf 891787498379329544) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490653) (lf 9445723866517553774662) (lf 141302345490653) (lf 141302345490653)) (lf 3375385)) (node (node (lf 6510092313) (lf 9298194936729743179822) (lf 6510092313) (lf 6510092313)) (node (lf 12953575611) (lf 999876089399083020) (lf 12953575611) (lf 12953575611)) (lf 8389500973) (lf 3342687))) (node (node (node (lf 89070240841860) (lf 1135001673762045996) (lf 89070240841860) (lf 89070240841860)) (node (lf 3020201997) (lf 12013830180) (lf 3020201997) (lf 3020201997)) (node (lf 129757137633420) (lf 129755526299716) (lf 129757137633420) (lf 129757137633420)) (lf 16712114361)) (node (node (lf 95118293082253) (lf 9150359765465805717532) (lf 95118293082253) (lf 95118293082253)) (node (lf 417811) (lf 999920069864292403) (lf 417811) (lf 417811)) (node (lf 1117015867253129368) (lf 8781641061171104284708) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 8658083937)) (node (node (lf 102265185861787) (lf 9150368779262130241576) (lf 102265185861787) (lf 102265185861787)) (node (lf 1126003273486450842) (lf 9445372553860781031436) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 130307497681061) (lf 8707863122861712195676) (lf 130307497681061) (lf 130307497681061)) (lf 3195179)) (node (node (lf 88255274414894044026257412) (lf 9298113878533520130106) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96718788228421268288241712) (lf 107761669537806) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139654017630382) (lf 3449251))) (node (node (node (lf 1006706695) (lf 1116998270368809024) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884133) (lf 15972810803) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430134419) (lf 140752253354076) (lf 14430134419) (lf 14430134419)) (lf 114852675792889672658419804)) (node (node (lf 86871083442310) (lf 7084387479601361141788) (lf 86871083442310) (lf 86871083442310)) (node (lf 516147) (lf 7231754255613330292744) (lf 516147) (lf 516147)) (node (lf 12839492374438441811996) (lf 8191345257408394657840) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358772929)) (node (node (lf 121508719730843) (lf 9298113868637915480104) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221912093) (lf 6493992581253686394892) (lf 35738221912093) (lf 35738221912093)) (lf 1108016365720846534) (lf 3522881)) (node (node (lf 8412526037914533249156) (lf 9298276015816687157320) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 811075) (lf 8117450176030667472910) (lf 811075) (lf 811075)) (lf 958515) (lf 900803498022076440))) (node (node (node (lf 13355835527) (lf 1035951069262037088) (lf 13355835527) (lf 13355835527)) (node (lf 855780697969049742) (lf 98417297195044) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967038163) (lf 1062934181703188506) (lf 14967038163) (lf 14967038163)) (lf 139104127525053)) (node (node (lf 14161240211) (lf 9298113862040845713436) (lf 14161240211) (lf 14161240211)) (node (lf 2023591) (lf 129751499767816) (lf 2023591) (lf 2023591)) (node (lf 123160269340830) (lf 1062957271447371844) (lf 123160269340830) (lf 123160269340830)) (lf 3178761)) (node (node (lf 122606218076303) (lf 9371783753541599313964) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557138589) (lf 8117414146134136815628) (lf 106115557138589) (lf 106115557138589)) (lf 827433) (lf 3211601)) (node (node (lf 3288670245) (lf 12013600776) (lf 3288670245) (lf 3288670245)) (node (lf 127007083520135) (lf 103364428267546) (lf 127007083520135) (lf 127007083520135)) (lf 1859795) (lf 1116978479159509020)))) (node (node (node (node (lf 286727) (lf 1116985076229275688) (lf 286727) (lf 286727)) (node (lf 7181131821) (lf 1112519959240359948) (lf 7181131821) (lf 7181131821)) (node (lf 13490495625) (lf 140749300564016) (lf 13490495625) (lf 13490495625)) (lf 16443547861)) (node (node (lf 110512261243017) (lf 8264898035527627112476) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766673) (lf 108857020432435) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101239449) (lf 891802891542118436) (lf 15101239449) (lf 15101239449)) (lf 9445881521099734106334)) (node (node (lf 101165338640520) (lf 9298113863140357341214) (lf 101165338640520) (lf 101165338640520)) (node (lf 9150449853405299277976) (lf 8781641045777941495816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1859683) (lf 8781713137456840015942) (lf 1859683) (lf 1859683)) (lf 3440927)) (node (node (lf 1297089473536049180) (lf 7896044232040197341236) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12819325103) (lf 8191345237617185357836) (lf 12819325103) (lf 12819325103)) (lf 15906676909) (lf 3244397))) (node (node (node (lf 4630585349) (lf 900818891184865332) (lf 4630585349) (lf 4630585349)) (node (lf 7315234829) (lf 13154803780) (lf 7315234829) (lf 7315234829)) (node (lf 5436465167) (lf 120959567364166) (lf 5436465167) (lf 5436465167)) (lf 8389615675)) (node (node (lf 11610988677) (lf 7379481341585722294300) (lf 11610988677) (lf 11610988677)) (node (lf 1466515) (lf 1153057309057876060) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 8781713118765142343716) (lf 6241869851) (lf 6241869851)) (lf 70926889590849)) (node (node (lf 1946378253) (lf 7822257249148155150376) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026797) (lf 103363488743436) (lf 35738222026797) (lf 35738222026797)) (node (lf 134705543946405) (lf 9445795936206219739228) (lf 134705543946405) (lf 134705543946405)) (lf 3440943)) (node (node (lf 99517413499043) (lf 9150593972437638709312) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171377) (lf 129751902421006) (lf 106115557171377) (lf 106115557171377)) (lf 909393) (lf 3375485))) (node (node (node (lf 1543626759) (lf 1026930675867746376) (lf 1543626759) (lf 1543626759)) (node (lf 3288719375) (lf 792718200235491354) (lf 3288719375) (lf 3288719375)) (node (lf 64327672045637) (lf 130857722298476) (lf 64327672045637) (lf 64327672045637)) (lf 141304224768237)) (node (node (lf 79724190736521) (lf 9150422815860589019164) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515699) (lf 8707493781512778776584) (lf 1515699) (lf 1515699)) (node (lf 69825498701911) (lf 8117450201319434911804) (lf 69825498701911) (lf 69825498701911)) (lf 1157564759124410592)) (node (node (lf 990895282651873420) (lf 9150620980841263448104) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570810909) (lf 8117306059743079727116) (lf 68723570810909) (lf 68723570810909)) (lf 843877) (lf 3227973)) (node (node (lf 3154452519) (lf 9372081013107238862932) (lf 3154452519) (lf 3154452519)) (node (lf 11953868501719538221060) (lf 9445615749340171108366) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 111830139851395718072385586) (lf 756690508969213980))) (node (node (node (lf 40133852209159) (lf 1117018061578109028) (lf 40133852209159) (lf 40133852209159)) (node (lf 1450033) (lf 1112519960850972708) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 9445795899922336022554) (lf 14967038103) (lf 14967038103)) (lf 9445872513899808129212)) (node (node (lf 10268893331) (lf 9298167905236374257692) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 8707601867903835865096) (lf 4362543157) (lf 4362543157)) (node (lf 1843297) (lf 9445723865418042146884) (lf 1843297) (lf 1843297)) (lf 3326217)) (node (node (lf 855771350710796430) (lf 9150485875051465343020) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808194401697964) (lf 8117450174931155845132) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 991305) (lf 3391829)) (node (node (lf 3825541129) (lf 882803942382665736) (lf 3825541129) (lf 3825541129)) (node (lf 1035945575462789254) (lf 96768029491236) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8389599349) (lf 900806796556959774)))) (node (node (node (node (lf 548899) (lf 810742500590780460) (lf 548899) (lf 548899)) (node (lf 1342130966965354530) (lf 738668407637180430) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 876635) (lf 120958896275516) (lf 876635) (lf 876635)) (lf 1040503)) (node (node (lf 7379454317793297612932) (lf 9297915703657241051164) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 797232803100295312) (lf 1112519963132674118) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711950537) (lf 9445624768634053771300) (lf 16711950537) (lf 16711950537)) (lf 9408965512754617893054)) (node (node (lf 10404368998033204142098) (lf 7379472340983537303592) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8254873627) (lf 6493893502061884063756) (lf 8254873627) (lf 8254873627)) (node (lf 126459139874978) (lf 1071977664975962192) (lf 126459139874978) (lf 126459139874978)) (lf 3326241)) (node (node (lf 11208532131) (lf 9297996781644673400884) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 8707863078881247084556) (lf 17114325167) (lf 17114325167)) (lf 8523735147) (lf 3285391))) (node (node (node (lf 9463472261) (lf 900822189719748666) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723173) (lf 974928) (lf 59927477723173) (lf 59927477723173)) (node (lf 7449862223) (lf 14764703824) (lf 7449862223) (lf 7449862223)) (lf 16980598971)) (node (node (lf 1216014782356905990) (lf 9297942725255005323292) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11363716797751741530148) (lf 1153057309192093790) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810525) (lf 8117450194722365145136) (lf 1810525) (lf 1810525)) (lf 8658034785)) (node (node (lf 51129237069837) (lf 8265042157312772997160) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 129751768203276) (lf 33539064504349) (lf 33539064504349)) (lf 1099004218327990436) (lf 3424567)) (node (node (lf 99517145063557) (lf 9372062987713613070400) (lf 99517145063557) (lf 99517145063557)) (node (lf 869299194305118384) (lf 7305649321597894688782) (lf 869299194305118384) (lf 869299194305118384)) (lf 893009) (lf 3539325))) (node (node (node (lf 4765048839) (lf 1008922874427998292) (lf 4765048839) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 84667764465690) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832804037) (lf 9445471640749164757018) (lf 14832804037) (lf 14832804037)) (lf 141304224719085)) (node (node (lf 79724123619464) (lf 9150449837458353291292) (lf 79724123619464) (lf 79724123619464)) (node (lf 2023609) (lf 6936615357632695353352) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664186958) (lf 8707863105269526151228) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1157563659344150720)) (node (node (lf 2080595983) (lf 9372080988917983051816) (lf 2080595983) (lf 2080595983)) (node (lf 95509714816837451367415836) (lf 7231916387398939181068) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 991335) (lf 3162439)) (node (node (lf 11745419427) (lf 9298276032309361573990) (lf 11745419427) (lf 11745419427)) (node (lf 13490495621) (lf 990869989521752078) (lf 13490495621) (lf 13490495621)) (lf 2007251) (lf 837755302262030364))) (node (node (node (lf 9740205152083657170948) (lf 1144050654458658936) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4362477615) (lf 990888681219186736) (lf 4362477615) (lf 4362477615)) (node (lf 122609976533143) (lf 8117360116132747804708) (lf 122609976533143) (lf 122609976533143)) (lf 70927023726687)) (node (node (lf 10671546515) (lf 9298194926834138529820) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 8117414143935113560072) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329681) (lf 9445795923012080205892) (lf 70925010329681) (lf 70925010329681)) (lf 3260685)) (node (node (lf 999903581552427150) (lf 9150620983040286703660) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808193998979228) (lf 9445615748240659480588) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13282196221107966115880) (lf 3178845)) (node (node (lf 97318121824393) (lf 1071931485487259656) (lf 97318121824393) (lf 97318121824393)) (node (lf 4899528773) (lf 120957285662756) (lf 4899528773) (lf 4899528773)) (lf 8389566565) (lf 1134993977180651550)))) (node (node (node (node (lf 1335429) (lf 963864887921655852) (lf 1335429) (lf 1335429)) (node (lf 4094042157) (lf 990869989521514510) (lf 4094042157) (lf 4094042157)) (node (lf 1613965) (lf 140750105870396) (lf 1613965) (lf 1613965)) (lf 2023655)) (node (node (lf 147336437276676) (lf 7084324429206577840156) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466419) (lf 129754385449040) (lf 1466419) (lf 1466419)) (node (lf 1117015867253227720) (lf 1071946878650286116) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70927023841377)) (node (node (lf 102815008792731) (lf 9371720700947792756776) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 8117206980551277395980) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315693605) (lf 1153043558988234832) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 55528894341157) (lf 9298023806540972556346) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592305) (lf 9445795892225754628108) (lf 4362592305) (lf 4362592305)) (lf 17047609574) (lf 3252619))) (node (node (node (lf 13221601413) (lf 1135009370343440442) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 14899634270) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513262256791076936) (lf 17180917840) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 70926889492573)) (node (node (lf 96216999387271) (lf 7379508363183486566428) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759972) (lf 5239505895649074839560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057693) (lf 891809488611885104) (lf 68725987057693) (lf 68725987057693)) (lf 141304359002337)) (node (node (lf 6241624093) (lf 9298059825442386935848) (lf 6241624093) (lf 6241624093)) (node (lf 68723570860061) (lf 693631313797922828) (lf 68723570860061) (lf 68723570860061)) (lf 7449927751) (lf 3522875)) (node (node (lf 125906229436549) (lf 9150593976835685220424) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231119024) (lf 8707601871202370748430) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 663601) (lf 3441023))) (node (node (node (lf 11208302727) (lf 1008923973939626070) (lf 11208302727) (lf 11208302727)) (node (lf 131404458762415) (lf 1071941381091909658) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104422856248672278) (lf 8191237158922709663770) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224653501)) (node (node (lf 1812127763) (lf 8486403079600620503068) (lf 1812127763) (lf 1812127763)) (node (lf 1564839) (lf 96766150443016) (lf 1564839) (lf 1564839)) (node (lf 105785658223678075989245982) (lf 8781541999571487998020) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3318163)) (node (node (lf 86441664369572064459407374) (lf 9297969755648862617644) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021045) (lf 8707655913298387664908) (lf 139100906021045) (lf 139100906021045)) (lf 8121016361) (lf 3162443)) (node (node (lf 15503515783) (lf 16576544819) (lf 15503515783) (lf 15503515783)) (node (lf 98530627489893313900199942) (lf 8707863079980758712334) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023603) (lf 963856091828633628))) (node (node (node (lf 110511187370119) (lf 8264852999531353325596) (lf 110511187370119) (lf 110511187370119)) (node (lf 11215908654132681343016) (lf 891820490371940420) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101255881) (lf 8117414159328276348964) (lf 15101255881) (lf 15101255881)) (lf 141304358985951)) (node (node (lf 14429642887) (lf 6346436652957855711262) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 8191237149027105013768) (lf 12416622745) (lf 12416622745)) (node (lf 6510321745) (lf 1071965570347958342) (lf 6510321745) (lf 6510321745)) (lf 3211535)) (node (node (lf 6509813785) (lf 6862999539014284247086) (lf 6509813785) (lf 6509813785)) (node (lf 4228341807) (lf 8707754992490189996044) (lf 4228341807) (lf 4228341807)) (lf 876643) (lf 3162463)) (node (node (lf 101716705222793) (lf 16577036300) (lf 101716705222793) (lf 101716705222793)) (node (lf 4899528713) (lf 103365904662576) (lf 4899528713) (lf 4899528713)) (lf 7852433461) (lf 837761899331797032))))) (node (node (node (node (node (lf 155653) (lf 1008898685172187176) (lf 155653) (lf 155653)) (node (lf 828759099802173576) (lf 1062947927746248716) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512069) (lf 122057602613296) (lf 13490512069) (lf 13490512069)) (lf 16980549861)) (node (node (lf 92919001391241) (lf 6862945485923151052828) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751783057) (lf 1071964475467087940) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711868569) (lf 8707745998485074772004) (lf 16711868569) (lf 16711868569)) (lf 140204578824415)) (node (node (lf 1261038683667218440) (lf 8264925058224903012382) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416524441) (lf 8117459179931387346952) (lf 12416524441) (lf 12416524441)) (node (lf 17248821471) (lf 8707863110767084290118) (lf 17248821471) (lf 17248821471)) (lf 3162395)) (node (node (lf 1297071879068287000) (lf 9298276001523035996206) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 12953575599) (lf 1062926485121794060) (lf 12953575599) (lf 12953575599)) (lf 68726792429613) (lf 3309923))) (node (node (node (lf 1089541) (lf 1144008873016803372) (lf 1089541) (lf 1089541)) (node (lf 7315234853) (lf 11811577904) (lf 7315234853) (lf 7315234853)) (node (lf 5436465223) (lf 130855037943876) (lf 5436465223) (lf 5436465223)) (lf 17249018041)) (node (node (lf 10537279629) (lf 9297933718055750565916) (lf 10537279629) (lf 10537279629)) (node (lf 1482931) (lf 1071977664975962163) (lf 1482931) (lf 1482931)) (node (lf 1117015867118911640) (lf 9445723847825856102436) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 8658083905)) (node (node (lf 102265051635858) (lf 9297942731852075089960) (lf 102265051635858) (lf 102265051635858)) (node (lf 1126004372998078618) (lf 84671790792716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 125909316706469) (lf 8781650099156684619868) (lf 125909316706469) (lf 125909316706469)) (lf 3244331)) (node (node (lf 95119098552483) (lf 9298276008120105762874) (lf 95119098552483) (lf 95119098552483)) (node (lf 106115691421873) (lf 108861181181966) (lf 106115691421873) (lf 106115691421873)) (lf 909421) (lf 3473785))) (node (node (node (lf 1543577607) (lf 1135012668878323776) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 15973376110) (lf 130303739076749) (lf 130303739076749)) (node (lf 117661972979858) (lf 129757271130206) (lf 117661972979858) (lf 117661972979858)) (lf 114852675792889672658419772)) (node (node (lf 95667176464518) (lf 7379535384781250838556) (lf 95667176464518) (lf 95667176464518)) (node (lf 417831) (lf 7305541231908302716936) (lf 417831) (lf 417831)) (node (lf 16980386013) (lf 8707854091473201627184) (lf 16980386013) (lf 16980386013)) (lf 141304224751841)) (node (node (lf 103364630364300) (lf 9371900844932887904296) (lf 103364630364300) (lf 103364630364300)) (node (lf 68723839311917) (lf 7231862344203410636812) (lf 68723839311917) (lf 68723839311917)) (lf 1108016365720846502) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 9150621005030519259220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 8191237152325639897102) (lf 1613893) (lf 1613893)) (lf 1007699) (lf 1026904287588679704))) (node (node (node (lf 13355901063) (lf 1117015862554853472) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176731410598) (lf 990882084149420068) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134471) (lf 1071941381092147226) (lf 14430134471) (lf 14430134471)) (lf 9445872513900345131228)) (node (node (lf 945853788618670227) (lf 8265105201110486532124) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 2023575) (lf 130851011411976) (lf 2023575) (lf 2023575)) (node (lf 139653010940062) (lf 1153029265336959044) (lf 139653010940062) (lf 139653010940062)) (lf 3211529)) (node (node (lf 122608365592731) (lf 9150449846254446313516) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472885) (lf 8781496932788888633356) (lf 139101174472885) (lf 139101174472885)) (lf 8121000009) (lf 3244369)) (node (node (lf 3825541157) (lf 693629112828510216) (lf 3825541157) (lf 3825541157)) (node (lf 126458200129735) (lf 10335420442) (lf 126458200129735) (lf 126458200129735)) (lf 1859763) (lf 1134992877669023772)))) (node (node (node (node (lf 548871) (lf 1134999474738790440) (lf 548871) (lf 548871)) (node (lf 1342104577880981538) (lf 1153019920293822476) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 110514207752328) (lf 107764756545596) (lf 110514207752328) (lf 110514207752328)) (lf 16443547829)) (node (node (lf 6198790635083801870468) (lf 8412471988117571960860) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751733905) (lf 108863664291910) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711852233) (lf 8117459195324550135844) (lf 16711852233) (lf 16711852233)) (lf 9445881521099734106302)) (node (node (lf 1269787) (lf 9298194927933650157598) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9445723832432693313544) (lf 1531963) (lf 1531963)) (node (lf 106993846205060452603936802) (lf 9445795924111591833670) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3178785)) (node (node (lf 1297089473536032792) (lf 8264979113515059462196) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12819325087) (lf 8707854071681992327180) (lf 12819325087) (lf 12819325087)) (lf 16980484269) (lf 3260781))) (node (node (node (lf 2483134469) (lf 1008905282241953844) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 13289021510) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 129755660517446) (lf 6375989319) (lf 6375989319)) (lf 8523833403)) (node (node (lf 11611119757) (lf 8264925057125391384604) (lf 11611119757) (lf 11611119757)) (node (lf 1482805) (lf 1062971565098647603) (lf 1482805) (lf 1482805)) (node (lf 6376087635) (lf 9445795905419894161444) (lf 6376087635) (lf 6376087635)) (lf 8658067553)) (node (node (lf 4093878299) (lf 9150422822457658785832) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026781) (lf 107761535320076) (lf 35738222026781) (lf 35738222026781)) (node (lf 1099008066820260036) (lf 8781713150650979549278) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309873)) (node (node (lf 125906229436579) (lf 9298167925027583557696) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197728441) (lf 130851414065166) (lf 141300197728441) (lf 141300197728441)) (lf 909361) (lf 3391869))) (node (node (node (lf 2617368583) (lf 1035937875122503752) (lf 2617368583) (lf 2617368583)) (node (lf 7449485359) (lf 846761396367941658) (lf 7449485359) (lf 7449485359)) (node (lf 1531287651155091538) (lf 140753327095916) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 141304224768221)) (node (node (lf 97316511015053) (lf 9297996768450533867548) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564857) (lf 8781280757807751200776) (lf 1564857) (lf 1564857)) (node (lf 53332690001951) (lf 8117459208518689669180) (lf 53332690001951) (lf 53332690001951)) (lf 1157564759124410560)) (node (node (lf 990895282651873420) (lf 9298194933431208296488) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570745373) (lf 8191093036038052151308) (lf 68723570745373) (lf 68723570745373)) (lf 8121016421) (lf 3260741)) (node (node (lf 6912548903) (lf 9298276029010826690656) (lf 6912548903) (lf 6912548903)) (node (lf 11953940559313576148996) (lf 8117459183229922230286) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2023669) (lf 774704907478728732))) (node (node (node (lf 9740205143286557491204) (lf 1135032460087623780) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189365801) (lf 846773490995847216) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430036119) (lf 7231916400593078714404) (lf 14430036119) (lf 14430036119)) (lf 9335178535360133824700)) (node (node (lf 10671562903) (lf 9371954881531346681884) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 7305703361494888349704) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051153) (lf 8707863109667572662340) (lf 53332690051153) (lf 53332690051153)) (lf 3178765)) (node (node (lf 999886538786652302) (lf 9298059827641410191404) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298023808194401697948) (lf 8191237151226128269324) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 991273) (lf 3359063)) (node (node (lf 89462576903014139050622984) (lf 891811141637423112) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 126458200121478) (lf 103365099356196) (lf 126458200121478) (lf 126458200121478)) (lf 8121131109) (lf 963857191340261406)))) (node (node (node (node (lf 9518817198302440767492) (lf 837764098355052588) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1342130966965370914) (lf 792711603165724686) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1486246157188972610) (lf 122058407919676) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 974935)) (node (node (lf 7379454317793767399558) (lf 9371702679952213475356) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 864788446912544912) (lf 120952453726259) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101141145) (lf 990882084149657636) (lf 15101141145) (lf 15101141145)) (lf 2105473)) (node (node (lf 10404369013426501156891) (lf 7822194198753371848744) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 94905178124558541550665754) (lf 6936615359831718608908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1153042459476590672) (lf 1876069) (lf 1876069)) (lf 3178789)) (node (node (lf 15235063971) (lf 9298023803242437673012) (lf 15235063971) (lf 15235063971)) (node (lf 17114325151) (lf 8781650055176219508748) (lf 17114325151) (lf 17114325151)) (lf 8523735143) (lf 3482023))) (node (node (node (lf 11074084997) (lf 954865385248292922) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 2023504) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 14898937936) (lf 6375989263) (lf 6375989263)) (lf 17114816699)) (node (node (lf 1216014783430647814) (lf 9371729701549977747484) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103916265447589) (lf 1071986465699643500) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332555817045) (lf 8191237171017337569328) (lf 53332555817045) (lf 53332555817045)) (lf 8658034753)) (node (node (lf 51131384569883) (lf 8412616109902717845544) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 130851279847436) (lf 68723570860085) (lf 68723570860085)) (lf 1099008066820014244) (lf 3359035)) (node (node (lf 125906229469349) (lf 9372081002112122585152) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595545776) (lf 738668409583337486) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 892977) (lf 3359103))) (node (node (node (lf 79187223900077411688054791) (lf 1117009265485086804) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 97318524477583) (lf 990876586591281178) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443482325) (lf 8117414153830718210074) (lf 16443482325) (lf 16443482325)) (lf 141304224719069)) (node (node (lf 792713258540826760) (lf 9298023790048298139676) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1564851) (lf 7231763262812585050120) (lf 1564851) (lf 1564851)) (node (lf 105784551419033653416149022) (lf 891820483728162884) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162371)) (node (node (lf 6375596059) (lf 9150368781461153497132) (lf 6375596059) (lf 6375596059)) (node (lf 106115557187765) (lf 7305703363693911605260) (lf 106115557187765) (lf 106115557187765)) (lf 843849) (lf 3211591)) (node (node (lf 15503515811) (lf 9372081032898448162936) (lf 15503515811) (lf 15503515811)) (node (lf 15369674949) (lf 8191345238716696985614) (lf 15369674949) (lf 15369674949)) (lf 2056439) (lf 864776900026302492))) (node (node (node (lf 84122371432583) (lf 6641611576436974796824) (lf 84122371432583) (lf 84122371432583)) (node (lf 35737416605737) (lf 999895880608145456) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798001593970114710) (lf 8707655926492527198244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457138711704186634747966)) (node (node (lf 14429642899) (lf 9298275991627431346204) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 7305793433487435923464) (lf 8120639513) (lf 8120639513)) (node (lf 6510338129) (lf 990900775847329862) (lf 6510338129) (lf 6510338129)) (lf 3293453)) (node (node (lf 2080612377) (lf 9298276000423524368428) (lf 2080612377) (lf 2080612377)) (node (lf 4362592315) (lf 891789697402585100) (lf 4362592315) (lf 4362592315)) (lf 7449976939) (lf 3195229)) (node (node (lf 101716705222821) (lf 1071955126732570632) (lf 101716705222821) (lf 101716705222821)) (node (lf 40136939708425) (lf 122056797306916) (lf 40136939708425) (lf 40136939708425)) (lf 8389566549) (lf 1144001176435408926)))) (node (node (node (node (lf 1204359) (lf 1008900884195442732) (lf 1204359) (lf 1204359)) (node (lf 3288702989) (lf 1112518859862933518) (lf 3288702989) (lf 3288702989)) (node (lf 1941725) (lf 13153992772) (lf 1941725) (lf 1941725)) (lf 2023639)) (node (node (lf 147337511018500) (lf 7379472334386467536924) (lf 147337511018500) (lf 147337511018500)) (node (lf 434227) (lf 135805524607056) (lf 434227) (lf 434227)) (node (lf 1008923978503880856) (lf 1153011673150914596) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 70927023841345)) (node (node (lf 102815008776339) (lf 6862972514117985091624) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295844221082) (lf 8190993956846249820172) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7852564549) (lf 1071986461069115472) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 88253503491431971867082756) (lf 9150485882748046737466) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575921) (lf 90169483231246) (lf 4362575921) (lf 4362575921)) (lf 16040902830) (lf 3375481))) (node (node (node (lf 13221798021) (lf 900825488254632000) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577765) (lf 15838576691) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 122060555403356) (lf 5839167571) (lf 5839167571)) (lf 70926889492541)) (node (node (lf 96217938927759) (lf 8412526031313100505116) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675520925874) (lf 76974940848136) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725718556701) (lf 8117459201921619902512) (lf 68725718556701) (lf 68725718556701)) (lf 141304359002305)) (node (node (lf 51131384569869) (lf 9371846801737359360040) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738221977645) (lf 8117261023746805940236) (lf 35738221977645) (lf 35738221977645)) (lf 131407143526599) (lf 3277117)) (node (node (lf 6641602578041397330052) (lf 8486529204579442917448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620096901296) (lf 8781496933888400261134) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 8657707057) (lf 3539327))) (node (node (node (lf 13355786375) (lf 1117010364996714582) (lf 13355786375) (lf 13355786375)) (node (lf 131403519221903) (lf 1153006175592538138) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419007622332438) (lf 9445615755937240875034) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 141304224522429)) (node (node (lf 5570256915) (lf 9150485866255372320796) (lf 5570256915) (lf 5570256915)) (node (lf 1564823) (lf 108860778528776) (lf 1564823) (lf 1564823)) (node (lf 140202833862815) (lf 9445624786226239815748) (lf 140202833862815) (lf 140202833862815)) (lf 3358983)) (node (node (lf 87421577519247) (lf 7084387488397454164012) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399599773) (lf 8781442889593360089100) (lf 103916399599773) (lf 103916399599773)) (lf 6912811049) (lf 3195211)) (node (node (lf 8486285992611741450374) (lf 135805658841139) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 8781650056275731136526) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056419) (lf 1008892088102420508))) (node (node (node (lf 84122371432581) (lf 9371657643955939688476) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318524526761) (lf 107757508788275) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950551) (lf 7305793448880598712356) (lf 16711950551) (lf 16711950551)) (lf 141304358985919)) (node (node (lf 7895918115861830975622) (lf 7379454321087469649950) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 8707745983091911983112) (lf 16711622837) (lf 16711622837)) (node (lf 8657838173) (lf 1153030364848586822) (lf 8657838173) (lf 8657838173)) (lf 3244303)) (node (node (lf 4362313753) (lf 7084360467899201519662) (lf 4362313753) (lf 4362313753)) (node (lf 4228341791) (lf 8781541968785162420236) (lf 4228341791) (lf 4228341791)) (lf 1007723) (lf 3211615)) (node (node (lf 6789194545579406164104) (lf 846775145632071692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436416069) (lf 107763951239216) (lf 5436416069) (lf 5436416069)) (lf 16980582645) (lf 864783497096069160))))) (node (node (node (node (node (lf 286725) (lf 1026913083681701928) (lf 286725) (lf 286725)) (node (lf 828759099802157192) (lf 1112518859728715788) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 110514274869385) (lf 129754184122416) (lf 110514274869385) (lf 110514274869385)) (lf 16980549845)) (node (node (lf 110511187435657) (lf 7379454319987958022172) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751766697) (lf 1112519962998456388) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101239497) (lf 8781532974780047196196) (lf 15101239497) (lf 15101239497)) (lf 140204578824383)) (node (node (lf 10268893321) (lf 9297942726354516951070) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 8191345235418162102280) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 8781650087062056714310) (lf 17248821469) (lf 17248821469)) (lf 3195163)) (node (node (lf 1297089471254331416) (lf 7084387492795500675124) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 12953575583) (lf 1071933684510752780) (lf 12953575583) (lf 12953575583)) (lf 13429788191944845590572) (lf 3309929))) (node (node (node (lf 872488965) (lf 837768496401563700) (lf 872488965) (lf 872488965)) (node (lf 4094009357) (lf 12013928496) (lf 4094009357) (lf 4094009357)) (node (lf 6376005711) (lf 140750642741316) (lf 6376005711) (lf 6376005711)) (lf 1153058410315284664)) (node (node (lf 11611021453) (lf 9371720694350722990108) (lf 11611021453) (lf 11611021453)) (node (lf 1532083) (lf 1112519964609069148) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 8707863092075386617892) (lf 6376104027) (lf 6376104027)) (lf 8658067577)) (node (node (lf 102265185853586) (lf 6862999535715749363752) (lf 102265185853586) (lf 102265185853586)) (node (lf 1548349) (lf 90169349013516) (lf 1548349) (lf 1548349)) (node (lf 134706081079461) (lf 9445732885811436437596) (lf 134706081079461) (lf 134706081079461)) (lf 3309867)) (node (node (lf 99517145063587) (lf 8412616123096857378880) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197744829) (lf 9530114062) (lf 141300197744829) (lf 141300197744829)) (lf 7449976881) (lf 3187075))) (node (node (node (lf 2617319431) (lf 1144019868133081152) (lf 2617319431) (lf 2617319431)) (node (lf 1062946280693858444) (lf 15972884590) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 130856782774366) (lf 1744981) (lf 1744981)) (lf 114852675792889672658288700)) (node (node (lf 95668115996815) (lf 8264979100320919928860) (lf 95668115996815) (lf 95668115996815)) (node (lf 417815) (lf 8117197971152999383048) (lf 417815) (lf 417815)) (node (lf 1135030266232471708) (lf 8781713125362212110384) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224751809)) (node (node (lf 120956816408716) (lf 8486529186987256873000) (lf 120956816408716) (lf 120956816408716)) (node (lf 33538661785629) (lf 7305649320498383061004) (lf 33538661785629) (lf 33538661785629)) (lf 1108012517094375590) (lf 3178821)) (node (node (lf 8412526040113757855876) (lf 9298276022413756923988) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 8707745986390446866446) (lf 55531042054213) (lf 55531042054213)) (lf 1007667) (lf 1116976280136253464))) (node (node (node (lf 13356032135) (lf 1135030261064368224) (lf 13356032135) (lf 13356032135)) (node (lf 1071953480082833550) (lf 999889285216452644) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430134423) (lf 1153006175592775706) (lf 14430134423) (lf 14430134423)) (lf 9445872513900345131196)) (node (node (lf 1237015) (lf 9371909845535072895004) (lf 1237015) (lf 1237015)) (node (lf 9076653869361316282518) (lf 7231862342004387381256) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621446814) (lf 8191345268403510935620) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3227913)) (node (node (lf 122606218043535) (lf 9298023798844391161900) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971869) (lf 7305793435686459179020) (lf 139100905971869) (lf 139100905971869)) (lf 8120999977) (lf 3260753)) (node (node (lf 2751766537) (lf 738665109102297096) (lf 2751766537) (lf 2751766537)) (node (lf 117661167575174) (lf 120956614574106) (lf 117661167575174) (lf 117661167575174)) (lf 1728691) (lf 1144000076923781148)))) (node (node (node (node (lf 286739) (lf 1144006673993547816) (lf 286739) (lf 286739)) (node (lf 1342130966160048162) (lf 9529876494) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 745551) (lf 108864268189756) (lf 745551) (lf 745551)) (lf 16443416757)) (node (node (lf 7379382255801213173892) (lf 8486258964412544385052) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7084346957107568115856) (lf 135802974240838) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14295834777) (lf 8191246171619522560036) (lf 14295834777) (lf 14295834777)) (lf 9445881521099733975230)) (node (node (lf 32437673631771) (lf 9372080983420424912926) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124059) (lf 78074720927756) (lf 4094124059) (lf 4094124059)) (node (lf 15504023779) (lf 999920069864292432) (lf 15504023779) (lf 15504023779)) (lf 3211553)) (node (node (lf 303139) (lf 8412553066105004310580) (lf 303139) (lf 303139)) (node (lf 17114325179) (lf 8781641047976964751372) (lf 17114325179) (lf 17114325179)) (lf 138554371768492) (lf 3309933))) (node (node (node (lf 4630618117) (lf 1135006071808557108) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350157) (lf 655411) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449731143) (lf 130855172161606) (lf 7449731143) (lf 7449731143)) (lf 8255266875)) (node (node (lf 774704907479523460) (lf 8486285986010308657180) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93091568025198314593337380) (lf 1062971565836959838) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255168603) (lf 7305793455477668479024) (lf 8255168603) (lf 8255168603)) (lf 8658067521)) (node (node (lf 6241361947) (lf 9297996775047603634216) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311931) (lf 9395896332) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008066820260004) (lf 9445804944504986124382) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3391797)) (node (node (lf 99517413531813) (lf 9371954901322555981888) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197728433) (lf 6936669404126758780942) (lf 141300197728433) (lf 141300197728433)) (lf 8657952849) (lf 3416479))) (node (node (node (lf 4764852231) (lf 1117002668415320136) (lf 4764852231) (lf 4764852231)) (node (lf 4228243471) (lf 882803943590625306) (lf 4228243471) (lf 4228243471)) (node (lf 14832804051) (lf 140753461313646) (lf 14832804051) (lf 14832804051)) (lf 141304224768189)) (node (node (lf 97316511015049) (lf 7379562406379015110684) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515687) (lf 9445363544462503018504) (lf 1515687) (lf 1515687)) (node (lf 69825498701855) (lf 8707755018878469062716) (lf 69825498701855) (lf 69825498701855)) (lf 1157564759124213952)) (node (node (lf 120958896808076) (lf 9298275998224501112872) (lf 120958896808076) (lf 120958896808076)) (node (lf 95507501207548606221221916) (lf 8781388846397831544844) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 6913040457) (lf 3293509)) (node (node (lf 11745435815) (lf 9372063005305799114848) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 8707754993589701623822) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2056437) (lf 783712106733486108))) (node (node (node (lf 9740205152082650513412) (lf 1135033559599251558) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3288719405) (lf 891809487940640816) (lf 3288719405) (lf 3288719405)) (node (lf 122609976631495) (lf 7305703376888051138596) (lf 122609976631495) (lf 122609976631495)) (lf 9445872510601273245884)) (node (node (lf 10268893319) (lf 9150611967044938924060) (lf 10268893319) (lf 10268893319)) (node (lf 8120639541) (lf 8117360100739585015816) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329693) (lf 8781650085962545086532) (lf 70925010329693) (lf 70925010329693)) (lf 3195149)) (node (node (lf 999903581552459926) (lf 9150539918246993887276) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808194401632412) (lf 8707745985290935238668) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 598057) (lf 3408215)) (node (node (lf 97318121824421) (lf 74772159815688) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646665) (lf 107763145932836) (lf 1646665) (lf 1646665)) (lf 8121131093) (lf 1008893187614048286)))) (node (node (node (node (lf 1106053) (lf 900814493138354220) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 846754799298174990) (lf 1417261) (lf 1417261)) (node (lf 1810629) (lf 129754989428796) (lf 1810629) (lf 1810629)) (lf 2040055)) (node (node (lf 7379454317793767399556) (lf 6641602571436743295004) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 864788446912512144) (lf 120954265763920) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16711950489) (lf 999889283538616356) (lf 16711950489) (lf 16711950489)) (lf 70927023841401)) (node (node (lf 10404369013426366930962) (lf 9150359772062875484200) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 105016045559963) (lf 7231763265011608305676) (lf 105016045559963) (lf 105016045559963)) (node (lf 6778806341) (lf 1062971565098647632) (lf 6778806341) (lf 6778806341)) (lf 3195173)) (node (node (lf 1017911383462019235) (lf 8412616116499787612212) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 9371810785588751483038) (lf 9445732841830971326476) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8523735087) (lf 3359091))) (node (node (node (lf 13221568645) (lf 1008908580776837178) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723149) (lf 14764703795) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449731087) (lf 15838576720) (lf 7449731087) (lf 7449731087)) (lf 139654890217658)) (node (node (lf 1216014783430770703) (lf 6862999529118679597084) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702859460773) (lf 1112519965682810988) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057749) (lf 8707746005082144538672) (lf 68725987057749) (lf 68725987057749)) (lf 8657838145)) (node (node (lf 4093878285) (lf 8486403086197690269736) (lf 4093878285) (lf 4093878285)) (node (lf 33539064438813) (lf 6493947545257412608012) (lf 33539064438813) (lf 33539064438813)) (lf 1892455) (lf 3391803)) (node (node (lf 125905424130181) (lf 9150539933640156676168) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231151800) (lf 8117306060842591354894) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1056849) (lf 3383707))) (node (node (node (lf 9597689991) (lf 1135023663994601556) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221927) (lf 999883785980239898) (lf 131403519221927) (lf 131403519221927)) (node (lf 1098999269653364932) (lf 8707709964190497603610) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304224719037)) (node (node (lf 96766755192972) (lf 8265042150715703230492) (lf 96766755192972) (lf 96766755192972)) (node (lf 1466535) (lf 8117206978352254140424) (lf 1466535) (lf 1466535)) (node (lf 105785658228184424664186910) (lf 8117459212916736180292) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3227907)) (node (node (lf 2080563215) (lf 6862999537914772619308) (lf 2080563215) (lf 2080563215)) (node (lf 106115557187741) (lf 8117360102938608271372) (lf 106115557187741) (lf 106115557187741)) (lf 843817) (lf 3227975)) (node (node (lf 11745419399) (lf 135798813253640) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276696404100) (lf 8707854072781503954958) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 2023651) (lf 900805697045331996))) (node (node (node (lf 92918464454791) (lf 6862999526919656341528) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288703017) (lf 990895278289027123) (lf 3288703017) (lf 3288703017)) (node (lf 16711868629) (lf 7231970443788607258660) (lf 16711868629) (lf 16711868629)) (lf 115457138711704186634616894)) (node (node (lf 10671546503) (lf 9372062967922403770396) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 882780299124572168) (lf 12953526453) (lf 12953526453)) (node (lf 8657838175) (lf 999907975236288582) (lf 8657838175) (lf 8657838175)) (lf 3326221)) (node (node (lf 6509813789) (lf 9372062976718496792620) (lf 6509813789) (lf 6509813789)) (node (lf 4362592303) (lf 8117459182130410602508) (lf 4362592303) (lf 4362592303)) (lf 893035) (lf 3277149)) (node (node (lf 97318121808009) (lf 1152996279987888136) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436416071) (lf 129753378816036) (lf 5436416071) (lf 5436416071)) (lf 7852564565) (lf 774711504548495400)))) (node (node (node (node (lf 1335431) (lf 1026915282704957484) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 12013748250) (lf 7315267629) (lf 7315267629)) (node (lf 1810573) (lf 120959433146436) (lf 1810573) (lf 1810573)) (lf 13872528070710259515448)) (node (node (lf 147337511141389) (lf 8264916049926136627228) (lf 147337511141389) (lf 147337511141389)) (node (lf 483379) (lf 130849266335795) (lf 483379) (lf 483379)) (node (lf 1117015867253227672) (lf 8191345250811324891172) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 8658083961)) (node (node (lf 837756402579759250) (lf 7379481348182792060968) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126004373065261234) (lf 8707502790911056789516) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6778560549) (lf 1153051255569743952) (lf 6778560549) (lf 6778560549)) (lf 3457321)) (node (node (lf 88255274378863047984037892) (lf 9298059835337991585850) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8657575997) (lf 96766553096206) (lf 8657575997) (lf 8657575997)) (lf 17047609518) (lf 3408249))) (node (node (node (lf 882795696314450053) (lf 1008911879311720512) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103915728511117) (lf 15839158380) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430150867) (lf 129757136912476) (lf 14430150867) (lf 14430150867)) (lf 70926889361469)) (node (node (lf 96217938911367) (lf 9150395794262824747036) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098979476296319140) (lf 6493884492663606050824) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839366271999406669852) (lf 8191246178216592326704) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358969569)) (node (node (lf 103914386186381) (lf 8486457129393218813992) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 8707556834106585333772) (lf 35738221977629) (lf 35738221977629)) (lf 131407143526567) (lf 3309885)) (node (node (lf 8412526040113757855906) (lf 9150611991234194735176) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 565315) (lf 7305793436785970806798) (lf 565315) (lf 565315)) (lf 1007733) (lf 702645114417414168))) (node (node (node (lf 10134610055) (lf 1144031962760986710) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 846766893926080548) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 891797393983979546) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 139104664527069)) (node (node (lf 10403111059) (lf 9298059818845317169180) (lf 10403111059) (lf 10403111059)) (node (lf 2023615) (lf 9127460872) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 990899676335702084) (lf 140202699579551) (lf 140202699579551)) (lf 3383707)) (node (node (lf 122606218076311) (lf 9150422824656682041388) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100906021021) (lf 7231970430594467725324) (lf 139100906021021) (lf 139100906021021)) (lf 991333) (lf 3342667)) (node (node (lf 1384489) (lf 140754065293363) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 8781713106670514438158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056403) (lf 1026906486611935260))) (node (node (node (lf 92919001325701) (lf 6346436651858344083484) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318524526737) (lf 107760126132292) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101255833) (lf 882795692287361060) (lf 15101255833) (lf 15101255833)) (lf 141304358887647)) (node (node (lf 1253401) (lf 9150341752166807830558) (lf 1253401) (lf 1253401)) (node (lf 12953526441) (lf 8781532959386884407304) (lf 12953526441) (lf 12953526441)) (node (lf 8657838161) (lf 8707854103567829532742) (lf 8657838161) (lf 8657838161)) (lf 3260687)) (node (node (lf 6509797401) (lf 9150485876150976970798) (lf 6509797401) (lf 6509797401)) (node (lf 8523341883) (lf 9445624755439914237964) (lf 8523341883) (lf 8523341883)) (lf 1941613) (lf 3277151)) (node (node (lf 828759099802173604) (lf 891811141905858572) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 44535120437257) (lf 108863462883376) (lf 44535120437257) (lf 44535120437257)) (lf 16712114405) (lf 900812294115098664))))) (node (node (node (node (node (lf 155655) (lf 1035920282936459304) (lf 155655) (lf 155655)) (node (lf 3959808045) (lf 1071955127001006092) (lf 3959808045) (lf 3959808045)) (node (lf 13490512009) (lf 130853695766576) (lf 13490512009) (lf 13490512009)) (lf 16980549813)) (node (node (lf 110512261177481) (lf 7822176177757792567324) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318390276241) (lf 1153029268759904324) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711950549) (lf 9445615761434799013924) (lf 16711950549) (lf 16711950549)) (lf 140203773386943)) (node (node (lf 12416393353) (lf 8264979101420431556638) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 8707854069482969071624) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668572) (lf 9445732873716808532038) (lf 140752589668572) (lf 140752589668572)) (lf 3277083)) (node (node (lf 10625756967207314882584) (lf 7379535397975390371892) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 17114341567) (lf 1152998479011381260) (lf 17114341567) (lf 17114341567)) (lf 16980484325) (lf 3178861))) (node (node (node (lf 2483101701) (lf 864790094165835828) (lf 2483101701) (lf 2483101701)) (node (lf 7315365933) (lf 16577429564) (lf 7315365933) (lf 7315365933)) (node (lf 7449747535) (lf 13288210502) (lf 7449747535) (lf 7449747535)) (lf 8523849851)) (node (node (lf 10537246853) (lf 6641611578635998052380) (lf 10537246853) (lf 10537246853)) (node (lf 1466531) (lf 1153042459476590643) (lf 1466531) (lf 1466531)) (node (lf 8255152219) (lf 9445732855025110859812) (lf 8255152219) (lf 8255152219)) (lf 70926889590881)) (node (node (lf 1286173) (lf 7379535391378320605224) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 96766418878476) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307497435301) (lf 8781713149551467921500) (lf 130307497435301) (lf 130307497435301)) (lf 3408175)) (node (node (lf 125905424130211) (lf 8412724209487914467392) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197744817) (lf 120955809267726) (lf 141300197744817) (lf 141300197744817)) (lf 1056879) (lf 3219847))) (node (node (node (lf 4764803079) (lf 1008916277358231624) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 738675004706947098) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 140752387571806) (lf 51132995625029) (lf 51132995625029)) (lf 114852565098911132447113276)) (node (node (lf 95668115988614) (lf 8486340029205837201436) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123072213014) (lf 8190984947447971807240) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1826911) (lf 7305793462074738245692) (lf 1826911) (lf 1826911)) (lf 141303956119745)) (node (node (lf 120958896808090) (lf 9150611973642008690728) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723570810925) (lf 738667310071709708) (lf 68723570810925) (lf 68723570810925)) (lf 1108016365720617126) (lf 3195205)) (node (node (lf 1368103) (lf 9372062998708729348180) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266882) (lf 8781532962685419290638) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 679987) (lf 711654512695427100))) (node (node (node (lf 1122313) (lf 1144037460319125600) (lf 1122313) (lf 1122313)) (node (lf 1071961176731410574) (lf 1071946878650048548) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967038151) (lf 8707854079378573721626) (lf 14967038151) (lf 14967038151)) (lf 9445872513900345000124)) (node (node (lf 5838675991) (lf 9150593952646429409308) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 8117306057544056471560) (lf 1515577) (lf 1515577)) (node (lf 139652943757470) (lf 8707854102468317904964) (lf 139652943757470) (lf 139652943757470)) (lf 3260681)) (node (node (lf 122608365592719) (lf 9371810775139363586092) (lf 122608365592719) (lf 122608365592719)) (node (lf 7084401006900703232156) (lf 882782498147827724) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 6778593321) (lf 3342673)) (node (node (lf 3288670217) (lf 846751500763291656) (lf 3288670217) (lf 3288670217)) (node (lf 126457260597382) (lf 129752707727386) (lf 126457260597382) (lf 126457260597382)) (lf 9224480056518695862450) (lf 810734804009386014)))) (node (node (node (node (lf 548883) (lf 783720902826508332) (lf 548883) (lf 548883)) (node (lf 1342130966965370924) (lf 12013649934) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876623) (lf 12617121852) (lf 876623) (lf 876623)) (lf 991351)) (node (node (lf 7379454313395251101828) (lf 9150341751067296202780) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 864788446912544936) (lf 1071965570347876403) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711852185) (lf 8707755005684329529380) (lf 16711852185) (lf 16711852185)) (lf 9445881518900173848766)) (node (node (lf 10404224882845128286226) (lf 6862963506918730334248) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228341787) (lf 6051171644292049518604) (lf 4228341787) (lf 4228341787)) (node (lf 15504007331) (lf 1062970465587003472) (lf 15504007331) (lf 15504007331)) (lf 3277089)) (node (node (lf 811043) (lf 9150422829054728552500) (lf 811043) (lf 811043)) (node (lf 12819226783) (lf 9445723834631716569100) (lf 12819226783) (lf 12819226783)) (lf 1957999) (lf 3342701))) (node (node (node (lf 4630814725) (lf 864793392700719162) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 1466448) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 140750776959046) (lf 5302181903) (lf 5302181903)) (lf 17114833147)) (node (node (lf 1171471) (lf 9150368772665060474908) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136882) (lf 1071978764487606323) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376087579) (lf 882802289357127728) (lf 6376087579) (lf 6376087579)) (lf 70926889394241)) (node (node (lf 33537051025421) (lf 7822320299542938452008) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504365) (lf 120955675049996) (lf 33539064504365) (lf 33539064504365)) (lf 1062975421309026468) (lf 3408183)) (node (node (lf 95119098552453) (lf 9298276011418640646208) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197695665) (lf 7231862345302922264590) (lf 141300197695665) (lf 141300197695665)) (lf 1056877) (lf 3441021))) (node (node (node (lf 4764917767) (lf 1135017066924834888) (lf 4764917767) (lf 4764917767)) (node (lf 7449468943) (lf 891797393312735258) (lf 7449468943) (lf 7449468943)) (node (lf 14295916741) (lf 738675006653104154) (lf 14295916741) (lf 14295916741)) (lf 139105067180221)) (node (node (lf 97316510998665) (lf 8265006121918684200988) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515671) (lf 78074452492296) (lf 1515671) (lf 1515671)) (node (lf 69825364418591) (lf 8707854098070271393852) (lf 69825364418591) (lf 69825364418591)) (lf 1157564758855778496)) (node (node (lf 1302559) (lf 9372062974519473537064) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 9445471633052583362572) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6913040425) (lf 3342661)) (node (node (lf 15503532199) (lf 9150621013826612281444) (lf 15503532199) (lf 15503532199)) (node (lf 15369576645) (lf 8781541969884674048014) (lf 15369576645) (lf 15369576645)) (lf 2007267) (lf 810733704497758236))) (node (node (node (lf 9740205152083657170950) (lf 1135043455203901560) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 3288719401) (lf 96762392371248) (lf 3288719401) (lf 3288719401)) (node (lf 118211661586583) (lf 792723699739787300) (lf 118211661586583) (lf 118211661586583)) (lf 2089087)) (node (node (lf 14429659287) (lf 9150620974244193681436) (lf 14429659287) (lf 14429659287)) (node (lf 8120705081) (lf 7231970428395444469768) (lf 8120705081) (lf 8120705081)) (node (lf 6510338141) (lf 9445732872617296904260) (lf 6510338141) (lf 6510338141)) (lf 3244301)) (node (node (lf 999903581552459918) (lf 9371954890327439704108) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9298010295745849426076) (lf 8781532961585907662860) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8120770601) (lf 3424599)) (node (node (lf 92919941079177) (lf 999873890375589896) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 11006509092) (lf 44535120453701) (lf 44535120453701)) (lf 8121131061) (lf 1116979578671136798)))) (node (node (node (node (lf 1204357) (lf 954857688666898476) (lf 1204357) (lf 1204357)) (node (lf 3288703013) (lf 78070694699022) (lf 3288703013) (lf 3288703013)) (node (lf 1941701) (lf 130854501072956) (lf 1941701) (lf 1941701)) (lf 2089207)) (node (node (lf 1155085) (lf 6862963500321660567580) (lf 1155085) (lf 1155085)) (node (lf 864788446778294416) (lf 122052099571763) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 16711753881) (lf 1062939679261327396) (lf 16711753881) (lf 16711753881)) (lf 8658083965)) (node (node (lf 87421711769747) (lf 9297933724652820332584) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001528627387) (lf 7305550241306580729868) (lf 138001528627387) (lf 138001528627387)) (node (lf 7315693637) (lf 1071978764487606352) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 1351717) (lf 9298059832039456702516) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 8781713105571002810380) (lf 1581121) (lf 1581121)) (lf 140203773452463) (lf 3391859))) (node (node (node (lf 11074117765) (lf 1116994971833925690) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 14765416540) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465225) (lf 15972810832) (lf 5436465225) (lf 5436465225)) (lf 2072701)) (node (node (lf 87420906365063) (lf 7084360458003596869660) (lf 87420906365063) (lf 87420906365063)) (node (lf 846777897163571364) (lf 1153052355081388083) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53332555767837) (lf 8781532981377116962864) (lf 53332555767837) (lf 53332555767837)) (lf 141304359002361)) (node (node (lf 6241361933) (lf 9150485872852442087464) (lf 6241361933) (lf 6241361933)) (node (lf 68723570860077) (lf 6936669403027247153164) (lf 68723570860077) (lf 68723570860077)) (lf 6913024071) (lf 3440955)) (node (node (lf 125906229502117) (lf 9298113886230101524552) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151792) (lf 8191093037137563779086) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1056817) (lf 3408255))) (node (node (node (lf 10134560903) (lf 1144030863249358932) (lf 10134560903) (lf 10134560903)) (node (lf 105015240155279) (lf 1112511164086730778) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 8781496940485470027802) (lf 1761367) (lf 1761367)) (lf 141304224653533)) (node (node (lf 96766755176584) (lf 8412616103305648078876) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466519) (lf 90169080578056) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 8191246189211708604484) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3252619)) (node (node (lf 6375596047) (lf 7084360466799689891884) (lf 6375596047) (lf 6375596047)) (node (lf 139101174472891) (lf 8191147079233580695564) (lf 139101174472891) (lf 139101174472891)) (lf 8121016393) (lf 3342663)) (node (node (lf 15503581351) (lf 135802974158899) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 8781641049076476379150) (lf 1630279) (lf 1630279)) (lf 2023635) (lf 954848892573876252))) (node (node (node (lf 92919001325703) (lf 7895918118056491204636) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362477613) (lf 1071960072789655603) (lf 4362477613) (lf 4362477613)) (node (lf 14430150809) (lf 7305757420083579682852) (lf 14430150809) (lf 14430150809)) (lf 141304358985967)) (node (node (lf 14429708439) (lf 9372080982320913285148) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 8117450172732132589576) (lf 12416622761) (lf 12416622761)) (node (lf 70925010313297) (lf 1062958370958999622) (lf 70925010313297) (lf 70925010313297)) (lf 3162383)) (node (node (lf 4362330137) (lf 9372080991117006307372) (lf 4362330137) (lf 4362330137)) (node (lf 8523358271) (lf 8191246158425383026700) (lf 8523358271) (lf 8523358271)) (lf 909419) (lf 3342685)) (node (node (lf 101716168319113) (lf 12013633548) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120453641) (lf 130852890460196) (lf 44535120453641) (lf 44535120453641)) (lf 7852564533) (lf 783718703803252776)))) (node (node (node (node (lf 1335443) (lf 1116987275252531244) (lf 1335443) (lf 1335443)) (node (lf 4094009381) (lf 16577151002) (lf 4094009381) (lf 4094009381)) (node (lf 1941645) (lf 122058944790596) (lf 1941645) (lf 1941645)) (lf 17249018101)) (node (node (lf 1206988891270258692) (lf 8486276978811053899804) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 417827) (lf 135805658841168) (lf 417827) (lf 417827)) (node (lf 1117010369560772760) (lf 8707854084876131860516) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023808577)) (node (node (lf 86871888846994) (lf 7822203205952626606120) (lf 86871888846994) (lf 86871888846994)) (node (lf 9224227824150620029082) (lf 8781289767206029213708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162274341) (lf 1153052355081388112) (lf 59930162274341) (lf 59930162274341)) (lf 3162411)) (node (node (lf 88255274414891845003001860) (lf 9150539925943575281722) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362543153) (lf 103363622961166) (lf 4362543153) (lf 4362543153)) (lf 139654017630382) (lf 3424633))) (node (node (node (lf 1105927) (lf 1026926277821235264) (lf 1105927) (lf 1105927)) (node (lf 130304812916909) (lf 16577822828) (lf 130304812916909) (lf 130304812916909)) (node (lf 14295916691) (lf 130856648556636) (lf 14295916691) (lf 14295916691)) (lf 68726792364093)) (node (node (lf 783713206245908614) (lf 9297969746852769595420) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 466995) (lf 6936606350433440595976) (lf 466995) (lf 466995)) (node (lf 12839492374438441861148) (lf 990888681219424304) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358969537)) (node (node (lf 121506572230797) (lf 9150539916047970631720) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311925) (lf 8781343810401557757964) (lf 68723839311925) (lf 68723839311925)) (lf 131407143297191) (lf 3350935)) (node (node (lf 8412490009117514285188) (lf 9150620998433449492552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 882783597659455502) (lf 581699) (lf 581699)) (lf 958547) (lf 810731505474502680))) (node (node (node (lf 11208351879) (lf 1026943870007279712) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 90165322604580) (lf 131404458745999) (lf 131404458745999)) (node (lf 103367511432038389123694614) (lf 990876586591518746) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 139104664527037)) (node (node (lf 14161207443) (lf 9150539909450900865052) (lf 14161207443) (lf 14161207443)) (node (lf 1368215) (lf 120955406614536) (lf 1368215) (lf 1368215)) (node (lf 139653010940118) (lf 999906875724660804) (lf 139653010940118) (lf 139653010940118)) (lf 3424519)) (node (node (lf 105014032031887) (lf 9297996777246626889772) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 7305757406889440149516) (lf 106115557138605) (lf 106115557138605)) (lf 827465) (lf 3178833)) (node (node (lf 2751782921) (lf 806221308240166920) (lf 2751782921) (lf 2751782921)) (node (lf 127008023060679) (lf 9445795893325266255886) (lf 127008023060679) (lf 127008023060679)) (lf 2056371) (lf 1035913685866692636))) (node (node (node (lf 110511187370117) (lf 6420223628153316507676) (lf 110511187370117) (lf 110511187370117)) (node (lf 106114751783081) (lf 999906875724562483) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868617) (lf 8117450188125295378468) (lf 16711868617) (lf 16711868617)) (lf 141304358887615)) (node (node (lf 1677910025) (lf 8264916051025648255006) (lf 1677910025) (lf 1677910025)) (node (lf 12953526425) (lf 9445615746041636225032) (lf 12953526425) (lf 12953526425)) (node (lf 15101321437) (lf 8781641079862801956934) (lf 15101321437) (lf 15101321437)) (lf 3326223)) (node (node (lf 6510092317) (lf 9150539919346505515054) (lf 6510092317) (lf 6510092317)) (node (lf 8523341871) (lf 990868890010124300) (lf 8523341871) (lf 8523341871)) (lf 8389501029) (lf 3318163)) (node (node (lf 792726454291169416) (lf 98415686582284) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4899512329) (lf 11811815472) (lf 4899512329) (lf 4899512329)) (lf 16712114389) (lf 954855489643642920))))))
set_option maxRecDepth 524288 in
private def p23671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34c633e86cc9a0b14e41ed47b5806607d404547ad804a02623d5c04101611e9e12d80c48f4b010412780b28f430104059479980c2031a3c1c633071a0c720f8c1f103f20b923bfc06101811de6059800904191d6e1248d408eb301546b046758c3634c21e4c3bd07910f361de83cc878f0ef41e343cb877a0f2a22fc61308bd116630984588c3b183c30e445b8c26116a308c6110ce919ce308867287bb0efc1ee43db877e0f6a156c29b05590ac614d82b087b30efc1ec4743854a378a39fcd890846341239cc7430e710b1e3d082c68dab1e8436a471b8e7e1c6a37fc73f0dfd104e3d384128eab1eb43d547358f5a1cd2029c7b500a5142e3bf850a8e7b1dfc39e40138f32004a398c7990ea91b6e3d286da8da71e9436946df8f4a1de2285c7830a15104e3ad84128db71d6420942c78e620b1a029c6db00a51b5636f805280271b5400946d38da6004a6a0c42f1a810dfe1bf8dbc9ac718646cb42678c2e099a6aec6191ac5081630c82048f230ffc6ae4323854a0c8a348c6170d211a2e30b868a8d1f185c34740e38552038a2a2c6190a89150630c85408a8718642a145478c32151a0cac2a7032911ce30d84728bb317646e8477d8f221df2708c4070119383e3a386e280e30ef40384e0d84a619a2705c25305c9382612d859a80e308a40384e0580ae3812703c2290135381602c82e49c0708a404f46e98e7e1ba204ac7610dda0262049c093002a02523cbc63f097d1cbe0238dcc8b93140c36741c5858e17243cb872e837b071400c81bc9c03017c12e80c29bd7056c1724d899bd610ac2168d168dcf04d4373470f903e15ac3fa47058f4e1c1236bc6d70e1d1dce0c58d890ee537f60b08dfc966f380459b812d16c13806094813718a537fe37186ed8f4e1bb23bac7750f221d2a6fec11f1be7006c0604703804a1c0a38fcdf30e3d37ee33f825f0b390c7e152838b063d2cee09a812b02722cea6fcc12b0272317a6fbc01d037d2ce609a813916fd1b9e0958b388daf1e443734071805a145c36b406f80e200040374df58d9a1b2418083b09be71e943a2476f8f421dba18ec2a50639376e33e8dda9be3015401880c9011d37be3b387118e7e1c426f6c39b031137ae6828cf9086233d2682c427084a34126f4c68709c5379e2e785db0cd5379633e859c9bc718c418e4de189da12fa6efcd5f0f0d1cee3c8873a8deb1cfc37a4ddd8f221c3a6edc50309c5376602a80d69baf19f428084e29bab009404d4dd38c36185c26f4dd185aa178c2a1470381321bac37687a50f4e1c0c3718111000e01b2692c4fd1a49373e229862109393736012806c8e0f1e44383465588ce137a326c64d0caa179a6e5c05b080a0f9a6e4c2a9054e00826e3c6230da11cae3bf872a9b8b1d9c3bb8439081a12f26d0c02d1b411e363bf878c9b8700ec1ea4d7b8c2e0e346bd468d8c2e1a326e0c03508120f526dfc305040536f631386110d2e165433942bb85460be415d4dbb831a34ea3aec75d082536e63a387609b6f00b46dac09b1b6710e46d8c6f50e7e1d9a6d7c387076536b603686e58f321b92189c29d021a0c4a6d5c29d062536a616782cb02d11ece3da87b29b4f367c04d47478f4e1d1a6d2c6eb0131368e69e86ea9b4302641e48d9f8dea1cfc3a74d9d8eaa1e6437d4d9b8ef21e943af4d99885e013404e8d3f01611d063a087430f611cce3da87329b2f073c2a24d958706073413f82609af318546bc4d9388ce13826c8c44d0bcd363e30a83051af136361c8859a9b170b6416582028c4b185418286249afb18543124be18c0e0af2157c29b055d1a2630b862f0d111da63d687688f470a8c1b182f50c0e0aea3cfc6191af91e4e3d0879e8e3b1c743c987a285b70a8c17a82ba82df04a45f0416b82d60b6c0b74d898f4e1c326c3c6070ccd3616286852a9b070a8c15d4d818c2a17f46be82cd0c491e5630a860105f6189236ec6dd0f2a17226bfc66d0e0135f628685448e5b1eb43964d7b8c661a326bcc5fb0c4935de2ef82e49aeb182c15e476b87de27aa15cc2a305710af615182bc8cdb1ed43b542678c5e1a2a132c26505b2099a334c19103b50ade15182b68a6719b42e6866886430a94318832086370a9418d452f8c32074c2878542877714bc2e78532876f0eec16583b69ae726b435989cc9ae30b2c16c82009adf18242954d6d8606080a6b5c3af074e0b923c2c46707c91b6636c87849ad31e243a4c7990e911176309845c9acf094416387290f421cc26b2c2a901e234da102c1cf0a8d07fe0ff82cd0409358e0eb850d0a85358606080c3011e023407b838f060634da6a5c3f91a95357e3d2871e9abb0ef428b802907951b5e04d86ef0dae1d241e54d5b85ea0ed26acc6f11aaf1e443ba4d55877a147c1e54d53877a147c01783ca9aa314640f2819c9a9f009c0f2806c8e4b1b643924d4d8e9a1c663bf87188e431e9c3904d3b805634ec04d4d4b808e01b2125c577049608326a4c02f03c214740ce4d4788b217243b687978f5a1e5a3a8c7a50ea11c5638a87a70dc535160fa808e9a871c7c3d286ea9a83013405946b9872618bc35c4d3f8dd61bde3d286f69a7b1e943814d3b833a34e637787178f321c5a35cc61709b61ae43464d378c32073c1724d35834e06d40104d338a9215844a44d3188e603bc25140a181420532697c06307d5) (q (ReplayFast.packedGroup 6 0x30cc2138c449cff0bb430e406380c639fa7b6c2df04053dae0418303021119d633a84989ed3011c1f9806a9ecf147418849a78aba269a7b2c3ed06213d8e1c2816d059e0ed249bc1291e25197632e89370b6a30d27b0c06107c93d7e17f83b49ebb0ff421c4e8b802a3a2a7adc085126539ee0918e7b023d3d6637787491c5b00bc7164f37803e07024afc42f07b1256e214843892af08bc04f49378cba194c62543418bda187219ec341068a0cd44c24331867a0cac44a832711310cae19e832b0662255a49acf37126e154449a495580823874036433d912e255419e895a92b33d644b28959064e257a7accf5912b60ccc4ab4f59865a0cfc4aa4f5781da03a40104f559b7210e27a9c3fd005201aa7a8c02d01353d3e21480b29e9b0fec20089e89e9715ac4024af59e5e334c57a4f498cb613127a3c12709893d161fd83ca862300b41884f4381e600827a0c60d05793cfe07880209e7b189c78086450eaa1eda79dc4290169334e1ff83f919a53cbe1fd83f508022bca4cec34906622672499cf2f12653ce639987a89e6f15ac2aa89be9e6b154c2b4856d1291369e0168da707913cce30c86170b313cc6020806c9e5f15a42b6855f128d3cb67028090926724cc2b0856b137924ce49b855d12653cae23983df09453ca60a784e0822304c42548110897b356425e4f2788d634da23ac47507c93c9602683da84c70e3c1314f1b8dda1bdc78d80989e4700b47774f21860608021ecc04d07b13c7e01a84050eb13c761f7878e9e3700040584f198aea084278bc04707b13c560988f13805a0262788c4070122120c1f24f0f83ae150a0e8c0211b9207441724f0d802a00740e14f0b87de10e2784c62b1b553c1e2f984bb0c893c161b083b49e0701840614f018c4e19ca77fc05b07ca11f40464efd86ca0aea18fc119063d152e77e8937126a152c4994efd9dfa15942ac89ba9dfb26fc2a789bc9df718bc3464de1894a378277cc02b0466026a2fac0010131025609b80950f1d112e0238029077a1b8c3a9876100d60f6421c80ff09e605f404c8da10dde112c3a485f507953bde02e8d6a8a0314047114ef59de23bce6d8878e9de30094777c1370131387670e86e08027004c3774d3f9a7e1e92776c6ff0ecd3bae3af86f70f551e3e27c84388e371c6c3c74ee98dd21d9a76ecedd07b52fae1108bea9d13108c7444ee783ca3b961108d3a9dc71d0c0924ee18de61bac38c875107b615542a4819c9c9f108c0128e4f1dc11cc639887629dc3011c37187531dc13a260238e8901313b861ed8edf8aaa1cba76ec54f1a953556017871f1aa93b6e0c6802f0a3a35246a6cd4d07953b6600d80909daf033c7134ed5831a067238ac1e50e293b4e1e5874d0e9e1c64374819d001201b2768c0cb1c4d3b3e1238e9c8e2b009c28c8e710e2a0672766cd4d03393b2e1bc8d669cbb0774148442d885a3972764c6e900d93b1e7058ec582ca0302761c50d0bcd3b06026842f01613afe3a387909d7b13bc0c44ebb89a6115c1f24eb98aea0832739c1231ce6047a3acc05b07ce1d641f24eb780b6101c3c247758eea38d275ac24f1a813ace233854307d50e36319838d0d15061e1cb81868daf1b5c0c246fd82ae13bc37e47a781961e9a758c6e10ea23412757ce351cfa1bfc3bb419583a6143c0ca4ead820e04141724eab88621b6a705c0c11c16030a754c4430bcd3a9e12e825f05c93a9602a80cd0f693a8e0b2816705c9382e1c78e0a9d4300cc02a80cd1a8938d62778e349d3f1b8c37687ac9d3b053c0634e9b8dde1d243c84e998356008274bc1e500dd3a56165816c9d27054c25781109d2311ac1724e8f8aee08323b4c05d00be0b9222cc15f1bd5112e21d845908961da43b64e8d8a061a2a383c4a902a21c1c0884e8b803a0702744c0250dd61bbc3a886e507b615546a54e8782ae061237ece7d030a377437e4e858dee39f2741c033011a02440fa80d49d0315b469d4e7f80ca0b9273ec43302ae02c273dc38b063939e623084429cef01342178151025239d60588d3f013139ce1c587429ce307946a54e65808201aa188ce6501310c3e1878311038939be115809a9cdb06940104dbb83c236ea735c02d045639a628e8e67813639966cf83ca9c9f1bb404d4249805a09247278d409cc706ec0df85251b0539861ed82470a6a166a6cbc2210aee06346cb475d843615dc6ea86f50eb9397e2b1888e9cbb15dc2094e5b8f3e166a72cc4630885395e1ff8e0e9cab007c0df4e5387b636746a04e519baa37fc6e64e4f8df21bb4726c21b0135392e0048d3a9c1f00940f28e2d1c1e3732724c3890e85391e6ff8dd49c8b0fc472147798de61bac39286f70ef1092e6a1824a9c8714741e54e4184b2167271fcd5f1c7b1bac04f4e3b8da21b3c31786909c731adc33347a5886a1e92682c42d1a0938de25481149c6b129425e4e338dea0262718c7510e8938be23580fa9c5b14741ff83ca9c571d441ed4e29880e023a302c6050ccd389e01b823901593896392820c9c4719f426f4e2185ca387e07880f50041387637b80b08e0f1c1c37e80b09c37182422a4e19831a083270bc2470165385602d80209c2711dc1f24de38aea104a6e8ce05011536f62af856100d9365e127820c9b1312a408947bb8e721eea294c411097d148e29185290bcd35862fe850d0a59) (ReplayFast.packedGroup 6 0x3d7477a84fd154d27d62d689f4917704dc51a488185420a74016812901321bac69e8e9d021d18c6148829305fa080218fc29b0b1a106c3188fc7018e291c18f88bb0ac222024f1ca1703ba080417b8305117a144c4f148bd8536163420d835d202622ec2ae88bc948f04d409b8a7493c7278c5238a5e93c70a7c14d802d13c6067c5288719025235363798098948f279452383fd02520c424f1c29f053600b40cf8d4d0e320ff43798fad13c5404e09b812914a5353614f829b1a9940466b5828e9a9b35340cf4e3f853a0a7c0168c0f153a15dc1098225026a38fa79fc05503e2020479f500f805a303c54e8a93044a400409b8e3e8e470a7414f82130e461d241e583ed07e20f9c5444ab7953a16d455b4d43853a0a7c0168a77044a026c6a1820a942f106c50b4f1d8ec21bb47914db9879628666dc8fdc941b28ec5064a1794763c7450c8ecd142e2854016813b01321bb43b086f30e7a1c9414e829b07f608947f98da706a2103c25a8438a01b08941a84fff805a0264379873d053a0a6c1178fe706a2144c7dbc6370b1928660168a7514322cec7ff8aa29d9b0a7414f8ecc9e3b28ec14e829f1e3a16347db8ecd1419402614e829b052e0d5e1ab836310493ede32c900914322a9c59d85ad15453c7651d829d053e144c78e8fb71d9b01540668ecd018615dc12382130e4a1bcc7914fb7942e0fec79ac13706213c768048a190b522cec5514ecd96762902383c02f1d991a3e1128fb68d1304b4383433d8d121a3a195c33d06553c462118f1c9e0b016c7884e89804a3a2277fc4071dfd334e2008cd2926b3cd449a4e4f87f2393a722c2f51e09142e0178e4487830f042854f8f80663e3a792c42f1e4918461be86109e130df4784500b82ce0e440634fc786c63f1a7a0c2f91e813bf63038efca013106c5495007853a0a7c2bb82109cdf14740168e6ea00b360c0de500394e23f96116809b0de61cf47f250018aee3fca682c3f11a093ffe14e829f044a15dc7fec09b1a8608427fdc5a914a13fe66dc83ca9f231bcc2bb8f909fef14747f34ff58aee1c947f94fe7805a08bc7f3809a9fe70a7414f822504213fc652085a9181d3fae17a83b894773fac51a841b147608a4016829d053e026c37987251e3139be737822b1fcf1bcc38c8fe69fdf12942694d9b9b36135a7f6c3c51c693f961168fe49fd728b478ac3fb1c6f04dc78986ed1fd5368e0988f151b4638da7f5c7611f9d38de150829d1c6d004e150829f005a004c7894d8d9b1a16627e2c0331f893fa63758f229fcf0a7c14d802b034136861de8da09fcb0a7414d813507360d327a9c0471ea53f8e21183f71ef935160198d449fc33ab40484fdf805a3932708c05b1c211c5e38b87229fbb109427584389fb7158474f4fd1884a3f427ecc0411cf93b9e25284be8dbb063428e8ee68c8b1b743d486449d3700a41148e9b01353f5e0658fa09fab01847b74e5d848e3972425c3f70452393a29cc53910953a16742875e9fa710cc75d4eeb88523bac3c74ecd9d9a0f2a7e8c4f308713e660ab843309de12947cc4fcf88521e3a764cec90e9d3f361fc8d04967701540668fa08a5b14c420b852c87a70f4c295841b08a91a3e3478d7b070e0db259bc6290c8917c62f886290afe190a306cb3b166d0ab630682ba833306641564fcb8f26187269ccd391da93f266a18eb89f8f0bd430382b89cff17bc73f4fc583ea06fa7e1c3890b39083e1ff8310822b357c69e820f0416104400681149f831d543ce46118c56184274fc02500823a7c0364fbf85ee182c0d982bc9f7b15841884fbb870a0ed27dcc2fb1b0539862178e609f6f04bc186873b813e0d4439d86f08017002c0594daf86021afc6d74fb58bfa18927cccf9909a53ece18182e49f6304dc04e4faf80660acc0fb81ba8ca700ac737464b8ca6192a7d6c12901313eae2358fa98a7e0b92325c64b0bcd3e9e06b8f02856f0be415b4fa5809a34127d1c25b01963c0a099c4a90265387612d8f0280d738740354fa184b6030a7cfc01501593dfe0128f7e9bef00546fb4e71804e39c27cec05b07cd3e6e28685409f331e0437f80b09b2f1bcc3928d969f2f1d843768f929f2b00ac7c9c2210135359e1ba8d669d63176c3454d4b808e0fe47588d4a9f231c941084133861a04cc08a4ded827237b27c7c1ef032206ea7c6cd5901393e2e29285210bcd112e211844a9f1300d41ea4f8780c214ec1f34edd80521d843af87630e8e1d443728edd07953e1621783d89cc3013437b87511cc202ca7c1c1bf037a064c15a85e69f0304e427784a50f2d3dfe09a809e9e5300a41fe83c89d77129436f86f709de39f40ab803f1d750f663a886f7009a0f6405884571e51383e1ff80411c1d3df602383da886f10dc61b4f7b8b9e1152719c4bf1c661dda7bcc46d01c2110a7b7c4030f09305e6d18098948b01843c24437886e3dbc5998a45042a16c42da8c49189a08845fb8225182e19642c685130a4e308c1888137083630fa7bbc6590b193dd61d481f3052d3dbe2d88ecb883e3122522ca451eea2b8a25ec4bd013929162118c2d08522eac03084251ede103c012809b0de61bbc39286e50e921e141f6840318460f2c5208a450b7236f42b08009008601140378101041a3b2c1084f75884630b42128eb71edd3dce13881889ee316c42d18c369edf))) (q (ReplayFast.packedGroup 6 0x14c384870102b2040c0c241818cb2198453885bb154d01a60348a0c81eb181c6c140bd856606f205cc60b057102de2e685db0a6101a605b829900d202e450b829d053600b454e80bd1102091c7818291052607740f681b303e60c7c412838103020b9402e80be817b163431b80b7053201a405c8a170b8d02e612d8e091f4216741488293018a03d41c982fd1a6d02de14c8069016e285c01680bd0efe0d5c05c8291052602fc0ee81f303da0e8c02e831f05c902e61238069017a1dfc05c8299016e285c14e829f005a0d5c22f8297075a2adc2bb841b042622ec3928d4c88bf095c129877f05320a6c0ee827f036607cc18f88270fce0b940bb805d0f7e03a469a43578d7227c205ec0b9053201a405b8a17005a02f478182910526077417e83a3063e06042fe89f083030a640f682e501ea0d5a05ec0bd053201a405b80b91aba095c1298247029e144c50b818108be0a5c1d4833d117a0fac0ad841b149d117e0f988bd06af03c469a4181805a1c8c4f840b980d20ef42c68661017222ec009803f018102e62c68069030202e4149431f93aa276c6a589d683030a7414d8356817301a42c69009053202dc50b825304ae09fc05e845f03e60c7a05bc25b1c123e841488293018a03d417e83a31a6d01a605c818100d202dc338852510ea2204123828f018e005400e82db037522066a185a91c7d21d63388513016e01a40c08a1705021e6420d83c3148e403c79783108ce302dc0c08a170b1a18dc2e3c41b14ed02de0348181142e02dc2e3841b0a2600b41e183bd1176026400983110de60fb439286710f320a3c52983ad19a62492338c03f053a0a7c1238d5d04260f9c2bb8a528b8f02dc05c829d0b1a06f4330865906ca0d643ca88bb030723242b58882816f01a405c83bd05020a2c05b81b3018e00fc009812706e2198445d40b7877a1634330897880d3060405c8a17029e02ec034896f016e0a3c1cb81830a26171c09a8ff0830716340de8657151d02de0c080bb016e220405c81f303da21d40af815b117901a605d8181016e22040a780b9142e19c4289887502be056c453828f072e0eb420d802d077a290445d809900260c443788ddd124a01a40c1492593ea27b245ec29905ca276c2d489d8914f0a640f981ed051606cc43982e50cb2277243acffb14b119c605d80b90b1a298c2c686590cc202ec0c080b7110202e40f981ed0516363c18f839302be059c52c8a5114b6295428384fd0ce235ca18fc58d0cb2363c3308299012e0c7c19e83eb0a5e34dc6b2802102b606c445e814506cd0cf630d80f705c90c7e0a78299149e27746f54181877a096c0c080c7007e004c20d88ba8303096c2ce80b9142e053c18f8181051e0e5c19e85130b8e106c52345c7853a0a6c01683bd0132004c18886f30de21cf46ee818300d2279c112834c867b16340de86bb151d060612d859d072602dc704829903e60a2c69b8d6501d634d42c68181034a06c4010431f84b616741c980b71e66382450b841b063e0a3c1d483ad114e1a3428385c70bba17342ed858d1afa144c19e82df02b603dc2a290131eca0f9219ec29907860b9429f840b07a60424251431f8836096c2ce8393016e3ccc70480b903e6359445385c71a6a163205cca1701720c7c4f8833d0f321ae62d485fd13da079452f433d942e0c7c4f88a9d01721ae414783ad08360cf235cc0b9063e02dc4408a1713e22a7422f858d1ff60a2c7df88728bfb00b42d489ed1a962a2219ec02d067a026437986ed0e4a1d8451a8e9c88bf27c401686610cb20cf4533431f81720ef422f831f018e006c01f8013024e04a409a8a4a863f117c05c859d1c120a7414d83c3016e0e4c35c828f063e143429885cd0bfa182c18e898f0ad6249218fc29d0536163418f8fc7131a158449246b98726285c14e829b0516073c10082f706060c140c0858d0a26143420d852d148e1734188831d0ad2263a0c0c393053a0a6c3a186b9130a21d40c0898a88bf02e41de841b08be25e6063803f1176004a22fc41b017216747998e090726117c14783a9075a229c2e3868d0b1a17342ed852c914f053c14c816102ca3ea4527445f817216741c98e09142e0a2c0e78201059e0bdc22f816d0b8e21ce1b4811906e1171e32c8efa88bf09a451d858f05820b0c05c8e09039e21cc12887290ede285c10082f7029e106c2ce85c7058a0a7414d84c702c213744f18a4f13120f5c22f4873942e080418182f705160a7414d897b12f221cc4f1817b0232229a05cca17005a091c12d80b9153a27c455085131aba1c8e2bb85a90e452a86016858d0cc222ec533c0990de61c942d48e9c93e327c436e8a66953b00b454e49dd93b2276c2d689dc951f02ec14782f51f7529de14e829b005a403c52380990de61c9439e8a8f201a29da54eca5d044a04d404d8fff0de63fd45334a5d853a0a7c0168a7714ba15dc1108ffc92df053c150829d005a403c52380990de61bac37687251a7a1d84087896f151f109c54783fd1dea400453a4a8fa002279a525c11f1495298e0de8363051d294e547804713e125be4f88a9d154629641fe81611fba2aba19ec127202604dc0b08aa31526298c5538aa1067a141c11084fd0ce225ba527c2a1053a00b480980990dd61bb469e8761021e294c5288f11149d3a7652f8221200d28d621389f507fa) (q (ReplayFast.packedGroup 6 0x39be2118f0a83a307440ea82e497d708945f54e67844a303a72ecdeb1869395627b863d030138fe31e8de09c7b05741724e35847e3dda706cd250b3537ce2138bda94cf15dc5334deb805a05e2647cca51d6e323a633c12918cd334675b8cd09b773edc0c04da3885200b40b9806b1eb9367e27d86d280d705d40be806a9b233cc472e87a09ae7010479884291cba02ca6b4cfdd176d35966a18291052e0e0c6b58f5e9aab0e1c2ce4d4d826a303a692c2551a4929ae33e83ad14d5299e0168a669a930eb414b4d4790e60c8c1b44d4385460a9c0dd4d2584b20b92669c13715bd2fc609b8bf0949f0a8c5274cc59d462a3e03081ed0a7e38323d5c5031c4505e604d86ed0ec21bac37b8429151e1eac0bc895a828308dc0a08723023d33063a886ea982f0c3478c800d021d2f961d6828e97c311a4711417388521d843af87630dda1bdc37287ad0f5605cc7324b598a06364a580c0eb02111c7e38f8350853708dc14d436797c20d9a55bc237051d2abe30582ba954f016c1f44aa380c611c41f5406b808201aa550c6170b3d2a7602d808a952f0d640914a8f9baa37fc7324a898a26399a53bc6150c2e1b3a53ac2291ba929ce36886cd0c4619fc538c06314df0f947d583e694db018c3c24a6b8cb61b32533c4350ef3093c3bc809a88a7096433f859e822b0c3409781151c790f062298d90831f063c1e04a6389de3b9a530c30d0229297e1558f0c94bb14143644a5b88560ae20f3c1e71a950916122881c94b311643cc4a558252305c52a422b845614746dd44ab832600820e2c4ab038929560948e9294a70acc1844a518b623012527c2f505c91c1e28e870684c73c0c0eb8262949710c415c4a4988ae053c7f74a4787060eca520c1e51da928ee1e58d690b091dce2778f8102721dca224c449088e351a51acfd11981288e3a28790942f14fc1f54a158dc61d1c716434f86160d3a509c06108ce0faa508c6830c6927d600f81c293e327c44fa8bfe941b3ab4045497b9aaa25ea4fac5b313e230d210bc2171db527c62d889d893df038c2f0852a8e431c8475c49ed81ba00824f3c2a3054e07024f2c423084a32f24f1c4f91981172633e85c893bb00bc72149db8b5233124ecc5b91809275e2dc8b5893ab07dc0f782e4931f3f445ab498d8aea0ae24c5c66f0d95262607582e492f715d41118e1892f3007c0dd496f84be1e62492c1611be604923dfc3fb0f7d1c6e2ba8ed50e36161245ec25f02ce031a45dc1410a0a3d22453c0dd0249220607e849e90eb054c25784d284c71dfc1318f028fcf0fc41ff8b008f7f0fc45b94759873a06223aac0550066372239dc257018a0e141494729825204dc5f2472783723a62391c0171ca91c2615182a7038505be09a816e8e03017476246d584422982369c4a9026212fa35cc161018e006c092467180be382a320c257018917f630c861b00c20faa2e3c13518211716016812f061a3e4404f45c18102024a2ddc23f0cc21632260c4db09ba127222fc51d031a1c1a1abc61907d502060668f0304ae1dfc59d805503f20d5c04083e707ca176407b8d3686af07e40668f0304ae094c3bf8b3b00aa37243ac833d07d618642978f3e86a30634747434d826e38d218fc0471db90b1612d8de485873fe47e842c184422fba15fc425057312bc36d42a1894a15dc755429f808e341214dc1f301790a66752810704a301540668ec6845b12bc0a98112830312fc260840d078a10e20acc2a9054a048a029c4f31a49004e0ac80530026085451d829f005a08b404d8a150de6090438c8d491421056651d80530026284c11d8a11047e3fdc50a40538836014c1288159045a303a0acc26902b2291c01683bd053e0a84009821501361bac369803f0de237743798725053a0a7c105818109f2053c7b9425180a6004c12085b91cde297a029c013042a28ec16282a105860b0414e829f005a0ef404d86f30dd61bb439286d30ec20a64029823f04760ae415f8da31fe640041058a51081e094478884f91eba1b54394429980260854016809b0dda1d843798a3b012e0a6415c829b14de29ac7888a6d063e019c1fe80d71fba1dfc0b08a72863f00b41de829f05421bac36986f30e4a004c10a8a3b058a0b0c160829d0daa1ca4800825104150a6e14c8a3b00260854016809b0de60ae452383bd053e0a8437586d3007e1bb43b086f11aae1bbc3a486df0e7a1c9414e829b04760afc1a8834d063e403c54b8ff304b6031c2ce84a509de103c0a7866f09ad0c7e5238ecd063d0d360b080c104fa031a18fc31f07fa3ca425a8439081e3fca18fc9e513de3f9c7f68fdc857f00b404d86ed0ec21bcc392829d053e303c52e84f904222cec2078f5d13cd0ae639e8725042a171416182c10b820a7414f829b0afa29d409a8351069a4004105839d04a219043aa87268533004c11f8a22845b00b47f24069805a0f2c6cf8e4c8027004c516851300d200b45118fdf0dde1d247a24181853a0a7c1058247018d014e5248da314e1004e0348a3b0b1a18dc029841b02b2004c5378c0f053a0a6c01681808027004c0ac4181845a04ec39d4159805a400c53a40538b1a28b431b806914760604009cf23026e13e400986f107fa3bd46ab840d097d004e6d182c5057e0b0c16083bd1e4604dc27c86f10dda004c6ee8d570ec212fc78884a50daa) (ReplayFast.packedGroup 6 0x1714375800d1a7a04ca525c12914951b5e36b806e950701842fe81ed03e62a0a525cd3d1496003c7494a839d462182504c2051f3614bc0df488188ae220238fc3af0da10a7e2d4829f0102107c20c8c1b15ba1c7c61a429f8b522cb42d48081053e2b723c8c161018d0a7e2d4879107ae020450487e700e230d414f823b0ea61bb45418f13053219846a64a8394d63c4a504c5a91412105460d4a098b5230c45048cc11de129a60b084e0947f1d8c21c47918f2216a45f74a278cae1632504c0471f992186063828101811e4639b85a901022b7239bc02703ca352a38fc0471a0a38c43c840cd87e201c2040c0811d4210240668a3e8b231cdc6d540cd8b52020475084090e3d0206066859116760204542841914122a7c2fe8a9108460fd45348f950dda1d843c78415154916462d48a33019b020402a8b3b0b2203345138a8284a316c468440cd84a2164451f8b3b019a3c7c616425184a22a242c88b3b0b83106459942518b222cec5fb8a890b2201540668b3b10c2311412882cd05961702430c02b0b222cec61b83f510c12a262c88a3f81022cec61148619f2e3f422c8c86100aa1644513c0351b9116460408a28857f12bc0a981290862295404c800f0dd61b7c15f859109ad255e015895690c321846d880cd00aa094c12b85c1806a10242e048618b521c7e0408c1a8dab157c2b68ed48b833ab4046454f844a088463a453980562fb21b3c227182d0d4651f8a3d05c902061a88b3b186e16c41a88081167631221a8c5a3010216a461a42c18b52169c5c34081883e020459680811676107c13dc5a9166507e609b8c6682df186c24e408182de3a940408db104ae094c2e08071167607e42d48a9915363ab20fccab3156a3ab20b7c0811b62091c2e0807116763ae4016871f01361bbc3a489dd0da902de0948be6810336c412b82530102033459d816f042a02dc752803303ea350c20d81f91cd2124c24b8c8f1d5a397413d84f909fa2aa213dc80310c6156443041f9816e07d40b782150066350c6d88ea504ae094c2e08ead020e172c6c181bd0a260c4409a8a26816f05bc160841b04f636c41298b3b0102101c2a3816f042a095c2e0809700aa033405b8701018205840a2872906221f7c289854f0f9207e413f8a670b1a0c8c1b340b787860d441d680b686a31cfc016805308721d8411086ed17e2026214cc02d0e8e3a3a13dcbeb02df02040b78ea5006607d411d8d4304f60a642498dd284f705bc0fa823b0066350c6d88ea504ae094c04085c1019a124c75681070b9609ec20d8e691d8a28ca13dc02d1b062a240de416f80aa03341a880c102c205bc11f841b1d5505be6d8825316760204203854706a2015406680c102c21704016809702de050c04f86ef0e920f2c3e5827b19a10d466d882470102170459d84070e7e14e4016841b186e29ac04f86f30e4a0d445f74ec580a6206a29cc02d013636dc37784f909e6106c3a485389d57025c39481450f9502de32c8e35016e1a4473ec6cd09221b2a734c23f1a9135de28286570d99333678e8f108b8f04dc2e346d58b5232a229cc9dd1939020659d8ea1199a35dc06685c11d421b540408b3b040a39a464c8539191139a61108ccc8dab33346d8825704a63a842e080cd1676024c1e186d51aef08842d48bf6991f186464746d58daa39a2666cdb10b820334666802d1aee026a734cead0c32172c2ea86150a62152a72eca33145e3ab2666c27b10291c7e68d8c970e3e33326d8c0cd00aa030a6bbc6ef0e920f2c667c5610ff933364ee8c968b83333412b825307e20fec1f68055019a2cec2e08c26999b0fc41fd80cd1e06309a2e0c5fd0b820f9c647c5d91d59014e27c805294d704dc6184a678ba635da44cc89906360cc244cc895024622643a1833f1145104646c855111b50f6637c86fb0e8e1b941c5cdbd0795043e0878113001a10441084141999a3aac1c5814100e200b404b809b0dde1d241e583d9186a333c0a68a6b080e36c21ecc1411d5601c4016809b0dd61bdc6478a6719ee10bc0268e7d1a2a13fc1ec4a67805a026c377874907961bb43b086eb0ea21bdc21485b51fa215247928a671a16340c33e8dd7029e02d4123859c991f01c40a08eab199a00b404d86ef0e920f2c2898c8f006607d42038f05126536c601686ef0e920f2c37587511c6e15247928cfc94cf299c6844c55825204d462a4a6b8faa226c143856111090e2e0a08eab00e229ac1c58da3826e30f21c5c071005a30d404d8db1071533360a080711d5639745704c8f805a39a40168c9701361bac37786ed0ea21d243b08c8f079505060168da31d56050418880990dd61bb43a88761199a29ae01680990dda1d840388a6b187a38dc61a4a6b80e230d41c5c07112b616a47e885b509d231246218a6b189505060388141026a30520a0c0710252049c10a8be7026e30f41108bf5186a01c451e8a3f005a10a40a0851307960b0c3a28c431d6e13fc1ec8c2a828307d401981411f8a0a6c391819102460c641c58f83067a11342214eb984422fd26d1c0711b4630d254bc1bd0e462a5a6d1c0711d56368c5704eab80e22ea274ec1f303da0b92666cccd1ccd33463e4854f0fbd33362a48f25044a01c46668fd119a1333e09a8137199d323e7e885491e4a323a6d1cda31fb60c4274cc35502493a3e1e585130b19)))) (q (q (ReplayFast.packedGroup 6 0x2e0c58e8a3916f1006615b88eb00322ad2475c2b70a2606fc0c888eb1ebe0b746b2494782562cf24a2cb6b0a2e2e42475c2a31ad6172c15d48e58a2624ca2a6c8850aca236a2a5c54d0a95238e6c185d101c51536471854d0ace158c4a448e391c6155c2ad894691c725142b789ce8aa7238c2a98569139d238e4de8551137521ee52d8d3314f2273a428c4bb09722142198c2350c7e0cc243cc381063921de43b887911c6133c4754879899a132c472487790f221dc264887a96770be41c08d830b9a0c7225ac4b70fb612d43eb44b78fc6215425b8864956b0be46c181090c163f12559c001144118e631c8de0955305843cc45f5886617d2552c1e507fe117a500c42f14012a6e02a8e01011a023c3d080ed1f652a6621487450e921bdc3a887631d82257c26584388a631f8429887dd0bd61872298c7e10a622a462b587c88a631f842988e7f0f9d14c617b860b036615a42a887d50fbe073c3cf850d040210142984a89877a0a82520ca41010232bc20a8cbe94832f4420a8bbe8d031a041c784e2921b009c52042118aea06342c28ddf04212416482859512192a1e6b8829494f315544a34a5b8ad615442ae8944949b088436a4a4788ae290e21981370be928f631f88dc947301345104a3793fa026250ac093011e0164756474184be031a2f8ca151e610e86356832d07421d042f84a2b8c52190c79c8daa94530a8c17b82e493230e140b84335866a0cbc1a3834511950cd619a88b50696264219ac337066a22fa4c2c347066e2612512c32906860cec4c84a219d0a3f4250ec1371821283e1df8a5a8fcf0fec3f34579846e3dd2216c3bf0859064e29081928a7300b429c418f8af2063a187c29d061d279e4f38f8288973334225438b8dca1d241c545f59d763e6437585f49417100477a4a0782c2376a501c3f71d112806026867d0b3a166412385351ca527f637586ef0ea21d247928549079527ee1fd8c0e93ef384c7c449f3883e12fa288c5551fc5064e0c9853b0a2127ae7d08e011ded27a66c682608ef308a43bc49e188460c7e1f9831e84cb166413249df9b3a257a4e6c3910d1526b600b801b011d241e00e8019011d23fe35988fe92071a743518697135d23fe35689d2918309fc17e8a4690eb2d940268b148eef0d3409b8eaf0eee000437a8eee905f3adc0684827829a0482403c13d1bf91fee0b084e28f1b0154063452983a6143c2a24331813a1bcc378878d1aae14a42c2432b86620cac3fd88b5065222da3fdc33b065e23023dcc7b90ff626a435189cc8ff71a8435a89b08f731acc358869d135903b607580ed018111d624584748e431c8437c47a181860e3c0604179806606fc17b89d51c0a27b2035c02507ee01ac10a81788ed70fdc2118ef48e0b110407980e28cd71fec13887f68c5b198c1b445e380c20f9a2efc4290f41149e3a88f24897f02044f844af844239421a8c5510ad6201a169c4011a9d0afe15f80c6859337bc0c442bf9bb20312153c3fd1bd504fe413882f0666210a011c5b9004604fa152c3fb028108263b08f1b0ebd05ce1f7814082a30eb4335406b812e10a4033802507ee03440b98209087201ac3d640db80622a22011c41f01b6106c01183fb082e28a2011c2a5141e27dc51b84291f9e04dc3b0875f0dda1bdc04c809d0002008c01582150162054451082a70546149c0e142a5941e27dc71b8a3682a30a94154814f02a204945264209804a10a437586ef0dee1b946c8415987f6277206dca2501b6056410482bf00c23dbc51c42bf857e100454882bf94562a944fb84231dea105451b420982b2036c512808104120afc5148a2b13ee0b5416982c905ae01c46668351083628da15fc2bf13d20fdc53c42bf87fa1daa104c0811e9a12bc51c89f7057e020415382a900c2008401e8209147a08ec4f08a3709f204dc7918ef506221bc420685131aae163431b84be895f106c09f42bf80c2178c16a8eb3058a16d454342b98cfa140c366420981023d340384159883e04fe16a82d305920b5c2d8835081b7289416982d7098e04fc0b68a4302b20b4c16b84c702da020415382a9143a036c4ef8209153227cc03080230041082609484af02a613cc212808104b61e644f583bf0b3a19bc26b877b0dda1c14209809d041208b206dc15309e6131c2ef82d3001e280406d89fd053e281c12d82b90d1a167215cc2a50a0a241c481830d040e27ec47f823f0b62280a06dc4c70bbe0b4c3bf879904b60a0c3488a070b46280c2d68d771415003e257815309e6109401282bf14aa04a400780db01b21eb437586f10dda34f436f82b91bba1d84116887509ae18b40c48fd106e61a8c33983f70edf1ee43b7845a93e713cc4f982bf13bd2a6604089f3053e27aa0acc08113c20b5c16984c702da0564521c0cb0f4e1dfc521829f1455056604084f3084a2a643b0877b1fa20fb41fb815902a6287254cc6ed153627da09fc425144a020409f8a3715323f743b086ed153627dc20f8aa9083228a2554c4a505aa0b4c16482d7077a378c1a84aa581022782548c08115212a6e77889e09533020454c4a9187ea27aa0accfef08ae3d84515413f81020564093813f15222a6620089e0952313cc21289e113ee36cc3d64a89854e0aa470a4a85826e234e1fe8f669057234c19988c08b8b20d44158327107904ce0168225013e) (q (ReplayFast.packedGroup 6 0xd7c03f8f4100f61f9c0fe837b06c62e2c5aa8817104215fc40e481783fa0dec10e8b8a8fcf00dc056407b80320d7c03f8f6b1e820be4084807b128e37dc39184ab010a11dc419471d8fce2bd21e2c385070e139a0d4c86b19cd01fe00c836106be1c7417c8109111607f40d48b2f0e3a00641b0835f06c6205c03f82f90e3a042400c836106be222c43a88d903520d8c2c083c51655254e1d18c0891db04b459148d98e3a06a41bd801906be0d8417c81091662222e01880ac90d7146463f471d85f2042403d8f6b00fe00641af87eb074a21ac30a86010e3a293a435cf6b00fe24ca3f5c7951265158e0518f070c4e25820d4c07f0fd606a42b14855826e3072411c0d7097e03522b1c01906c2208c3f5807f026e1f543ee85630fc1205e41087cb0976205a05fc385070602fa411c7eb00fe00641af88d7045207f41bd8c3c903318a405c8f3901451fae17c87eb0211204e1d687948fd7180430a807f00320d7c17c82bd00661fac0418947149e1fce1d287948fd70be430082bd0c2a00641af82a30f5e1e541d289d48ee70df42c98f3c80ff00641b0836309261dcc25a80190fe601fc1af83610ee602b41d683ed03fa0dec1568dc101021fac5c585b116fd1fae0a08ce70b5e33a234cc8191042204c40d86990fd6208c3d484c9111520d64a989bb12e11fce1bd89f080ff0be403f81088fe308a466146998d4e1a644ba47eb9042204c40f85e9166d175609b8a04878b215443583c5109d0b864648207115d07f600c835f055a20d41b0835305f207f400b801b003e125423e84930a0a13fc1f282b50242038c2e885e1057a1fcc0df42b5870a264404083b883fb20d423e82ad106a07f430a85d50b960b8430c82f909260af455380770fd507f600c883503fa0e1c15682f90d820ee446c82a303e206dc1af82b500f61c764a382bc856b0be424987f083fb0064156883505f21c7430082b503f9236600c82b505f220d4156860103fb124c28282a303fa0e8c0f8893283fb0ee416c81fd12651c7600c8363106a1224156835f06a60be4151871d057a176c2f0803300ee279a2a5ca4f0c32152a41ac2f9021200641b08363098a3d041af8033106a215e0f78946906b00641b08363098a1234247844d08ee3d041bd835f06a620d4091801f1f8a27c241ac03300320d7c07180771bee12ac419c3e50fd5203606a8073018d1fc63d782bc8fdb1c14071843f09311ebe0198df7011d1e4e30a861b099a295c55887af0f2519c61708670896f16e45aa44b5896e12d23d7c7af0fda04343ed86a70fc51fb641c86a710691ebe3f686a70fe11e4e3f08837021a1fba2adc7af0f521e4c399855b1e1221c4406834110ad156e41b87f9068220ca267c7e30fa21f941be8a2a86f700641b1835f0b190c4e21f845480fb0484382401985f2006403e82d9076102e61bd8312814b3f2c3d740a386722cda03ec2f911b2028c4718019014a0be40fe8d6d00ef01f403b8e6c814b028c0528143099e285c17c88ed0ab602e2476c9330f4606dc00c84930d920eda2adc1b703661544286855a91d71f5c2f687e0817f015405f48e984d61f2219bc8c911e60cdc450489d8bda17cc479488b8f661842052c41d01492146445855d111d159e2b088ec86830bc41a0455b8b3a150a2abc7e10aba1f722a6c8c5113a23a2055c0ab0a990ade2ab855a815702ac2b38e5e815723b42b7888a814b0be4051814711c60adc6c18109006e173c300860b0156029405681a99ed624ca052c037035a0294047805b0fd502ae01b8079010a00840d480ac814728e41c281b700322cec09081251dfa0aec15683b70b9e180430582b7014629740a640a3802e028c055872301120edc42886c891af205440f856310392176435886f0ac6213a428ceff0fe7358c2a947eb8a8a152a3bcc4f319b915362a688d6899f28e41c28b3b024e0484267455391d6154a267c019036e285c26785a5883e27c2267c60d0b3a106c267877902561fac2d2813516691fae09a8b3e8ef32fe42d28c5702522d8a267c779182912de0938851096d133626784cd0fe613243f544cd8996133442e4a3985f200641d84a1780320be41c183b0939f03041304115844a04524dfc38502d907561c181d5149d238e17c88e2913b0cdc44e49bd80ca285a472c6a511c9251e0c881be8ef331544a34573886a15cc3bc46e78dce303a267c86710b2133c3f649498c2a251630b86c891cb23cc35888e880330be400c88d98c02360a00cc2f911ca00646c181090c163d6a2a8c8d90ad6154444648d9911e15544774559870a25222abc5590aae15bc4464559910a156446c48c79186155c463471d888618d42f341b78c2e0e1c5274019937a0adc4728291003206dc7a5894483d70bc40f5871d0c3926f64a288e506a226ee1c1861903ae293a4a4c12302d1156e46d888f0ab623ba4a2c0190576182c43440198032239647282b691d715242af855d137d23960fa82ad85f2042200cc513055a0be44728773003221d66e081088ee70be4042810880330be46c185cf0a26006443d88e50212101c2a282d901023d7c2a084930f461b2433e8171056e08ec11c83ed072e03f443a808104d205046058c1f128a23ac3b98bc4928b25144758bc4928b23ac2d88a4091d7055c2ae87ee90eb2514475851716ce2c5443a8a2091d7) (ReplayFast.packedGroup 6 0x19c051807b06be0d841b1826a817f020405f83b8821b0d841b188b110fe043417041c9840e232c0e4888284d71f343e487e311d61f843ed87cb04d607260e482e18d4e07aa0fdc07705f235d20eec2e11141076e1518a4f1c0a076a051c0771f7e028a0e5c129143d060e11480b6814b186449a40a380ee07ec286818301460294305801906be0d841a9836305f20a8c23e810903960bc403f812301c204842f381dd0c690bc620a841b1b090ad6090807e83f7124c03d89348397222c067841d07720f14283418380f618642498934814701ec00c8361015a00641b080a310fe060c24988a8830700641b0807b0ade22ba086c36306c222c40e381cb036e22b445986190d2a254c52740a3814601ec00c836106a60432096c89d0bd22382086c10d040e2322086c56b040e220a051c07b00320d7c1b080a30a9502e61c182830771028e244807b00320d7c0fd82f900320c941a9835f00f61224052812d021a17cc0c181dd01461a942b5890f103223e2051c5f300f600641af8353064a2574314890101721ce43d880a30b5e191a0eec4db056a04220c1c5f300f600641af8353064a060c4ae89750d2e0df479e85950b2620d20c1c6a50ac61ea439987b30ad6246448786270baa02e447c412d80f600641af8363122e15ac4b9410d897607ea052c669014a04340c184bb0d820064349848900f60d7c1a9832503f6160409681dd0e5224a20eec2f10bd2271c0ee8f0913861cd44dd87b706fe25fa178ca2b06fa271c2b5894283f717ac48941dd86fa164c78487bb1e01060e00c848900ee0d8c0ee81831f7e25020c1c019064a0d8c2448693021a07741a989a10d8227242c1879b00f6060c4e241dd803201ec1a9836303ba268c334856b1259077636081dd00f600641b189d300ee3efc2b5895083bb043405286c100320e941d68693064a0df431581dd0f3607ec33987b70e6a04b478441fb80f600641b185950b2607ec1a08983137627420fdc07700320d8c17c82f11302252c0d981cd03f6020c43642f1854626ec69b892283bb1ccc3d9861083070bc4249861d0bda17a42b789b6821b0a8c17c801906c20d7c03d83a5021a22842b5818310f904360ee82a305f20064192836306a60d8403d84890d260e94360810d082223cc47b86430f361ebc44881839a6e124c0c146438c560df43d982070ce622c42c989bb11e1104631485810c8622742f488de83bb0a8c17c801906a60d841af807b074a043420881dd0ee615ac10380ad115d1ebe00c8693091201ec1b0836311e60d0447047738ad62282208c7a90f660a8c17c801906c60d4c1b0835f00f61a4c1d286c1021a1dcc20888a510fa0df47808d370b26227a3b9c89111ee34dc1be862b0ce6164c47844118f521ecc15182f900320d4c1b0807b0d260e94360810d0822224c3b9837d1e0226ec2c9888c88231ea43d982a305f200641a9836100f61a4c1d286c1021a34dc249818311de23d41be85931e01060e2b48410821b23242b588831a6e124c46340a580f600641b083530cd204340528182815b26ec2a840a5821a19a40568019075a0d8405289bb0a0a1ebc3b9c20710fd029608686690d821a4c244807b00320d841b18325014a223c4468887112622442f68772814b04343608693091201ec00c836106c60c943f8889d11be029447047f18ad623bc479877311e9043608680ad00320eb428287af84ea3002308c01906c60c941be862b01723c2430886730216131c4df89051376164c48545838c561ccc3d980b91e1218442c189088e5315ac4cf40a580321a4c19282f10bd2029459b410d8cd21b04349848900f600641a98363064a043449f8943125225041be85e91e7a164c2ca893d1376247a334cfbf00ed043600c807b06a60d8c192810c8bab3c2430885838216131c4df410d8d821a4c24985030baa160c085810d137e23f42b488fa8bab249c2b4892a8b07160c4a785691275160e784862b0e721ec4783894d0ad224e2056c6c100321a4c244807b00ee0d7c1b0835306c60c947df84930a0a02b42a5807f0216160c4898917121e175448c45838b0617ae2b5896c8bab158c79c8f088b0701fc08585d50ac6160c2b5895c8bab25cc2b7896a8ac717cc2b145838f521ccc2b58f0912e9152e45085418ad621f2056c2f90a06124c00c835f00ee3efc6ba81b90212182c1b08353083e10640568df100e62644393812113dd0dee1c3868c84cb32641108b8480f701dc24b801905f235d47df810900f601cc40984cf06f6107c20c8df10f2a182c30a83a5149e36141328668899f0e1c35f83b8897304dc61f437b803201dc17c8d751f7e125c24784950906042403d807310260d841b184c50c2a0d4c06a88231ec214843ca83a50d7e293c26f837b0176048403f8877180616e4619437b8cd216742a041fd90aa2caa03fc72911da2cba03dc1b91f7e185415187f3142901de03f848f00fe3d0400c835f05f201dc1d181090afe07d4246854a80ef0be408481fd00320d841af807f1e8201ec3f3837b06a60d8c19282f9054615fc0db8477091212343d78077087e038c08584df02420e140b8845907721a4c25c87dd0f961f8c3f085eb0b06133a25cc5d510ba235c2c184b910bd15fe019885683fb07f41bd857f102e086c3f8481780f600641af807f091a235a2bfc01906c2))) (q (q (ReplayFast.packedGroup 6 0x1c6a2f8c1e507fe17c2321c1f120210c9e4158327067e232a315c7490ec639ba314c2a91cf5189e02d8611880e3a0a307c6850b390aa615480e11f15182e1668d831f1d180654887e08be7014c6188c3909da30ca2f6c5b5181102b60a680ad0a1314242f5c13502722cba2f4c1d70f3e16622eac5a915c5170e2d48c3e87830f0473c45bf8ffa15ac42642c185822cca2dec47f088509be3fa826f101d16562a385938d0e16722c1c2d90cfe150a0ecc05b03b215122c0c2591bc915be1148c348ac707dc0198093120e0be40dd4509943a14245b041eb80ae27b2077c2ff070607ac17280ef09cd0d861b082da8ab71b14103428585fa0a141d9455985fa0a141d8435f85ea0d7c1d8445188a213122a5c06307d514ee3b480c68a230bd41af83b283af16640eb859c8a1304e459444e58cfa388c23f86ce899b00ac117809a897714a401044778666225222fc47708bd0d0627584a5084a096c1a084d7029e031c01f83db0e623f721a0c77d06811266203853b1f390f8e30d861907c505c616782cb02e1120616582cf023205b223bc47712ca1a544b144778d3e1a6c4b9445f92ee259c3548974889b0bd417e81c0882300a476943e788023a5a1d2c42307ee1e3a1c5c38b0f3618742de85bf0ede19ca1c5c7b30cda19cc2e1845a86ff10a40588eed1f9d0df63a786e90e8a1bdc6b943799c463062036c029008e1444036435187ea28821a0c7651fb90bc674e829485c31e9437d802500820ffc1c542b787de1d143a48f850ec613a473742b58f4205b2032c0650a7e0f9a156c05b080e351214ec63f1c6509ae32785e68187030c02e82910e763a7210ec62f0cce106c3324207860235f20fdc38f1c4107ae1c7898883cf0d946c341db8c023ee207cc0f91e85072e7ab80188207039c21d845b1afe040a0e4c6371c65071e2ae884c8307088422f40db93fe036c545411d8cfa04362818654819301041108e471a9d02fe24584850da102e60118a2e814b04940a240a3920623fc4d9407d804a079a03dc4ef1fdd01e60118a8a80ef091c7a74073905a0c9c41c4019855a006403e80a300f60d8c4a28019064a0d8c1a9836100ee01ec051807d074a02940fd8073035606e401081b30d26182c15180b9091a021424080c9096a043405f810b023a183c2b5880b0ffe20043fc85e908760a743148b3700f2191208ec10b0d26043425a886f106e214c42d829d0c5217cc309843b0c8a3c1c03cc50900f2156a086c4b50219032600c836106c6028c0fd8077035606e403980210172101c042807d074a293c1af807b075a06cc7008f9b091a131404284b501923002086c7d70f921f8c47587e10fa22cdc7e08340819303241a88808819315ac13a881e8173006403e83a505f20d8c1a9836106be01dc03d80a3075a02940fd8073037206ac0d9860b011e1fb407080b90bb6060c06a80bb024102e63f680e1011e0eb406a81210176042c19283d30d2602e42b58569125e244449c891d124e17b408640b9819215b448a894d125624fc05c8920821b0de42c08a2a819326d44b4897d1382266c05cc5810be60de451540ad815a223c2b688da815b15ac2b4888480f303842f3867902e20482039c2f9003207ec03b81b90366029403e83a5014601ec1b0835306c60a8c00d807900e638140918619017e0ada052c07705f235d400c835f06c2222c039841d083201dc3058727062600641af836106a6222c03980770e4e0214064807d074a028c03d836309321c14090817109ba1b2203ec0a300f601dc00c836106a60be40fd810d010a01cc03e8ed707721c9c1c280ad02421c1424c407d821a0474040801907460d4c0fd82f9017201f403b81ab0cd2028c1b08363014a185c0ed850d038e1314228841b1add071e0d5861703b601fc09180e10242060c0b886831d6e3e6a052c10d023a020400c83a306a607ec17c80b900e6021403e8077035619a4051807b06c20d8c0e381690ab2038405286350305071e393812100fe038c22684c48307182c1518ec303b5047608682f901720ee41c2880c815b10fc05680e2821b01f400c81fb0cd2028c03d807706be0d841a98363064a1f9c0868385070e0e8c0e3801b023a01fc25884c5083611dc0e481830d31072603f84b109ca133434c8b91043a2d5a0e3c7e70372023c24684c50569043600c836106be07ec3f3807d00ee06e433480a306a60d8c15180bf024626b424684c5096a31042da8c30817f01fc262848d142a072c4fc407d85f200640fd8077037219a4051835f06c20d4c1b182a300fa11dc246810d017e023c4d6855900b204740db84e510ee071c1d187931429071e1dc838318061f3447487ca821b0be400c81fb00fa123423b80770cd2028c03d80730e4e0d4c1af80b9037206ac3058361054610fc07180ad0772020409081711d6e04340ed850d0bce137c3418a08825b04b447288e6825b1ac435588f2821b186415b40ad870a048203ec2f9003207ec03b80a300f60d7c1b08353015a222c76b808500e60ee424c8727070a01f2056c2f9003207ec0cb8669014601ec05680b9010a126430d810d070a0e8c406410d8172019c1b083b9149e09a40e3810d11ce22242b788d4821b0d7c1b0835303ba0d841b1835f06a604b408686b103d6072443e40ad803219a403d8361015a00640fd81970cd2) (ReplayFast.packedGroup 6 0x2ae2216c06d00ae0adc2168ac70c560a7c56582c5111910b615b883907ea18ac216834184b638241a0859c885b0fd47ee8761094a01b402b842c8c570adc02b806d10b910b62168aca856f0adc20b862a9033191c7e7462b8c5620e41fa84231032227c3238438913f13e441c4351809a0d4240cc5a900da015c40c8b6e8c570adc20b883900da015c3158081162a206628e88188c5720e4036805709f218ac44ec5b916a118ae315850a911b16d4566485d8b722af2429c5a9159520e60368057165e106c15b482b80da015c2dc841b16a9202e02b85a90b722d6a15bc06d00ae0adc2d88ac900da015c4058081163a01342d48b9707ea16d45cc837f1442053c6ed8b909017015c03689d68e0f2b2c0408b1e8cb7375c280814f08ae277c76042b793e201b402b85b115922e2c040865b163a0adc285465b882a2db2036c06d082e202a036c7070ed61c1c72782150cb60fd440585b51056106c63f8ca31eee144c38d874500da1d3a415c65b10161c1c5018135083631e2405c65b0b622fd2383c65b0e0e202c2d8841715d12086779809c9017202c383865b0b52105c2da85b101020fd46548bb9195601345008a211949202e32d888a8e0f208466687068ff33ddc54c85130e351c1e40587f90cb61c1c1fa8839009a16d46518a0114423272410c80b04d21fe432d83f5105601342da885d190d202e383865b1016208410d88529043202c32d882090171c1c32d83f50846202c2dc8db709f231c2405c65b0b7231aa383c65b101616c420d870690bb28045108c808e0f320c3838ae89017106c4054821843631aa405c65b0b6222323fcc65b0b520fd42118c85005a1fe404a8ca08ff3196c2d485b1083632a232dc65b10161fe442e882107ea16c40158423012a225420b8b0691332c2c1628b04912b02045d3489389d621ae1108db48ff3202c42e882100560fd421180950ff2020457b851d19a60c423fcc42307ea00ac04a8bc10ff2142a42ec82108460fd42dc802b012a3002410c4150442215c01585b101361bbc3a4850b101609a420d882090af106c4f84853999a31c2265c6f70ea2132c7604839976a020457342b787de015c54c82b7172120de337859c8eb71bb477745a5827638fa02bc41d00ad06a62d48c0680af16c442981a9006e108c1eb85a500ce1d6c11c8ed7019e107c09383f50b6213e43c7875f0ea221747d2805718911d6e1fa85b10b4a108c4f9878f0ebe1bdc435841f0eb5169620c85b107ea169420f88368b4b107c61041a987ea06a218fc783024106a641c831f10ae06a420f80810b622f520d4c8570b4a0c7c41c83d7174e032c20c840b083e0eec424851d0351215e18f88568b4b0c7c20f85b1193d0c7e41c842308321694134831f0f1e1d843b187470dca142c738841f0b62208218fc5a5083220e4211878f1736020456b831f17d9223e2dc8b9c911b16e4639488b8b722fa241cc5b10832222c20f883919cd222e2d48ecb08461e3c3af87511e4a14d437b8d41048e1d843a3804d1442222c285841f19d6167c33e85b519e1222e20f8bf4911316a46934887882a3082442c5a91755220e2d48cb690ff1474161487d940216d462048778b6a33a243ac5b1196921b62d889da90bb21744f9886b883e2ea242ec41f15c1216e2dc8c7090af16e4600406d8ea21ba40364853883e30f241ccc9f0a162a6415b8d20906f108c3c7831f15c11ed61f783f715ed16861c9859c80b3091c15f405783ea1d7c3b386f70e223504123828d072e062c07e87b5003a015c02c8df703761e7c0db85a083ab007402b81d503751d6e3ad8c04906b00a4161482b90562b92410c82115f520ce14f89f090572ebc0408c6a90432f140408cb4903f096475647ed84b61fb240ec0171db120661f78f11005e3fe240bc73116323984510875f171239bc50084fd171d1cc670485350e6213f42798b8f058a2e22409c3fb1c85203e11b8d48901b08dc5f2480b809a00ac1fa8423031a0884770809a90030b7c00c8f8e8fff3a6408f47f98e9e1bd41108f508feb037c7c547f385520492383c08102e5155629a8e2a8a4f277438387450aaa149a38bc7171e311fc629a8e088fdb1864550465b8442393a265c4cb1e2d114632d8450868314d433783408fcf19f42f447cd9d4614ea332c65d0cc91eee11c825b0196030a3dbcee91fb91e5e09d87968f6703443e547b18f061b3a3d7c3910b2e099a344c1cf0f3d0d262b78b2c800701342178689000639da1a2c349068a20823d4c0d50f1a035a3d2c9351aba24ca3c9c9330f3e24d23b9c67f0b391cc62118e6f0e620f6a3b7c38706021afc1da4769839a166a39ccdf9181d18766ca859c82df18540b745fb8c5e17ec71c43d3859e3db2179c2f30c390dce1b983a085af0b5c1e9444b87e6112a39ac0291ed11cce1a189848e531a8c47f471b805a0f2a267c301099d03a607488e28df713fc6c9455b8bf6156a0bcc2a302f11b16192889887b310041ec46a994ee29ca304c3f113f901ae057806a87a70b3c5514133825e04ca1c0c60907a50bd617a838106a60ed2353c3631ab50e0e1c18d548d3f3ab43da44fb89f613f466e410f861a043a34dcf7f0d3337fc39746978ada3ef234ac3fb19b519e661c86738b723022334c40b0aa5191e730875e8c070fbc0168a368a57180c29546458446)) (q (ReplayFast.packedGroup 6 0x13e20d804e83c31b7c04e410b89da2e1a04ec14f017620dc26b404f8006013c6184069829a0c7a027c41705b2013c0018c1b00060fc45358f131cc21baa027c417009d01662fd887a80a3147479a404f8afa0c5c0018059181e04ec027853901321bbc3a48c1b0a162fba027c57d062e000c02c8c0f0276013c028809707ae08ec5d28c1b01020fc4112814d0816226a02cc04f0afa0c5c0288003174a306c0408add008e016472b8bee80b308fc2be831700060f5c5d28c1b010238241f8802d14d6102c56e85350132368418880470dd61bbc22285130ea21b9471a829b0b1a0f7439a8d79110101460018bfe809f105c027841f06fe000c1248c1a809f105c02783f100d1013e20b80590afa0c5c001804f192639ac66e404f800615f418b80590aaa086c04b8451009e303c09d809d0de61bc43958ddd021631f40f0839b00a209e2085c0030b8d013e001857d062e016422885550436025c32c85ed18fa29f453d802b03c2194c0c681370de61bac3788d3b0e561c6439287511bba15240cd82ab00a209e41cf804e80a309a41238271057e37940a78ebd19bd013e0c683251c3209e4105840f0af60e5c1cc830b07b60dac028804f028a0b1c08585908bdb000c2be831700b2171e7358bee88a311442db8c9a80b3105c0018c3100062e942e3857d062e086c02c80698006306a02cc57d062e025c0018f5100d21bcc37885130ac21cac6ee86e3181e09a40018059073613bc13c82471bca30ca2e3c0030b6e30e22aacbbf1cd62eca228ce6b0b6e338a225c9e90b35108e05d84bb0b350d7e1af83b106020fde0e0852910f50fbe402855d10110dfe0018b2c862f000c61a82d98006107c596417380523b241e5406d85b21e7c6c6405797063ddc5c3400380ae01b4425817300da000c02b8417187a280c72785b5024e312c112850508a230520b9c0570ed601b62d88003082e0dfa001c5b100da000c610406b8b52308a001c5b10bda000c02b806b083605cc4198c488007015c035841b02e6000c18b83f708460fbc7378e090a6a3df43ab86e90e610fbe4f0800387de000c036844a896f16d457f444b8b622bea1f7c06d00ae0fbc038837f80062b82036c41b00d7112c03684b700d6015a036c44b015e000c02b806d06fe2bdc3da802d0aaa05cc11d85a9161218242da8f51161608945008af10ff22c122aac05700060924576437f8006112c1eb871d00060dfc2aa85a915f91556001837f0846191c21c8fdd09ee2be45008afe8897112c60e80570ed6000c2258af715a612dc1eb871d0006015c211829f012a1e3c57e80010ebe1554704444b80ae196c18b844b07de01c46d1444b896e196c1bf83ef00ae0c5c22587470e36144c4f08e6f09fa171c71a8c408e6305f47a9465b86fe12dc02b800315aa196c3b086ed19a63c4a32dc0031cde0a7c27984fd11322c22301c5b917f10fd60e8853a86ff333402b43179406015a026c3170c69000e2d885a900ae196c040860302e6221c02b865b0c06368c00184151031000e1fa865b0c06000c60a80570846202c61e40038cb602043018ba907ea013402b806d0cb620643018423187a000c27c878f06fe2f9c3af8767029e1bdc3888d410812091c398481980ae196c040860302e63082398c1f5156e0e5c3ff818b01fa2072301c4170836180c39884b900ad1cc620d8057026e2254026885507de288443e8c3a8c071cc404080571756180c611473188361cc402b8603183a0fd440c481785521c8a405c22510411cc60408ba700ae33345d0465b8bda105c4ec45ed90ae12da265c5b90bd901666f6839b029e016413c44b78b722fec2dc8057199a30021d2ca2117210d062d88b3080af16c41a0805716610d0620d834100ae09ea1a0c05706820e9432d434180ae0e9425b83a5068201341fa8057082e205c5b443a587ea108c3c7875f1cc20d0602b8b0d0682015c1d284cb00ae196c02b804707ea16e45aa8731082e2da232dc5b117150e9602b85a916660e941a043bf882e102a0b7c50302de12743118ea2874b108c1fa83a50ebe1d447be853500ae382432d434180ae0d041df8ab900ae214c02b87378b7216d455e82c515991c1e2d48b1e877f015c58685b90102015c593434180ae0d045638b1b010216e45ab434180ae0d045628b19010212da1a0c057077e0fd4383834116191c1e02b865a8dc709047bb43bf87ea015c21183bf0f1e132e2d48b8c877f1d7c02b83bf10161c1c14f84ca8cb716e4593462b8b722c42265c2a116310ade00b8f3680db015c03682b7164910b62da8b4e86a316e45a042b780da0fd402b82b70b621cdc21684cb06a218ac5cb8b911716196c415462b856e39c437086f7085a3504123842307ea1d447be85350b36015c15b8e710dc61d1c716873700da105c5b744cb856e39c4370842d08460fd43728763099610e2216c8390c5610b415b8e7108460fd437087511efa14d403680571c122c6c2cc867d0b6a2c8241cc62b085a0adc73883f508461b843a88f7d0a6a1b943b185b100da015c7ee88391c122c7241cce0908362c62315c5b100da015c31589d6905716d45cc462b86a220aa216c057056e1cdc03685b1172e0d4420d8b8c86a30adc73886e50ec60e9215bc06d07ea015c15b842d157216a45658351158e2804446435180ae0adc036842d06a2) (ReplayFast.packedGroup 6 0xc441ee823f05121e0c0a488ab119e23141ba83a0800f00fc028802f000e027427c81319f4e091c110802b01361bcc38c87251c32103c36a8db4813b027412d87990b3a00ac16284dd082e3bbc7b086ef07da1d244ee84b6813b00ac77786ef0e92204c20b8af8800f13e40034077826212a43814007807e01440178007080200ac7d38247031a08846ea8db500ee1bca003c41704b61e64704853f00c23e842fe814f04b60794200802b0b1e2a1404e82c502c23bbc37586ef1a7a1b946e685b5000e044462d409d829e09a40f28401015e00ac0118a8114fe3bbc09b86f30dde1bc436b87190dca377407f81011b9a06242da8009008a0e5c6778d67013a103477a409d829e07940158e330e0618dc62c84590c4602741478921042a15740ce409d850e0bdc2c688730a26153c69d403f807e2cba024c06104b63e8404e8798807f012401f8051005e10040f2817303fe066c024818f004e13d4028803f02e622720cfc0d70a0e200a0c7c03f00a200bc024817303fe063a0cdc0d708061ff20c7c1730b6a13e40f285b916ae302406b8503100505ce0f28401004e096c704819b0f32167429a814f082e063c716851d0b6a1d343a5874f082205cc38c86d91bba1ba4004819f0ae20f9c17585ef1cfe1e7439684f9055e04e419d8188831f2dac33e85b516e101de2078e24809300fc01780490e6e2b1a024c051007e00bc42e84a509d61094030825b1f421e6404e877d0eca3f741fd8417158100fe01f80770c56079420080270852010479880490b72132c370818f16ad01de017885d007f01440e2841700ee07841fe802703ca17c428e8b1b082205cc01f85b51642087c58983ad0a0613943c24077962a06845b580410802353c2da86e116e21bdc03b8de483c3071420081c51fba1d8c372802703ca3cc458641c5805e2aea02cc0590b310146028804f185101460e2802f00a207842dc804f17f907860f181e1009e105c36e8cd7058a16d466d41e3833607860278ada838b013c028802f15860b640278b7503362ddc162837e83371294275842504b60124200803f1fba3e8406381e10ebd0146017804f00a2066a064c041095d0146064804f038a0fec02841c59606383c5e540c9809e105c5de8af31e5e03220d0c0410091066e58b8b751586010421482d300921b841bf8b77031f1bdc70b8de480930b4c20087b6805f107c0cd8049031e00bc1158bee833700bc596418f805e02d620b8c1a809300bc024808117fd00be024802f0b7202045f4402f883e00ba03dc2b50181012e1f68fdc805f0124027804b016a3adc20d8081005e0fec409874f0dea085c03d40b58096012420d802f10261d3c3a486f50ec616e41fd8081146a3bbc1fd8081131d01ee65d8f2316a5012e0248081009e012c75b8417062d012e0248081082e106c2dc8cb31962066c5a840498836107c2bd807b073e134c5e88c9316fe29ac75b804902ae3432024cd0d086614740178a93152a016c78983111cea1bcc37586ef07da002402580490e321bdc36f87491f3a0f9405a83cd0a6a115c12382210b3a34ec0d0866f03c617e426c824d031e12b40e244d3873e3adc2bd807b073e16445a38bb3192a00b42698eee8b2301ec5d2807b0b2204dc59645918af61474017807b073e164477783110dd60fb47e98c328b2301ec596457b883e01ec20b8c7d073e105c03d8b6719ba2efc0158eef09a63adc66f44d389a61baa2b6c40707c9134e2038fd280f7107c03d42098852055c27984d280f7106c1cf8eb7041201ec2bd802d0b222ed42b68bd28b2300b479186ef0dda1d243b083fb102635a22bdc07b04122c3c2c88b1a858700bc27a4209873e3adc03d8417162a2ebc5e08bc3033700ac212857a80f70e7c75b807b0336171c21483fb058632740ab8fd117e20822161c3fb005a14741618c3a8b8f2d245c48591805e15b628e83fb0585066e03d839f1e2a101c1fd8fcf0ec21d7c3a38fd313ba2d2a03dc39f0336105c75b807b19ca2da463f859103fa00ac0ab84291cea00242af856d1dc916465b4802b09e610a4435407b8852016c20383e508ae11ac03d81370bea3204015857b9dde02543798719149901ee02d83e508ae0f8c032842900462dac0ab807b0f0216d437f85b916e23cec5a88247047e1dcc3214555832a0faa0cdc39f1d6e10a40cd8b2f082e33246728c7f045e04d40ab84f3005636d473a855f0ada392a0cdc39f00b6066c20383e508ae14e409b85f5082e320229cc4171685066e214839f033604dc0158099012a1bac1f68fd3182608bc1cd419b89f20e7c02d840707ca115c20b8b5d16d604e40ab8fd31f321c2c389875f0ee2002400081891fa2298c1a1833f0ada066a285c18d044236d42af8e8089eb0fec50c881289db2acc16144d78b7231b2228c5b919790e7e0278c27009e2e8c20f804f08360e7c5a28c8b082e3c5463d43dd8a2636ea1cfc429009e0e7c015841b04420e6c04d86ef082e1d244098cd4873f106c20f804f16ea13e420b8b650f7e00bc7aa8812873700ac04d86f30e3210a436a8094873316e465d437f8b6a2df21b5c9bd05c90c7e1fd8db6862f16e465642d98b722d4a0eac1f50066075434f42c78b361674294867f1c3e34da155ce0501be008205ec241017909e6771858c84e301a42ce424989ea1d62105c6b111a1))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac0a4860d000e03440e287c7036e304c0ab8b9e81d701bc08d80ef0292183479980b9000e08ec09880eb033207d40f98e9d01a211c416b84e70b2e19f41da82928333001c11d858d1bee06f43d1860705760a5c0688e8302ca19f410e41658b320f7c27340eb898e001c11d858d0236013c6d4816901ea039423880eb037a07d406887b3036e1f643de87dd0f9e117417585f70eda1cb40cc4131800e08ec2c681490c1a05ac09881f503e6034407a87c7036e304c0ab8153175904c66fb81bd0f46181c15d82970c22034208dc007047605940cd81f501a103be0988f330172001c0a681730b0e18a4341863501de046c0b1c46709cd03be00380b9029a05cc03780ef038a1c9c02d80d081df001c09881631e66053405c81730c521a0c0eb811f02ba0b940f1859d0b0e1424037823b105e0a5c6b5830101de07840198a9c83c306dc3f187e10d4a30620b9c23b02e6078406e41a1834225643998993065e2662110c4850f09058e12c816304e1087e2da81ff83fe0c44612421788020fec57f41ff972a2dc45c78acd005236e2051c90301461ca435289b083c707cc0318d3481c3038427884eb19d20c445c740e183c62e241888ce481bb3ccc11d8017003e037407081bb03863e2c0f98e9d1a4a183a0f1c4f7188d04c60378007029a04c40f08aaf038a189c06841e1847616340b980f503e61c8a0e2c23b0a4a06cc16d829682e739cc2c64131829a14240b9806f0172001c11d81b7006607d409841b7800e08ec06887b302ca1f3c1a3832f0fc61d0c3e8419b84b2066a0cec19d084a0b2421c419d833a06220d0c397144a25620cec70d0e221d1c6e283c719c9063e40a8829068e0cbc4278743106105ce03780070476105c0b9817500b607d40a6819d0c4e2abc17c8723031d0676003803303ea02e411d81319f1e06ec00f811f02e2101c098419b8b3a0e1c147417595a22afc5778f1515e105ce60984f300de013c033840101a214240a687d50fb6141c23c84850922124c34987d90fae1f8447587bd08760bcc073879b0cda116a0b2c2590b3a0e1c14941319e6604c412c85a082630cf403183e480df001c11d80611c3a096c3cc859d07261e0c098860d029203fc0b68173059e03c407b818f1ec20fb40cd8081182601bc57840ff800e096c2ce87830f320e4c547823b01722a0c34182c502ca136c1478f5f0ede06dc260860501fe05d460c41738262001c11d81490c1a096c2ce87830f320e4c70e806102da0b3c0788173031e066e19581831ec5063e39380f50b19060e195828b0d761dbc0bac3350a820cda0b9c25b0f3216741c9816d01ee3d841f68c1300de2d840078c5280df13ac252806e8263001c12d859d0f061e641c98a8f04763ccc05c816108b207cc14783af0ede141c77d81310a120534029854c8263096c3cc859d0726058477d8c1901ff14240a6812c81c7038c01040c98f063f0c18e40b180c202c205acdfb1be902c62f1847907d500be2018f60800f107c0038bef000e00bc05a403f843e2a92017c007165a1b74017800715b9008e01483d8800f106c0034013808202c40a786fa800f00bc0038ad7000e004c42d80070026008c20b8c7e8047001c0098023176a01045a48025009e322c017803e8047001c0098b49004610047e887610dda2fc43d64023800e004c42d8013000e327416285b51945004e003801300462c3c064804108022882064cb4b161e14e4020802907b23d3c1238de50859008e0038013009e2d14200802309d612941a8806f84b61e642ce814f0cde05d2011c00700260d445a582c50859004e0278013000e135c003804f0026008c0378bb107fa38da011c013000e013c0118007009e01be20b8c7a804700941fe802300a23232011c2c5192213dc77781370de21bb41888d570ec239541ee823f18ed004e0038013004601ba04ec425141501be2dc841718d5008e00380130802008c0378417175d01be2148ef48047096c3cc859d029e19bc200802309d612940ba40238b6a2fcc1628417190d004e003888b07fa001c011801300a3109477a4023800e0ff4012802f00462e6c020803f87b2177c123859b0a7e0a9c10a817280473ccc0118061058a382412d8fa10f3214fc2ce81611d46136c777813705ce1bc43768d570ec216d462884f9013a1b4a009c3fd002638dc5db401394ca0ff41348013004a163c057806104b63e843cc859d029e13e47778137012a1bbc37886ed062210342da86970dca37746ab87610a2638cc653806f1b7a06241ee8e3501fe0404022828718261e0c6b3832d1235001e017800715be00fc02880c90802001c20b813082eb10946cd843882631094015877910d50326200802b10fd014601f802b00a210a4020840103ca0b4c74f89550dca1d8c0ba895a80a300fc003805103ca100401f80070b72060c20b8cb080a31b7402880c9082e2f02064c2c5082e21da028c41719c9001e01f800704420e6a003c051000e00bc5674051800e00fc20081e500a203244474051880200fc0158051084a224a028c1e5080200fc003802b00a200bc09880411e62394437082150dee177c123859b0a7e05ce06886308263001c02881310b6a105c5e1811d179104c636e803e80931a944314007807e01440178007009213ac0984049894a13ac212802b00921d6c3bd409d84d2) (q (ReplayFast.packedGroup 6 0x18c17285e701ca11bc06f83e5088612140688271015620f4431886710b20bbc1bb838a8207115c2fa40e18436015a029c00700de09040c98f330b1a149407082a3056606ac0dc805306a60e0c0e580630042040c0858119077105c60cf826e82173ccc1d682070a0e0dec2ee8381093a03cc7958e0c82073ccc0eb86350fea0b92029c00700de09042c680e1037206ac0d982b30546144c7998417083e040c02981191af61e541b68127028a042c0cc821d0d0a1fca085c507043e07fc08582d2823319dc33f8f8b00c6008406f844106d50296335827504dd014e1518f3303ae16740fd80530d9a1b2c248847b02ea0f941c4801b014a0db2029c5070f2a1ee46048c3900a609ca081c00700de09042c680e10366107c07f40e1800e01bc120858d0a263ccc20b841f033602e407083271b1607141b88369059a0c141818127020618cc24080d7028a1dfc154844b1a6a0f8408c816b8fd220ec0bb87c08233107c06b85690f8a21040bb87ee82071b2c10b40e1800e107c0cd80b900de09042c685131e66105c00b80d702320e5c1c182d7099e03841d586c10cee018c0cc8f8b14e2118c4de854b08860b942cb8445091a38bc781814f020605ac0ce870f033e13cc4f1410381ae07f41e3826d0e1e1d3c374819f15b200a40be8e651739038626780d70a26141c1dc8d7b06de049c17681711e06040c2cb85e307da07fc070810b89f60c4408542d782320e0c20f819b01ae001c0378241002e02e42c685251e66075c16b83ab05ca0cbc363817508d612142218f8b0c6a0c64199c35500fe1802197c0b907560b9403180d70482005c2c686c908ea11ac2218f8b0c6a0c641aa807f096a0cbc60042d781ae141c1038333015609b208cc41f0336035c003806f0482005c05c858d1e660dc41b48145062a046418c877f1f1604fc6bd833500c60b5c23181e183c2110a16bc2d71cb10cd66e386bd0612118c244844286670ccc02442178146085a0cdc00700de09042c68f33083e02e40cd81f30236078c74e806301ba037c07881451f1621841b783710c6618720cdc00700de09042c68525082e107c0cd8e1b0bba03fc1d682070a0e0dec2ce828304da02ac199c6b10d4221c2136c8630ad6200a0cdc00700de090400b819b0b1a14942898417083e09b41f680ff07520eb4103850706660bb408f807f025a07fa199cf3301720ccc4de898909390cce79980f707be3832176ce99028909b6032800700de09040cd80b91e66107c0ba83a901fd05d60318174833f09d413687f68207035c431856b033d0126024886481ff2adc07f829680df107c03740ab80a630e2041c7cf0fc21ef43eb87d905da040a037c007015600cc037808300b63844241856c810701bc0558509029a101c3f085690fa901be055805b055e001c041806f01aa1d54175833300ca0c8675683208667101c055432180b60abc019809107ca069c07c89d48157053405541ff83fe30e210bcc39042e07fa16dc783027d0b5e05f86a88157020c2c380070642020c29280ab05b601bc05c832705ae0ccc19a8345105a0d2c40843358f9e1f2c1a387e286672fe4284832e802f005c4bc432f8f9609d43e440ab8106161c03782d706420a2428480aa864f362c17e81c486431624041427184e21acc351887085b32ce4607422b9b7e26f423f806481571f4c3f183430f95020e11580ab01060b640448509029a1f5418bc55f0fb90b66115805b000e00cc0418e288157020c00380ab0455071e0e388488457020c0378509029a02e43ee822b1b160714182855d0fc102ae0198e1081070b6416b805b010a0f942418083029a142405542f9802e27d216cc2d900de0b5c06a805b010e0f947ce800703ee1d541758f2685930b244ce89870672265a179c6b10d6a26ba16cc00705ae00cc02d82d885d708744b742e98f063f0c18d42d9880e024216bc06f01ad0b4e16989cb0d6626aa169c6ad0d561a944d442c991ba230c19988b8856b0c9c45a88bf065a22da158c15f0e810abe30d835684e7141c06b819f107a09cc40d42898c06303a138c8410d3a2112134c0d31b1608fa126c2cd032207140e0423f87de15ac2b08868827f075c130859c80e704fc039832d067e2092115c7dd0ac21f220e2c3d3038a080a10ec393071e16720f0c48507c9071669b876882e71f3c3ee87d30bee0ba4158872d0f3a15243ef853f1b7e1f84359853080df0534037416b82d60c441e38b7f0eea2e020b5cb6719ba2efc3bb8cde82172dfc0858b8080df046c0b5806e8237096408d85a10f3105ae284800702e6016c040816b000e05cc0fa81b783b603aa0b9c007047606dc2c685250366071416d8172836f03d43d181f303070a5c0b9c28f01ff096c068406f8a1201bc6078f330172001c11d81730a4a03fc3058ead000e020431340ff8a1201bc60780b9000e08ec0db8e1d04b603fc3cc859d0f060cac0f0818307690786167816d01ba048a0b9c0b9000e08ec2c68173037a0c840fa832b036e0a2c70e419980c60fb453741759d220f92077c335114611dc44b40eb90a215ac2b3406f83323adc0cc800701d603bc0a4860d00de105c06881c5036e05d42c384010faa119c10e87db0922140c0f0421d89d213f41bc4199800e03ac29280ef00de046c799823b026202e43058ead0c4d05ae55786108263) (ReplayFast.packedGroup 6 0x3ccc2c6804900da03fc01981f5026204741d781690b3614a4731411d800e01242c685e902621e0c07f81f5083e144c20b841b009e0a3c2cb811d0342076c0d5c509029a1542098c00700323ccc07f81f50066163402485e90cee3e2c036841f08360eb45f2825501ba0aa409881f517ca09541d68ead14a63814692872708ca21cc07d41318262122c2de419f87da04c675686231e59037619180dc81ff001c00c8f330b1a01242f4867700da107c20b841b02ca102c07f87830262060c35f83af02d6096c704853b0f3e0b7c0b6814d0c5105ae20580d10b7d04c60248007036a069c74e86891c3e229c704813081ff3ccc20f858d000e01241d680ff036a069c74e86891c3e3d5c70480d102d503b602a80c10f4200cc16782e301da387c0d18dd0833b32e45a98cad13ca0c7a0cdc5b905b1064e0518599027e075c2a282cb0b9e35f20c7c193031d066601081730626127a0c7cbf904362d7a00cc0190092013c07285b7031d065e3cf844a832708641128b52831f132c65c417593f6331a0b9c441023105c634a8cfa82cb105c38e411b81a6213c42686a501cb19cc67d40198092001c02784170476163420f841b1e66144c292806d0bd21a346bd85dd023600cc0fa85070be603940b281690032166a0b4c0070476095414181d480331484294854503760b7c00c84731c3612720b2c2d319f634045be8cdb1a0e00b41fd8db881cb1e5410380e506d204766078b5f1996304c663802d13f636e208dc007082e012438e840b0476163420d841f0236382428385f30d123604498856b1371046e38e840b01a2046a037c18f00dd046e28385f3108d046607c847281cb1e5410381a080df303c5af8ccb1826331c0168db88093106c024404d870604fa024c06f009a012402d856d000e090401987090326118c08d40a5907a1acc431406380b60abc20380651fc1014e0b087fe809b001c024806f00a600cc02d8dc90b0e0abc203806502ea0f942318f8b0d0a0132029c049000e0b2c166803300b63724157840706410126003806f014a1b8c0318053009203841dc846707890126003806f00c602e412080a50092014c0c980e50232046e799858d0cbe09aa08cc24108da26f4101811881cb0294003806f04820acc7868063017a0b4420f80b90092014c0c981970b1a197c32785e708da0f942428f7900fe051406b8172814b01240318053083e02941c180e507721b0408640e5800e01bc03180b9064e0e0c024805304820acc180801701ae05943ff84db02c204fa052c007083e161c292805301ca119c08e800700de018c05c805302d226f406b8203048235f402b8c09023602920b4c21d0d0e139a08dc9bd1e660b942a587010b2e04fa072c053023a107c031806f0b0e001c12082b306e20da479980b90092014c0728f8b06320512072c0d7028a3de4243867900af015c35686b310dd015e42086a510850126031805300de001c02486e300ae03841dc83851bd1038617e80bc81bb05141b64057883e018c06b800700de090402486e301ca02e40298dd30326163432f864f0bce11b44de84e1043a015c0e282e502ba059202bc0531ba6001c0378063083e02e402482410b1a197c0c9864f0bce11b44de80d70dc6039420b857d017a0acc6b68f0d093a0f9422283ed01ba3024265805719c603846d340e58f2a08ac0de40dd81ba1ad4358884081bb03944314049800e01bc031841f0172014c12085250b0e03741c18327023626f4711820701ae0594534826102e2302402484fd17fd059603f81450c01046e233805281bb161c003806f0172014c6e9824108ce26f427084df043a1a0c6a382b3035606e471040ab8d560bca031c00700a602e420f81691e6601bc12081930156163414d865f0c9e179c23689bd0236018c172822101be110a055c00700a602e420f81691e6601bc2928587023602ac1d683a9040e018c0cd8a6d08ce088424989bd05ca037434184db1f16037c71740dd87523ccc4de82e50b0e107c0b2859d01e2057413f84431f160ccc50840ab8172001c12080ff015606cc1b880dd028905a6037805302d20eb432c8d3082d3001c03780530172046c7998241032605a42c6829b0cbe193c6bc85e708da26f427082e51d460574068807f028a155a0b4c00700de014c05c811b1e6609040c9852503320ea40cd8169033a1a0c2f382a908da078c2a585970521067679981d71c7a138a0b4c00700a63ccc03781990752066c70e811b0a4a081c05c807f028a1f846c9856b02d203c40f187c8833702e414180d1198a1e620ccc0070172046c799824101fe02ac0da81a71d3a03c407c84e082fb01941f1817482ef213c42386af1075042e0be817681573ccc05c80070482046c0f180fe80a7001c037824100a6193c2c3865901560d8c1bd81bd03ae167417e827f040502ae003806f0482014c32f85870cb2042c20f80ab1df60bac08d826882fb1ad4105417791ce1acc46740e58d66269a055c0531e6601bc2c3864f0cbe001c120819303ae039405c85e70156118c08c83d31b1628a478683e5090a0be422141198e4637dc0f040ab81ca001c037824100a6197c2c386590216107c06b8271181202ac41e82771035042e3ca862503790396029859d03ae3ccc03786590b0e193c32f841f000e064c027858f0536096412d80b91af2))) (q (ReplayFast.packedGroup 6 0x1ca048c41b083e001c042803300ae006402485e90b12185c34386831f1606840488feb02e6005c02a84bb076e0ee42cd805305fe0c8c045836f01760bb2048c007003201242f486870c2e02143418f8b0342015c29282070b12148420d841f0066013c0b4859b0a52076425d81bb05520bd41b0807f185e0774352856b1121023e11d858c810b015c0248007011e021402484170816001c02b8019070602442c6823b04820ecc180893281230e0c7998049082e102c20f800702ca14942f482070d063e2c230813104b638243cf82df059a042429d84db09410216024800700ae0214047c327047609fc0f68e5b0b19021602484170816107c003816500ae013c1c180850b1a08ec120813f1b5e046a042c049082e107c003816500ae1494103816a80af006415c805680db1a1c7568e051d05015e003806d083e023c01980190092013c799858d082e106c120805700aa22f404281a3035a275438081eb029a142404382e9056a05d405f4085809e012400c800700da107c20d858d0476015c04780e50482021404880a30f0621ec2cb878d0d72136c0a4860d0259024602a80330f2a11fc2488497056e1384211808a810b006402a88bd000e16341208f3300660244756819103ae09740e080210f061ae40744057800e01b42c6823b00323ccc20f808f0092013c042868701ba039407d81ef010e112c2a280570b9e189207dc04f0092001c036841f0b1a08ec072808f006601cc3ca815c81bb00cc06e81f7034627547028f571d0503760198104810b001c2c6823b0092013c0c980e480db023c00c8049000e03fc0368055117a00cc79985e90d0616247c581a1023a02147008a0c810b015445e8f330bd21a0c7c581a108c2162420f841b010a0374393843f0982041c3c685970355037600b830901f501b604780190092001c79985e900da1a0c7c581a10b12001c00c8f33009217a43418f8b083e03fc047804f023a0374072815d81aa015a06ec41b1e6617a43418f8b08c2107c0368033051e0a5c2cb8085035603740838a53055212140e8815d09c104763ca848b002e39e207fc01901fe023c02a88bd0836001c01980491e6617a420f86830b123e2c0d080911d5a0b340c88e630042118421f810681ff001c047801900923ccc2f4806d0d063e2c20f81a1009201b47998007011e00cc07f810581aa285207fc0071e6601242f4806d011e00cc11d828f083609542cb8ead1d063cb400e8faf0356076c0dd408f80920efc04740bf8296303430688c311ba0cb4466408f800e023c20f804902ca013c2c6823b017d023e047804902ca013c20f8589012602fe07280d710761ab44274093809238243448182811f01241df808f000e01240b2804f0126107c2c6823b035e06b46c5811b049a36fa049c08f009205940278fb50d12166c20f811b0502015c617408f800e0124047841f02ca163411d816c811f001c00c80491e6617a43418f8b0b12001c0248165009e023c20f87950306034c00b8e79185e121c0bb408f883e01240b2804f02360a3c12a879280330124003808f0476090408e803301fe00641c1855906bd01ce74582b7038212ec0c8844a80330064799811d011e001c0398dfb012602fc4ea808701d902fe00c80ff012602fc003811d0836023c03980550066090411d8243020a1b44249819781160286050850901d50416799847f0c3e124405a8677032e076c15b4093800e047400c841b011e01cc6fd8243047609041448f3300662a6c04981a3035a27540f580a10a120c6c15a409380e603fc4998007011e09040ed811d00aa001c019801901fe3ccc54d841b011e37ec024823b04820a2415b81c1097606442cc819f01421e0c1644073811e001c11d824100320a2408e809300e619fc73e4073803203fc047811d000e090c11d82410512024c06a8f3300660b6c03981ad020a08fa049c0070476090c06a81a70cfe1b34365859d092a0e2404981ad00e5069e003823b04860354799803304820b6c03981ad1429065e2558ea8823b001c04782410476090c00c811d1b1606b419381c505120c14365878301ae01ca08ec00700920594047823b048603fc20b840b01ae04720b6c0d3023b333c42440ff8b12023e00c8049000e106c2c6841f0bd23ccc03686771f1603fc08e81a102da023c35f83b1059a069a047c16d000e00642c68f33009201b42f486771f1604740d0841f0a4a106c04780bf032e182c0d3c79f0355065e0d081db08fe005c22141739f1e065a0b6c00700321634799804900da17a433b8f8b023a068401980ff083e05b435f86c1075638140d3808b01aa03ec00f8173087e127207dcf3300da06840198e0501161c9c25d8f8f0b360b9405d846501f5069e4008eac834300cc0fb81a7055627520b6c00700323ccc2c680490bd219dc7c5806d083e106c04780bf020e11e423f86d0820f110c15480dc820b125c3118dd0811f001c08e803301fe0064799858d009217a433b8f8b00da107c04780d500aa02440b686d1091211f4083810482db03540038f8b060e123c2418105888604141548ea702da1ea2047c033011e158c702411d809203fc00c858d082e102c0b285e9083e047435f83270263035c2df411d882e0124205816501fe107c2c68513009e035c41d881504ee32e46568cbd106a2baa07fc0070032) (q (ReplayFast.packedGroup 6 0x126111821080330b7c3384007882e013402b804f009201e400c80550d76016432c80071bf617a42cc8529011600cc22683b0809b013c024805700f2006402c80550d76013202ac41700ae02942e4808f00ae019c799800700fe07bc027804900f237ec75689d500aa006432c8073083e01640c780a50066194432b828900da021c06080ed02b6387c078860d02920694362406d9536154c294807480cf105c02b80a50b92013c02480790032015c32c800700e6107c02c818f014a01fc047806d09d2067432b865903ee019c06a8091038e022423c848501ea066c0a6808280db013c02480790032015c32b80590cb20a240368085014a1b3c3c1808f00ae29dc03f800703ee013c0248079014a1b3c33f8e0513aa01cc0f780330032196475680b5010e03d404940b58942154c07984ba814b001c03f808f03de00cc02c804f009201e400c80570ca2195c30a86c30d6e105c0528dfb00aa16742cc89d51d5a12ec29480df01f2387c22a849b010e273a052c04f009201e400c80570d6e1b0c02c80a51bca1a0409f40a5809e012403c80570032196402c841f0d6e1b0c32b80a5010a03540a685090fca1f543ed84c908fe1f62052c04f009201e400c80570cae0164039841f0cb20354048409389de1712048c14d0a120c5a047c4170117012403f8059009e01e402b801900e6107c045816508160372045cd8b07a61adc1828dbf1a6e07342cf407f80e601fc045808f000e015c027804900f2006432c841f0ca2195c02a803310f60fdc29481bf0576065a047c073083e016403f80d7047d022e02c8073083e01fc06a823e810b114467a407f809e012403c801900ae001c039865903b6023a036c39919e5016620f80070476013c02480790032015c328865900b21aec1d780730b3a09fc8024059800e08ec027804900f2006402b86490cb2195c0648f3300b237ec040825b1c12060c0e781f30a760b1c22c809080b3015c003823b00da3ccc20b804f009201e400c865900b2379433e85810b3214a47e28165081601fc1408e9d038e1b0c5f0405980ae001c11d806d009e012403c80190cb2195c04281f51f8a14a402c408580ae001c11d806d009e012403c80190cb2105c0b2840b00fe021404540918362052c1958c0c810b013c02480790032015c32c80070c92032411d86570d861adc2ce8281102a20c441d88470652304c60784eb199501fe0de81db126501b6003823b00ae01243f3806d0102024a036c007009e012403c80190476015c32c865700da07d414782550f3e06ac35b85e880df04ec719406d800e013c02480790032144c11d841700ae196432b8165081601b40d9868908a60344037406d800e08ec0c14057883e105c20d8007009e012403c801900ae01b403f8587070602fa03fc23b04b60e0c79986a701860a2c2c381bc80db015c027804900f20064003807f010a00cc2c3806d0b0e0242042c04f009201fc03c801900ae156c0b2840b01a621342c388490aca0c9c3fe407f80ae013c02480790032001c11d83831e6601fc01981f502d21a9c2cd8529037501fe027804900f2006402b855b02ca102c2c389330516071a036c1ef05fa01b412088c1050a0e1c03f859e80db02941b183830765015e20f84170836015c039804f009201e400c800701c200cc03680b5010a07bc0fb8055117a02d40198f3313aa3a8c3e68701010e154c294859701f2139a042c87b0a52162c0df406d81c20214027804900f2006400380e903de01b4120844b00ff358c2e785db0ccd01b600380e101d207bc027804900f200640398057010a02f47998033014a0694036808701ca09c4343868302f2079c03f855680db01cc0368007009202140278079003202f406a81c680db001c07080e903de07dc027804900f200640398057010a02f479983ed02e20354036827081d3001c027804900f20064039808501c202462c58090817b35e46c782cb017a17ec09f40e1810a01242058007009e012403c801900e602d40b280dd81ae071a05ac7951b1e023a042c0730092001c11d808503ea3f140de85290f2a21ea042c0571e66001c11d804f009201e4042825b1c12060c0e7859503e61f32042c049000e01cc11d840b009e059404280790032363c045c0d1038d02163f581bc80af107c20b841b0a0e015c042804f009201e400c808b01ca363c06e87b880eb01d4043819880af0214027804900f2006404585071b1e17cc02b40a5838614a4225408b8092021400381f5081601cc02780790032363c2a98d630bc2173c22a85070ce902160428073009e012403c8019000e107c04580a5016a039406e81d70b3215142e785db0cce130c3dc40dd9df60e4c1c882be816b107c120841b0c9e06f4072850703ce2a5c03f810a814b001c027804900f200643ca808f8b1606f2045c00700e6107c20b8085009e012403c8019011e035411f80330f2a35e474583070115024601987231bee15fc25d844a811f0594205816c810b01cc027804900f20064003823b051e1c8c6fb841f04b23bec2cc8183006612ea039c04f009201e42c3801880af039406a80a480330124003801900ae01cc33e83830bd21b8c047813f0a0602d2039c08500ae00640038091011e01cc02a88bd017f0edc07083b880e7001c0248057010a00cc048808f070616342888241050a) (ReplayFast.packedGroup 6 0x305401e81f5046e3a0c02b85b517bd00f601180070b62003c04080a50086000c5e6806b177200ac77786f30dda1c643b08eb717b229347ee4035801e008c00380a5010216c40218003179a016c20283e500d613e409b8a1b012e02e401a807503ea3a0c07e82251f621bc46ee818b072e0e745ef804b08c63c1423e803d0112148a03ac00f0046001c05280810b62010c0018bcd00b610141f2845700d613e409b8a1b017200d45dc8957045e1bac37886df1aae3adc0258bd9084a129403a808f14c613445ef84450c6e19bc1d3808b0d95029600780a5080a010c02d802307ca01ac09b84570bea16c400380b79d6e310a052c0030b6203a4011406b80d610542d8800f0046001c02d8405017e0f9405c80350b6a34a4025867f1c8101ae00180230b62001c20a8cfc80af003c40f8be4809711ac0254043801e02e40408023000e00d420a84190b622e2c5028b1d00863adc0618b9108ae11ac252820902ae1e0437f8f3b0b6a091c5cc859d0cfe012e0f880628087008c00384190209008e20a84170b52008c00182508047105c4f884170045010627980a48047008c2d888888047008c2d880410b52003c0408417026e016c2028bdd1a56040c1f24041883209ea01ec05b080a27da011ceb7001f16c40078ae10b52001c571800f8b72003a009c1610efd003e0078a51001e001c0d4400f80861074021841b0006042c05c806b0086004c01183fd0b622cc4621800f00ae3f4428987610dda3c4c09a8c1517ce14745fa829b007a312412d8a8f00b100f61fe8fd10ec230540148747079211142d688bb1895008e0098003004616c42d485b51a120b1468540238046004c021806b07fa02e42fe85b1007a16a427f80ff08ce1bec1c98a69016e368418884450a26312412d8a8f0cfa1a0c3e6829b02861994262403d8b62010c2d48b9701fe19f441540238006042c03583c3007a004c02180610b622cc42d48a13032a0084011825b0f3205843828501008216d46554041816e234a011c6dd1951004e021841d008601ac1fe80130046050400380c901a2010402585a91fa213cc3b08db70dda08547898299026a19845dd404b800e16a45ed404180520ff402082a7042a0df41e58513144e288400385a90b6a34b2011c04b0b62008a025c01300d60ff402085b1074a001c2d48a211725004e021806b00260ff420d8140802716c40098023963a001c38340138b62010c03580030b52012c02084290046004a025cb7b000e03ea021c043009616c407c8fa301e103e62d880430b523b2a076c0610efe038403d83eb0a5e387a028c0610efe01ec07b85551c3d01360a38ed08097012c00381070096001c03583fd008216c40118f4f048e01346f28a21188501362da8c4a80972214035804b0b5201041fe8a211889012e03585c300060ff42d48eeb185a053c5ac85b5189901160f68946808701ac01483fd0212163c00380f90b620504057825b01da01340288799029e13e409b8ef11dea0c4437986ef0de2012c206840f0e4a1b946ee8aad155638cc6de818503120024022804302020dcc6b3821280a3000c0288d02809b04242d880f1017201ac08480f901da0ff4003814104b616c401485fd0f32284c0a781610a7e07e47778ea306221bac37886ed05ce34f46ee8d570ec213e477a8189030210341cb83730d5a044c634804d148903b600385b1021e03b42128d20821f16c4003800319fa119c2da87ab1a5103e607c810980d609ec2e1810907fa10dc77a410987fa109c77a40ed81da3d743b086ed1b463c4a06ac51303921632059c721016502760018c2a80d701ac06a806b013a0422085c5b11855042600385b1082a30f2083c5b1175104162d880fa81f3001c1a0406b81f201aa07fc4ff0ca903ee0018b7881f302742d8841501f102fe30d80be81f3105c44440ed89e6348204ec09d01da03e4003887481f303b404e888281eb001c4f840f384c60faa076c09d01da001c52840ed813a105c436409d813a03b404e85d481db16c40038ae081bb100c0be40a5885200ac285400b8dee093c00582a0813b16a406e80ed014a03cc2e08fd5013a3112079c0a5000630b2052c0dd01da16c400380f100c23f5c07980f504b6029207acfd51721029620084f9084a3f443af86df08060292079c0f1000e096c778804b1faa310a025c4eb084a1bac37686df0ec2012c05240f1800603a2076c0ed01b9024611a809081db106406885b101da03c42148a0b166503c62148a0b000e13e4020800316f2100c2008a21108e2e44281882a81db2eac27c800301ca001c58e8ef10dda1d840038403080216d47ee884717be140c5ec40e9800e30aa072cbcf000e2f32070c06108d6119c03d40df8056365c7c940dd8b52308c06ac0070b623082064c4250191034e0018b7a819310a46f940c380b615b205fc61907d102f643c87b0816b128c250843d023102967b08a490f31024e7b08f8708c61932048c13b1f1a1e5a047c4a5026e13bc25e408b806a0f546b08dca811319ec36740878a26083a042c225021d01fe2da85a700fd020e5448fe880ff001c61b406f8c7a01ba03cc2c3171901d62668d590b4901ce2a3855280db047c0908359002d019e12f859280b317f452c405787fa20d2027c5e5009d006616a801880ab184c224404f8bae0f02026c50309c9)))) (q (q (ReplayFast.packedGroup 6 0x3a340b140d982c23a8c07c829b020101de08e8791018e03e40a7811100ee362406c81e903be0c3a08ac13701b904360b38640820f13bc0254105811e0a7c0b64101826605da079c06101e503f62f08f7a81cf188c38f40498296066c024404d883a0132047c5fd011d037e0158e02806300c408740dd9eb23c4a061c4b10185034609e8ed0818b096c7d080c513d601740af82f080630004068803081b70454767808480630004040803081a7061408540d1800e12fa067c10b025203e2061c11902362a2408940b381e20a7c06840af82b202dc003800f853e0462000c001001d02362d180fe806300c4081405b80fe05c2005c4170259000e20c812c800302342d18159083e042c000810f0006044c046841505c204b2001c001021e023469f8ef08003000c08c800101be00d2000c0b30226030c0598097015e016c2038eb71d06046c0c280fd0016000437e40c3816e04dc0978eb502b21be420b86ed1e2604b205fc41702b102ce20d80b302b10236001811880173bbc00586ea80eb144c802406b82f20a7c0b4405582ea0a7c04e404b82020a7c05f40318b560462004c0091b59004610d8025086212943ae8e4d0022092a001c00702b216cc0018102800b16bc069400380960154001800702b2001405c806b00620b4416e80dd011d00c605c8031033101ae09b8007031236640a78ddb0331009e01a8027021d00c601887aa80c7001c2d781728007046c0258003000e043c0128fd90df21bb40c4809a8007012c0028415030a015408d8063000602da031c0050812291c061400382ae025c00380031b31015600284150225012e0858419000900c6234803080930394020851f061a0122002c007025a00140ac403d80960422002c005007a0ffc2d781090cfa280408680b6807b001408d8ebf0df23f62002c005021d00c633e859d03ae34946b586230b9100160968005006200ce05b80cd02b100164f88031000a056405b803507e2063a002c033021605640678e27024e08e40fa83bd0062041405b8113085e15d428b83f1007a018c0bb863f044e161451d87870f121e2c0028d5f0ea21b6c3a48ddd041a257c79284a7078e091c29b805509660a340aa80e7030d018e06781f5101e066201ec575016e10bc08381f50172129420987530b5e3c94084853508a60a4401e8296809715d40ca4033883a042a018c10f025a056401983bb0062012c28b80971046018c119824480c716cc03a404b8062030c235846308ae126475b840700b60abc05c811b1486044c025819880af16bc02b404b80ca14146b5864b0d5100c608789f102b2030c23584071f3a019424c805b055e0f5c06d810b0062033c0258eff011a120c0358198806727c40ce810f0172025c057803300b607d415784071e0a1264061806300ca3e74741846b08fa01ac0cfc19902b1067608782ad019e042a0cdc63b0c7e0522044c5170a3202220ccc5af0211065e0c682230e290656113863b1475064e28c82231219063e111818d0a4d02ce21a824f0ae608a40028001016504be1278573045200147e48fb0804f146401381e50c89024e2fe8092801710d40054085825e0212027c5dd009d006616680188007000c1a4418b80061ce20c4c0030add036e00180da830b000c535418380061b9a0c0c00304c905f60018e6682f3000c68d41778006303a0bac003170905ce0018b8282e3000c5c3416d80062a7a0b5c003192d05a60018cf682cb000c68a415d800634720acc0031869052e0018d0e8293000c68941418006343209fc0031a3104c60018ce0825b000c60d411d800628c208dc003186504660018c368227000c618410f80062b72085c003165904260018c38820f000c5194105800628b2081c00317fd04060018d1681ff000c68840fb8006347a07cc00317c503d60018c6081e3000c63140e98006313a072c00318bd034e0018c6481a3000c62e40c9800633e205fc00319e902de0018c26814b000c644409d80062dca04ac00319e5023e0018a8c8117000c67d4089800631f203cc003192901d60018c6e80af000c64d40418006324a01ac00317dd00b60018b468047000c64c400f974a000e2d48003001e02042dc8034800701042d4800300ea001c2be8023001e2f1c01683fb011e2f5c666809501ca3adc064403580ea001c60340038082025c2d48035015e01d4003800f0006016c75b84071d0603f402b808f011212e478986f11bba3a1c62240578b5201d400380568007010400185a900ea001c0118cd907f638dc03c404180ea107c2d48075000e2cca01ac03501163c54020408b8b5201d40038041013a023c6508d2307f6022a04ec5a9000601d4003800f1d6e01e620d8cfe808300d42d4800300ea001c011800f19b2321475b804119d900d603a841f0b52001c0118b6f169a00d45c98079011f106c03a4035801e01d420f85a9000e00d2044c075000e13e42798d2280eb16e42d88c05001e01d425f82a50112003c2d88341019e0ab404e408b8a3a13b2044c00f097e16c45d480750b62003c21480030216022405b874909e60fec51f408980ea16c40ac8bf480eb16c40118c2080d735ac2c186ce80af008c6114043847a352201ec25503a900d675b80d2804700d407a8022806b008c003800f010202e402180970b62029450d8003179a101402d8065006a) (q (ReplayFast.packedGroup 6 0xb60008021001600243bf80cb0581008600580730042107c046402180aa0002005c00b000e006e004819e802f042408d86390225002e010841b000202e4022800b02c201d400b81f310c2006c00a805d024a0c541fa40178002058411b800900a60e3401681250036005c3c8900b0566094c53389cc80a7000403281610ff6058c273807308f601b402980a280db000411b8161013601b400b8353014501b600081610012048409280171c8a028a032c00100ea058411b800901720194273846901363a74036835d06ca005c092409b8002095c1d18315072901960008161071a037c13340598002284c0b187af0f31002e004800b029201fc032400b80623bc4375810f0186002a022c05900ca011400540598002002402c81610136027412b8253015601840b18eb11d6502ae00080590136027405880ab0ff502c6000825700120e343458267124a17342ed827d0a5a163408740ab800201cc04e825304ae058403a80b909ce11a423c847b05ca0ea4055827d04e102ae000845f0156006c43087a481570494088811e813b00040b080090f321e44039801b024a047c029838d06ba0d6c22f87fb08f6139a04dc001012e060414f8077021d0166010805900150086010808d8b5e169c0bc40738002002403980fa8043002401080fa811302ac16940878002034c0b08177104e0e74112863d069d01d6082800080df009409d829d00de0572039c29f01150196046814a8043168c0ae400980121074010402b80d6168c06680c88043042c0108009082a04b408081588043106c004401381ba05aa004c001004200240b085031b2602ba004c013021600240968021006200ac02c814b022a05aa02cc3bd0062001c0228ef10dd61bbc3a48e2d00f20a84011404580621b74020402b80020024096808f0042004c05c803100b2052c003823b07fe01cc015879902b6057c74e828f17ca0ebc0bb8045026a173403a831080b300040408031001204b401480130842001c11d805900961c7408384a5026e035418840598002004c0048421047602e40478031025a00ac3cc815b02be3a741478be5075e05dc09a80450b9a021c8024045863a205c0a681228057000411d80b9000e095c129802b0a8635742ed8e35063a00b474e8d6b052e1c8c05d8278805b00040ad88a680570004129825700c202c41f5846b024d008600480130afa1082004c0010026022450380bf005a0084004803107f2027404a80a5026e07940154021800200b400980bf00420224503825b011e02e401780650f32115c23580591ad6053c311810b00620094114809b0de61c640228193008101161148031004a026c3798719008a02b60c98078808b08a4018802501361bc46ab86eb0dbe129409b84ef14c6135431b898a805b0004010808904b6023c00980b9005a01840178065056211ac02c8d6b1d3a188c55b80ac805b004c0858001011202fc0108a07006200940168141012a0fe42158e070dd61bbc3a886e51dbe3df2016c001140e00c409b8045005a13bc08d40459de21bc46ab8445069a046a016c00104b6370c28983311c1205dc344880c804300040448a07000e004c01883ed08060084004816b03ca0282004c02d04520022016c031013a00b402381e500890026000803100123754375875103ca01e4052804708561fc41ed4009806208a46ea86ef0dca1cbc0528519001102860b9814b02d21a647784045808a02740cb802c808b37346ff8a748043000404480b504b6023c05c8021008a02841d781f3051d028600084590a75011601d83cf008900860008089011e02e4062803b016a096c0098237050e0284166805f032214ec01081170a120f3c0db81c081430004044808f0172031414382370076100c0098e090f3e14a40e081db014102d66fd80008113105c0874073800203fc14f8094807f00fc0b54027800200c409680cb0112009c1ff8848804f1f7441f817f02f6217c24987c280270004065841f0172004c04780e7083202f40608d6b004e000406582390e76035a013c0010102140c0ac808f017235ac05a83bb05ca188c03980b11e063c3c2ed86910d9618dc0134073881601ca073c001011e032c20f80b901023874700825b0f4e03144f5863108b20a5411e82f702ee1064205871d077605640448995134a0cfc013408f8002023c14f87ed02d901ae03580008027106400940b58002020412b83a7150d004e000841f025e032c05c8081002602f406080b51ad6095c14a8293047235c2060c0010196006205ec0010196030205ac001019602e40408d6b05ca188c07386cf0c5e02f40938fa11c3a096c0628015003a0a5479080b4817b000449288070179004e00080b90102102c03080131c3a006406087a1024d04be2e585d314ee05444a4412785ca35ac3118e3a823b04e41fc82350d36158419840c1800201740ad80c082230d74724410f9ee20562080ce9b006103ce5258da4801308cc0128ef91a76002437740df824a006c805402b845200ac28c8d3901bd035e74e829680d3058403487fa80ef000404780b71d6e119c20f80d300ee035c07940d38962034a03bc07701b3107c08540779faa04b475b810f01ba00d475b810f1de21bac69e8fd5025a29141f68da1088e0c4428a851b0a26018423383eb0bb2046403b82531e1e095c2ed80d91b26) (ReplayFast.packedGroup 5 0x11c1fc8e5703ca04c420a80a08037000c11480311baa1bcc38c80310326015a00cc00100161a0c704825b1bca019c04780b90102002416f82cd00be14fc0e9853d0a76136c26e80190bce00842ff801b00020204580849a8043000404780b90016020412d82cd00ce14ec26e84db00422c0425040218002023c05c8e090016020412d8de5059a14fc033853b0032074c02f82df0012006e20583d101c5006626e84db0ba235f458084c10942113c205400b8002096c2ce400381b2042c20e80010196000c004801b004201443bf800b003202e403087a1067a01ec6978fa3010208042a185cf0bb60af419180a9014e009c0bb818b1bce03ba013c0010196010c331836e804300047d180cb0012009a001c0010042006c04780b90062000c20c87bb025a1cfc03580290066288a001c0010036023c06580b90012000c03587a71fae3804005805d043a0b92001c021003600b439f8003004600a401880330e8a354c1f980b680670ef44c640238002008c14f80a4805b000400d808f019602e4004808104b61e9c0168fd68043000400d808f019602e4004808102ca0084025825b0f4e3f5c3dd802d9c02002c02e82e5137e2a1a010c001019600247d18021004f00dc076402180021dfc030807b01ee3d841f68f03048e01e4028897b007204b200dc001011e032c05c80090e02043400c82e50042006c0bb841d0af208f41d48419052e0bdc18183050776009c030877f01c23acc2e785db01fa0c8c0b7862c804f000404082050cd1006e0008009064a01340108159006a006c01482310062063418680268053000400480b28037000411880cb001200c478182470b4603c40958a610035009e38b8192804300047d1808108321c74205812d0196006404780b904b61eec0108177058a0024018841d0092062c0a38533147a00fa010c0010196020411e863080371c4c0c9400b859e3a52004c00b0042006c004805a80170004013800b02ee002401880250052001c096813501321bc46ee802d029e058474d815d04920592016c0010052001c013812d04b61e6401940298012042403f808c804f105420b800100160084004802709d201a42f94027800200840058177001200c401385a30052052407d81710122047412d84a501162aa409f40298b5e009e0058177004217ac004803102e605740a5802500de026425286f302ca1cf40434021883e05640188419025a00a4005800902ee0ffc28b803c80170004010800b01963f5c09e823d1f3d002e005800902e2018c010c001017201d40108061005a056c022841f0196106409e80d11c1605641dd83a9004d011600580090581))) (q (q (ReplayFast.packedGroup 4 0x1bcc37587251a7a000428980030062009400480770a3a03a402080db0b7605da00cc003006200941e5874f0dea005404c400f800229141f68003012e0024541800f0a26033c188400f800208ec2c681bd0f460a5c14780bb1b26140c02c400b80020014007812d000a00a4001802b006204a400580dd0045002e00586f11aae1bbc3a486eb1a7a1bcc3928003047600642c68637003a05dc2dd8e35012a367c045401d800200c400180250d1e297c06d40198002000c0408031004a144c38e83ca802b000c04b800901a604a4009c41b01c9002e49b8002800b000412d80070006025c704800b0032004c00285130f3e14343cc8fd5148a14ac26d812d1ade0fb42108f470621004e000825b011e02e403380190f9a002c3418e091bca001c0018097003e00742878529018e3dbc2338a4509b604b41f6842100e2013c0ae85e70c42373c32e82ff01110016000825b011e02e403380190f9a001c0188003004a025c004800503e60a6c0098177030605f400a803b013e031c09686f30dd6053c3928d3d0036021407a401b8202000a009c003012e00240df81c1046e0bec0c1814301d50016000825b1bca001c0048013000a03d2009c0010062000c003825b1bca04a400d8fd5148a04b41f680710025006e0038003012e00c400d816902d6) (ReplayFast.packedGroup 3 0x1bcc38c8005015900060878005023600040878031000604a401280990de2355c3758d3d0de61c94002825b0172025c0048153045a0c2c00d812d0aea0d9c5078177016e08dc01784030f3210542358017028a26fc049836c801700242d1800b082e03d400080030032002c7ea85a30062009400781648017000c2d1803101720094004800b0026059400780f48027163c05c800b025a005400986eb0836030c0a040158006002449b80f8802704b400a80030012020c00940198002168c0574015800600c4012800f8aee04a4079400b800a04b4005810f0002001452283ed00c20f5c0018031004a003c00c80150132)) (q (ReplayFast.packedGroup 2 0x2403b4005800a042a001c001083e042c00581130006000400380310236004408c400b88360002004c07d0005001620f8001800227c2001c1030003002407c8001000e002c08c400182b2000c0948031004a02640878001000a295400686f30e32062401a8031000600946a840058062000c09480250132) (ReplayFast.packedGroup 0 0x1401880010016001c00181130232))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23671 : (runProg 6 (evenMask 217) (s23671,get4 s23671 0) p23671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h38 h52 h56 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4791 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1039 u116 116),Z6078,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u52 Z1837 52),(R (R Z7232 u10 10) u74 74),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u121 Z2976 121)⟩,⟨⟨Z183,Z5075,Z183,Z183⟩,⟨Z1233,Z6551,Z1233,Z1233⟩,⟨(R u108 Z2258 108),Z7526,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3247⟩,⟨⟨(R u16 Z582 16),Z5219,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1427 91),(R Z6848 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2464,Z7786,Z2464,Z2464⟩,Z3432⟩,⟨⟨(R u16 Z796 16),Z5579,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u91 Z1580 91),(R Z7011 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u56 Z2768 56),Z3757⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4811 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1101 21),(R (R Z6178 u10 10) u74 74),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R u102 Z1957 102) u104 104),(R (R Z7254 u10 10) u74 74),(R (R u102 Z1957 102) u104 104),(R (R u102 Z1957 102) u104 104)⟩,(R u108 Z3094 108)⟩,⟨⟨Z287,Z5099,Z287,Z287⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6653,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2274 108),Z7555,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u56 Z3272 56)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z5337,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R Z1498 u85 85),Z6900,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2574,Z7834,Z2574,Z2574⟩,Z3519⟩,⟨⟨Z908,Z5678,Z908,Z908⟩,⟨Z1628,(R (R Z7043 u10 10) u74 74),Z1628,Z1628⟩,(R (R Z2858 u103 103) u117 117),Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4856 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1139,(R (R Z6225 u10 10) u74 74),Z1139,Z1139⟩,⟨(R u121 Z2106 121),(R (R Z7282 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3179⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z5127,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u27 Z1367 27),Z6721,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2355 u38 38),Z7673,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3300⟩,⟨⟨Z707,Z5388,Z707,Z707⟩,⟨Z1514,Z6947,Z1514,Z1514⟩,(R Z2641 u116 116),Z3619⟩,⟨⟨Z933,Z5786,Z933,Z933⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7131,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 Z2918 57),(R Z4741 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4884 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1195 u85 85),(R Z6370 u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2197 108),(R Z7374 u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3204⟩,⟨⟨(R u65 Z450 65),Z5163,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1391 91),(R (R Z6761 u10 10) u74 74),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z7745 u104 104),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3351⟩,⟨⟨Z765,Z5453,Z765,Z765⟩,⟨Z1538,Z6986,Z1538,Z1538⟩,(R u56 (R u52 Z2660 52) 56),Z3690⟩,⟨⟨(R u52 Z1002 52),(R (R Z5962 u10 10) u74 74),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1801,(R (R Z7177 u10 10) u74 74),Z1801,Z1801⟩,(R u121 Z2942 121),(R Z4765 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4796 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 Z1051 21),Z6096,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u108 Z1859 108),(R (R Z7237 u10 10) u74 74),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2980 121)⟩,⟨⟨Z187,Z5081,Z187,Z187⟩,⟨Z1241,(R Z6569 u104 104),Z1241,Z1241⟩,⟨(R u108 Z2262 108),(R Z7531 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3258⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5283,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1446,Z6872,Z1446,Z1446⟩,⟨Z2488,Z7794,Z2488,Z2488⟩,Z3463⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5590,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u91 Z1590 91),Z7022,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u102 Z2798 102),Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4828 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1105 21),(R (R Z6194 u10 10) u74 74),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1962 37),(R (R Z7259 u10 10) u74 74),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u102 Z292 102),Z5105,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6672,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),Z7564,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3277⟩,⟨⟨(R u16 Z673 16),Z5354,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1502,(R (R Z6906 u10 10) u74 74),Z1502,Z1502⟩,⟨Z2587,Z7841,Z2587,Z2587⟩,Z3539⟩,⟨⟨Z914,Z5735,Z914,Z914⟩,⟨Z1643,(R (R Z7050 u10 10) u74 74),Z1643,Z1643⟩,(R u56 (R u52 Z2865 52) 56),Z3873⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4862 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1151 21),Z6245,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2134,(R (R Z7290 u10 10) u74 74),Z2134,Z2134⟩,Z3186⟩,⟨⟨Z380,Z5135,Z380,Z380⟩,⟨(R u91 Z1378 91),Z6728,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2388,Z7691,Z2388,Z2388⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z721 u80 80),Z5409,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1519,Z6953,Z1519,Z1519⟩,(R u56 (R u52 Z2648 52) 56),Z3635⟩,⟨⟨(R u27 Z941 27),Z5816,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1734 u38 38),Z7136,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2929 57),(R Z4752 u8 8)⟩⟩,⟨⟨⟨Z150,(R Z4891 u8 8),Z150,Z150⟩,⟨Z1201,Z6396,Z1201,Z1201⟩,⟨(R u108 Z2203 108),Z7396,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3208⟩,⟨⟨(R u91 Z541 91),Z5176,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),Z6803,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2435,Z7758,Z2435,Z2435⟩,Z3359⟩,⟨⟨(R Z771 u80 80),Z5470,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1548,Z6995,Z1548,Z1548⟩,(R u56 (R u52 Z2664 52) 56),Z3708⟩,⟨⟨(R u52 Z1009 52),Z5990,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1815 u97 97),(R (R Z7203 u10 10) u74 74),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u57 Z2947 57),(R Z4774 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4800 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6113,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1885 37),(R (R Z7242 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z191,Z5086,Z191,Z191⟩,⟨(R Z1250 u120 120),Z6596,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2266 108),Z7538,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3263⟩,⟨⟨(R Z640 u5 5),Z5317,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1467 21),Z6889,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R Z2537 u97 97) u117 117),(R Z7806 u104 104),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3475⟩,⟨⟨(R u65 Z859 65),Z5596,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),Z7028,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u56 Z2808 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4839 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1113,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1113,Z1113⟩,⟨(R u37 Z1972 37),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5113,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1331 u10 10),Z6688,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2329,Z7646,Z2329,Z2329⟩,(R u56 Z3281 56)⟩,⟨⟨Z680,Z5375,Z680,Z680⟩,⟨Z1506,(R (R Z6914 u10 10) u74 74),Z1506,Z1506⟩,(R Z2591 u116 116),Z3575⟩,⟨⟨Z923,Z5751,Z923,Z923⟩,⟨(R Z1653 u80 80),Z7086,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u56 (R u52 Z2871 52) 56),Z3879⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4869 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1173,(R Z6261 u104 104),Z1173,Z1173⟩,⟨(R u108 Z2154 108),Z7319,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3195⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5145,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u91 Z1382 91),Z6737,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2403,Z7724,Z2403,Z2403⟩,(R Z3316 u120 120)⟩,⟨⟨(R u16 Z726 16),Z5417,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1525,Z6972,Z1525,Z1525⟩,(R u56 (R u52 Z2652 52) 56),Z3642⟩,⟨⟨(R u91 Z973 91),Z5866,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u102 Z1751 102),(R Z7146 u104 104),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u121 Z2933 121),(R Z4756 u8 8)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4902 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u56 Z1210 56),Z6469,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2214,Z7506,Z2214,Z2214⟩,Z3219⟩,⟨⟨(R u91 Z550 91),Z5185,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),Z6833,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2443,Z7767,Z2443,Z2443⟩,Z3376⟩,⟨⟨(R Z775 u80 80),Z5500,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1552,Z7000,Z1552,Z1552⟩,(R u52 Z2671 52),Z3742⟩,⟨⟨Z1021,Z6021,Z1021,Z1021⟩,⟨(R u52 Z1821 52),(R (R Z7209 u10 10) u74 74),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z2951 57),(R Z4782 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4805 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1097 21),Z6145,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u102 (R u101 Z1938 101) 102),(R (R Z7247 u10 10) u74 74),(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5091,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1254,(R Z6618 u104 104),Z1254,Z1254⟩,⟨(R u108 Z2270 108),(R Z7544 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3267⟩,⟨⟨Z647,Z5326,Z647,Z647⟩,⟨Z1483,Z6895,Z1483,Z1483⟩,⟨(R u52 Z2554 52),(R Z7811 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3495⟩,⟨⟨Z901,Z5661,Z901,Z901⟩,⟨(R u16 Z1614 16),Z7035,(R u16 Z1614 16),(R u16 Z1614 16)⟩,(R (R (R Z2853 u103 103) u117 117) u120 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4847 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1133,(R (R Z6214 u10 10) u74 74),Z1133,Z1133⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R (R Z7271 u10 10) u74 74) u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3172⟩,⟨⟨Z332,Z5117,Z332,Z332⟩,⟨Z1355,Z6713,Z1355,Z1355⟩,⟨Z2345,(R Z7652 u104 104),Z2345,Z2345⟩,Z3293⟩,⟨⟨(R u16 Z687 16),Z5380,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1510,(R Z6924 u104 104),Z1510,Z1510⟩,(R u52 Z2600 52),Z3596⟩,⟨⟨Z929,Z5771,Z929,Z929⟩,⟨(R Z1657 u80 80),Z7092,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u56 (R u52 Z2878 52) 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4876 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1183,Z6285,Z1183,Z1183⟩,⟨(R Z2193 u44 44),Z7357,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3199⟩,⟨⟨(R u1 Z417 1),Z5152,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1387 91),(R (R Z6752 u10 10) u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2408,Z7739,Z2408,Z2408⟩,Z3326⟩,⟨⟨Z750,Z5441,Z750,Z750⟩,⟨Z1533,Z6979,Z1533,Z1533⟩,(R u52 Z2656 52),Z3661⟩,⟨⟨(R u91 Z982 91),(R Z5922 u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1787,Z7164,Z1787,Z1787⟩,(R u121 Z2938 121),(R Z4760 u8 8)⟩⟩,⟨⟨⟨Z176,Z5066,Z176,Z176⟩,⟨(R Z1222 u8 8),Z6534,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2254 108),Z7516,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3240⟩,⟨⟨(R u91 Z558 91),Z5193,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),Z6843,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u16 Z2450 16),(R Z7774 u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3384⟩,⟨⟨(R u16 Z784 16),Z5509,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u27 Z1564 27),Z7006,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u37 (R u21 Z2719 21) 37),Z3750⟩,⟨⟨Z1032,(R (R Z6036 u10 10) u74 74),Z1032,Z1032⟩,⟨(R u52 Z1828 52),(R (R Z7227 u10 10) u74 74),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z2956 57),(R Z4787 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4792 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1040 u116 116),Z6090,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1846 108),(R (R Z7233 u10 10) u74 74),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2977 121)⟩,⟨⟨Z184,Z5076,Z184,Z184⟩,⟨Z1235,Z6562,Z1235,Z1235⟩,⟨(R u108 Z2259 108),Z7528,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3251⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z5228,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1428 91),Z6850,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2467 108),Z7788,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3441⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5584,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u91 Z1584 91),(R Z7013 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2771,Z3773⟩⟩,⟨⟨⟨Z35,(R Z4812 u8 8),Z35,Z35⟩,⟨(R u21 Z1102 21),(R (R Z6185 u10 10) u74 74),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1959 37),(R (R Z7255 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u102 Z288 102),Z5100,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6665,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2275 108),Z7556,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u56 Z3273 56)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5338,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1499 u85 85),(R (R Z6901 u10 10) u74 74),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2577,Z7835,Z2577,Z2577⟩,Z3521⟩,⟨⟨Z910,Z5705,Z910,Z910⟩,⟨Z1634,(R (R Z7044 u10 10) u74 74),Z1634,Z1634⟩,(R u56 (R u52 Z2860 52) 56),Z3862⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4857 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,(R (R Z6226 u10 10) u74 74),Z1140,Z1140⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7284 u10 10) u74 74),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3180⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z5128,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u27 Z1368 27),Z6722,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u102 Z2369 102),Z7675,(R u102 Z2369 102),(R u102 Z2369 102)⟩,Z3302⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5389,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1515,Z6949,Z1515,Z1515⟩,(R Z2642 u116 116),Z3620⟩,⟨⟨Z934,Z5808,Z934,Z934⟩,⟨Z1712,Z7132,Z1712,Z1712⟩,(R u57 Z2924 57),(R Z4745 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4886 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1196 u85 85),Z6377,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2198 108),(R Z7375 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3205⟩,⟨⟨(R Z455 u74 74),Z5165,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1392 91),(R (R Z6762 u10 10) u74 74),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z7747 u104 104),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3352⟩,⟨⟨Z766,Z5461,Z766,Z766⟩,⟨Z1539,Z6990,Z1539,Z1539⟩,(R u52 Z2661 52),Z3691⟩,⟨⟨(R u52 Z1004 52),Z5965,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R Z7180 u10 10) u74 74) u104 104),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 Z2943 121),(R Z4766 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4797 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6098,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7238 u10 10) u74 74),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2981 121)⟩,⟨⟨Z188,Z5082,Z188,Z188⟩,⟨Z1244,(R Z6570 u104 104),Z1244,Z1244⟩,⟨(R u108 Z2263 108),Z7533,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3259⟩,⟨⟨Z618,Z5305,Z618,Z618⟩,⟨Z1447,Z6873,Z1447,Z1447⟩,⟨Z2511,Z7795,Z2511,Z2511⟩,Z3469⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5591,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u91 Z1591 91),Z7024,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u102 Z2799 102),Z3814⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4831 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R (R Z6198 u10 10) u74 74),Z1107,Z1107⟩,⟨(R u37 Z1969 37),(R (R Z7262 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u102 Z293 102),Z5108,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1307,Z6677,Z1307,Z1307⟩,⟨(R u37 Z2287 37),Z7565,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u16 Z674 16),Z5360,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1503,(R (R Z6907 u10 10) u74 74),Z1503,Z1503⟩,⟨(R Z2588 u116 116),Z7846,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3550⟩,⟨⟨Z918,Z5736,Z918,Z918⟩,⟨Z1645,(R (R Z7051 u10 10) u74 74),Z1645,Z1645⟩,(R u56 (R u52 Z2866 52) 56),Z3874⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4863 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1152 21),Z6249,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7291 u10 10) u74 74),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,Z3187⟩,⟨⟨Z382,Z5136,Z382,Z382⟩,⟨(R u91 Z1379 91),Z6729,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2389,Z7699,Z2389,Z2389⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z722 u74 74),Z5410,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1520,Z6954,Z1520,Z1520⟩,(R u52 Z2649 52),Z3637⟩,⟨⟨(R u27 Z945 27),Z5850,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1735 u38 38),Z7139,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2930 121),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4892 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1202,Z6449,Z1202,Z1202⟩,⟨(R u108 Z2205 108),Z7502,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3209⟩,⟨⟨(R u91 Z544 91),Z5177,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),Z6820,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2437,Z7760,Z2437,Z2437⟩,Z3372⟩,⟨⟨(R Z772 u80 80),Z5471,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1549,Z6996,Z1549,Z1549⟩,(R u56 (R u52 Z2665 52) 56),Z3716⟩,⟨⟨Z1010,Z5994,Z1010,Z1010⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7204 u10 10) u74 74),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u57 Z2948 57),(R Z4776 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4801 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6121,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7243 u10 10) u74 74),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z192,Z5087,Z192,Z192⟩,⟨(R Z1251 u120 120),(R Z6605 u104 104),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2267 108),(R Z7540 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3264⟩,⟨⟨(R Z642 u5 5),Z5318,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1470,Z6890,Z1470,Z1470⟩,⟨Z2541,(R Z7807 u104 104),Z2541,Z2541⟩,Z3488⟩,⟨⟨(R u65 Z866 65),Z5606,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1598 91),Z7029,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u56 Z2811 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4840 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1114,Z1114⟩,⟨(R u37 Z1973 37),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5114,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1344,Z6702,Z1344,Z1344⟩,⟨Z2330,Z7647,Z2330,Z2330⟩,(R u56 Z3282 56)⟩,⟨⟨Z681,Z5376,Z681,Z681⟩,⟨Z1507,(R (R Z6915 u10 10) u74 74),Z1507,Z1507⟩,(R Z2593 u116 116),Z3589⟩,⟨⟨Z924,Z5752,Z924,Z924⟩,⟨Z1654,(R Z7087 u104 104),Z1654,Z1654⟩,(R u56 (R u52 Z2872 52) 56),Z3880⟩⟩,⟨⟨⟨Z113,(R Z4873 u8 8),Z113,Z113⟩,⟨Z1180,Z6269,Z1180,Z1180⟩,⟨(R u108 Z2155 108),Z7347,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3196⟩,⟨⟨(R Z402 u104 104),Z5146,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u91 Z1383 91),Z6738,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2404,(R Z7733 u104 104),Z2404,Z2404⟩,Z3317⟩,⟨⟨(R u16 Z728 16),Z5428,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1527,Z6973,Z1527,Z1527⟩,(R u56 (R u52 Z2653 52) 56),Z3644⟩,⟨⟨(R u91 Z977 91),Z5872,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u102 Z1755 102),Z7158,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u121 Z2935 121),(R Z4757 u8 8)⟩⟩,⟨⟨⟨Z172,Z4966,Z172,Z172⟩,⟨Z1212,Z6473,Z1212,Z1212⟩,⟨Z2222,Z7509,Z2222,Z2222⟩,Z3233⟩,⟨⟨(R u91 Z554 91),Z5190,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),Z6839,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u16 Z2444 16),(R Z7770 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3378⟩,⟨⟨(R u16 Z778 16),Z5506,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u27 Z1554 27),(R Z7001 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u37 Z2703 37),Z3743⟩,⟨⟨Z1026,Z6022,Z1026,Z1026⟩,⟨Z1822,(R (R Z7210 u10 10) u74 74),Z1822,Z1822⟩,(R u57 Z2952 57),(R Z4783 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4806 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1098 21),Z6160,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u102 (R u101 Z1939 101) 102),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5092,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6620 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2271 108),(R Z7545 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3268⟩,⟨⟨Z656,Z5328,Z656,Z656⟩,⟨(R Z1494 u85 85),Z6896,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2555 52),(R Z7815 u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3496⟩,⟨⟨Z904,Z5669,Z904,Z904⟩,⟨(R u16 Z1620 16),(R (R Z7039 u10 10) u74 74),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4849 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1134,(R (R Z6221 u10 10) u74 74),Z1134,Z1134⟩,⟨(R u57 Z2067 57),(R (R Z7278 u10 10) u74 74),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3173⟩,⟨⟨Z334,Z5121,Z334,Z334⟩,⟨(R Z1356 u74 74),(R (R Z6714 u10 10) u74 74),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2348,Z7654,Z2348,Z2348⟩,Z3294⟩,⟨⟨Z691,Z5381,Z691,Z691⟩,⟨Z1511,Z6926,Z1511,Z1511⟩,Z2632,Z3602⟩,⟨⟨Z930,Z5774,Z930,Z930⟩,⟨(R Z1658 u80 80),Z7126,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u56 Z2879 56),Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4880 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1184,Z6289,Z1184,Z1184⟩,⟨(R Z2194 u44 44),Z7361,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3200⟩,⟨⟨(R u1 Z424 1),Z5154,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1388 91),(R (R Z6755 u10 10) u74 74),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2418,Z7740,Z2418,Z2418⟩,Z3340⟩,⟨⟨Z761,Z5443,Z761,Z761⟩,⟨Z1534,Z6980,Z1534,Z1534⟩,(R u52 Z2657 52),Z3663⟩,⟨⟨Z985,Z5946,Z985,Z985⟩,⟨Z1788,Z7165,Z1788,Z1788⟩,(R u121 Z2939 121),(R Z4761 u8 8)⟩⟩,⟨⟨⟨Z178,Z5072,Z178,Z178⟩,⟨Z1228,(R Z6537 u104 104),Z1228,Z1228⟩,⟨(R u108 Z2255 108),Z7522,(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3241⟩,⟨⟨Z560,Z5198,Z560,Z560⟩,⟨(R u91 Z1424 91),Z6845,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u16 Z2451 16),(R Z7775 u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3385⟩,⟨⟨(R u16 Z789 16),Z5510,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u27 Z1565 27),Z7007,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 (R u21 Z2720 21) 37),Z3752⟩,⟨⟨Z1036,Z6058,Z1036,Z1036⟩,⟨(R u52 Z1830 52),(R (R Z7228 u10 10) u74 74),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z2973 121),(R Z4788 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4793 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1041 u116 116),Z6092,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1848,(R (R Z7235 u10 10) u74 74),Z1848,Z1848⟩,(R u121 Z2978 121)⟩,⟨⟨Z185,Z5078,Z185,Z185⟩,⟨Z1238,Z6564,Z1238,Z1238⟩,⟨(R u108 Z2260 108),Z7529,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3252⟩,⟨⟨(R u108 Z600 108),Z5233,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1429 91),Z6869,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2473 108),Z7789,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3443⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5587,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u91 Z1585 91),(R Z7014 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2778 u38 38),Z3799⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4826 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1103 21),(R (R Z6186 u10 10) u74 74),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1960 37),(R (R Z7256 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u102 Z289 102),Z5101,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6668,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),Z7558,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u56 Z3275 56)⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5340,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1500,(R (R Z6903 u10 10) u74 74),Z1500,Z1500⟩,⟨Z2585,Z7836,Z2585,Z2585⟩,Z3524⟩,⟨⟨Z911,Z5711,Z911,Z911⟩,⟨Z1636,(R (R (R Z7045 u10 10) u74 74) u104 104),Z1636,Z1636⟩,(R u56 Z2863 56),Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4858 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u85 85),(R (R Z6227 u10 10) u74 74),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2117,(R (R Z7285 u10 10) u74 74),Z2117,Z2117⟩,Z3181⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z5131,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u27 Z1369 27),Z6725,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2378 u109 109),Z7685,(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3303⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5403,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1517,Z6950,Z1517,Z1517⟩,(R Z2644 u116 116),Z3632⟩,⟨⟨Z935,Z5814,Z935,Z935⟩,⟨Z1726,Z7134,Z1726,Z1726⟩,(R u57 Z2925 57),(R Z4748 u8 8)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4887 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1197 u85 85),Z6383,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2200 108),(R Z7376 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3206⟩,⟨⟨Z512,Z5171,Z512,Z512⟩,⟨(R u91 Z1393 91),Z6796,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2433 u103 103),Z7754,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3353⟩,⟨⟨Z768,Z5462,Z768,Z768⟩,⟨Z1545,Z6992,Z1545,Z1545⟩,(R u52 Z2662 52),Z3692⟩,⟨⟨(R u52 Z1005 52),Z5973,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7182 u10 10) u74 74),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u121 Z2944 121),(R Z4767 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4798 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z6101 u10 10) u74 74),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1879 37),(R (R Z7239 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z189,Z5083,Z189,Z189⟩,⟨Z1248,(R Z6572 u104 104),Z1248,Z1248⟩,⟨(R u108 Z2264 108),Z7534,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3260⟩,⟨⟨Z621,Z5312,Z621,Z621⟩,⟨(R u21 Z1455 21),(R (R Z6884 u10 10) u74 74),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2516 121),(R Z7803 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3470⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5592,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1592 91),Z7025,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R Z2801 u117 117) u120 120),Z3816⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4836 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1109,Z1109⟩,⟨(R u37 Z1970 37),(R (R Z7263 u10 10) u74 74),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3123 57)⟩,⟨⟨(R Z294 u69 69),Z5110,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1329,Z6679,Z1329,Z1329⟩,⟨(R u37 Z2290 37),Z7643,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u16 Z675 16),Z5361,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1504,(R (R (R Z6909 u10 10) u74 74) u104 104),Z1504,Z1504⟩,⟨(R Z2589 u116 116),Z7848,(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3564⟩,⟨⟨Z920,Z5737,Z920,Z920⟩,⟨Z1647,Z7057,Z1647,Z1647⟩,(R u56 Z2867 56),Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4865 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1162 21),Z6254,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2144 108),(R (R Z7292 u10 10) u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3188⟩,⟨⟨Z385,Z5138,Z385,Z385⟩,⟨(R u91 Z1380 91),Z6730,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2392,Z7702,Z2392,Z2392⟩,(R Z3314 u120 120)⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5415,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1521,Z6957,Z1521,Z1521⟩,(R u52 Z2650 52),Z3639⟩,⟨⟨(R u91 Z967 91),Z5851,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),Z7142,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2931 121),(R Z4754 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4896 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u56 Z1205 56),Z6457,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2207,Z7503,Z2207,Z2207⟩,Z3210⟩,⟨⟨(R u91 Z546 91),Z5180,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1398 27),Z6823,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2438,Z7761,Z2438,Z2438⟩,Z3373⟩,⟨⟨(R Z773 u80 80),Z5478,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1550,Z6998,Z1550,Z1550⟩,(R u56 (R u52 Z2666 52) 56),Z3718⟩,⟨⟨Z1016,(R Z5997 u104 104),Z1016,Z1016⟩,⟨Z1818,(R (R Z7205 u10 10) u74 74),Z1818,Z1818⟩,(R u57 Z2949 57),(R Z4777 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4803 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z6125,Z1095,Z1095⟩,⟨(R u102 (R u101 Z1936 101) 102),(R (R Z7245 u10 10) u74 74),(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z193,Z5089,Z193,Z193⟩,⟨(R Z1252 u120 120),(R Z6607 u104 104),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2268 108),(R Z7541 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3265⟩,⟨⟨(R Z643 u5 5),Z5324,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1476,Z6891,Z1476,Z1476⟩,⟨(R u52 Z2544 52),(R Z7809 u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3489⟩,⟨⟨(R Z878 u85 85),Z5611,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1603,Z7030,Z1603,Z1603⟩,(R u56 Z2815 56),Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4842 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1115,(R (R Z6209 u10 10) u74 74),Z1115,Z1115⟩,⟨(R u37 Z1974 37),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3155 u109 109) u117 117)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5115,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1351,Z6704,Z1351,Z1351⟩,⟨Z2341,Z7649,Z2341,Z2341⟩,(R u56 Z3284 56)⟩,⟨⟨(R u16 Z685 16),Z5377,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1508,Z6920,Z1508,Z1508⟩,Z2594,Z3591⟩,⟨⟨Z925,Z5758,Z925,Z925⟩,⟨(R Z1655 u80 80),Z7089,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u56 (R u52 Z2876 52) 56),Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4874 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1181,Z6273,Z1181,Z1181⟩,⟨(R Z2168 u74 74),Z7350,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3197⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z5150,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u91 Z1384 91),Z6742,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2405,Z7735,Z2405,Z2405⟩,Z3321⟩,⟨⟨(R u16 Z729 16),Z5431,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1529,Z6976,Z1529,Z1529⟩,(R u56 (R u52 Z2654 52) 56),Z3645⟩,⟨⟨(R u91 Z979 91),Z5874,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1762 u97 97),Z7160,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u121 Z2936 121),(R Z4758 u8 8)⟩⟩,⟨⟨⟨Z173,Z4979,Z173,Z173⟩,⟨(R u56 Z1214 56),Z6509,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2252 108),Z7512,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3234⟩,⟨⟨(R u91 Z555 91),Z5191,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),(R Z6840 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u16 Z2445 16),(R Z7771 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3380⟩,⟨⟨(R u16 Z781 16),Z5507,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u27 Z1558 27),Z7003,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3746⟩,⟨⟨Z1027,Z6025,Z1027,Z1027⟩,⟨(R u52 Z1824 52),(R (R Z7212 u10 10) u74 74),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u57 Z2954 57),(R Z4784 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4807 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1099 21),(R (R Z6170 u10 10) u74 74),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u102 (R u101 Z1940 101) 102),(R (R Z7251 u10 10) u74 74),(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,(R Z3075 u44 44)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5095,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6621 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2272 108),Z7552,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u56 Z3269 56)⟩,⟨⟨(R Z665 u69 69),Z5330,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1495 u85 85),Z6898,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2557 52),(R Z7816 u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3512⟩,⟨⟨Z906,Z5670,Z906,Z906⟩,⟨(R u16 Z1622 16),(R (R Z7041 u10 10) u74 74),(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3859⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4852 u8 8),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1135,(R (R Z6222 u10 10) u74 74),Z1135,Z1135⟩,⟨(R u121 Z2093 121),(R (R Z7280 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3174⟩,⟨⟨Z343,Z5124,Z343,Z343⟩,⟨(R Z1357 u74 74),Z6719,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2351 u38 38),Z7655,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3296⟩,⟨⟨Z705,Z5385,Z705,Z705⟩,⟨Z1512,Z6929,Z1512,Z1512⟩,Z2633,Z3603⟩,⟨⟨Z931,Z5776,Z931,Z931⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7128,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2915 57),(R Z4733 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4882 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z6357,Z1193,Z1193⟩,⟨(R Z2195 u44 44),(R Z7362 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3201⟩,⟨⟨(R u65 Z443 65),Z5155,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1389 91),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R Z7742 u104 104),Z2427,Z2427⟩,Z3341⟩,⟨⟨Z763,Z5451,Z763,Z763⟩,⟨Z1536,Z6982,Z1536,Z1536⟩,(R u56 (R u52 Z2658 52) 56),Z3670⟩,⟨⟨Z989,Z5950,Z989,Z989⟩,⟨Z1789,Z7170,Z1789,Z1789⟩,(R u121 Z2940 121),(R Z4762 u8 8)⟩⟩,⟨⟨⟨Z181,Z5073,Z181,Z181⟩,⟨Z1230,(R Z6539 u104 104),Z1230,Z1230⟩,⟨(R u108 Z2256 108),(R Z7523 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3245⟩,⟨⟨Z565,Z5205,Z565,Z565⟩,⟨(R u91 Z1425 91),Z6846,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u16 Z2455 16),Z7784,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3386⟩,⟨⟨(R u16 Z790 16),Z5548,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1566 27),Z7008,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2753,Z3754⟩,⟨⟨(R Z1037 u116 116),Z6066,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1831,(R (R Z7229 u10 10) u74 74),Z1831,Z1831⟩,(R u121 Z2974 121),(R Z4789 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4794 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 Z1044 21),Z6094,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z1853 108),(R (R Z7236 u10 10) u74 74),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z186,Z5079,Z186,Z186⟩,⟨Z1239,Z6566,Z1239,Z1239⟩,⟨(R u108 Z2261 108),Z7530,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3257⟩,⟨⟨(R u108 Z611 108),Z5251,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1430 91),Z6871,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7790,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3446⟩,⟨⟨(R u16 Z800 16),Z5588,(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R u91 Z1586 91),(R Z7015 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u102 Z2796 102),Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4827 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1104 21),(R (R Z6192 u10 10) u74 74),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1961 37),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u102 Z291 102),Z5102,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6669,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2284 37),Z7560,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3276⟩,⟨⟨Z671,Z5353,Z671,Z671⟩,⟨Z1501,(R (R Z6905 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2586,Z7840,Z2586,Z2586⟩,Z3538⟩,⟨⟨Z913,Z5732,Z913,Z913⟩,⟨Z1641,(R (R Z7047 u10 10) u74 74),Z1641,Z1641⟩,(R u56 (R u52 Z2864 52) 56),Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4861 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z6237,Z1148,Z1148⟩,⟨Z2122,(R (R Z7286 u10 10) u74 74),Z2122,Z2122⟩,Z3183⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5133,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u27 Z1377 27),Z6726,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2382,Z7688,Z2382,Z2382⟩,Z3309⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5405,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1518,(R Z6951 u104 104),Z1518,Z1518⟩,(R Z2645 u116 116),Z3633⟩,⟨⟨Z936,Z5815,Z936,Z936⟩,⟨(R Z1733 u38 38),Z7135,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u57 Z2928 57),(R Z4751 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z4888 u8 8),Z141,Z141⟩,⟨(R Z1198 u85 85),Z6393,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2201 108),Z7385,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3207⟩,⟨⟨(R u27 Z522 27),Z5175,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,Z6800,Z1394,Z1394⟩,⟨(R (R Z2434 u103 103) u109 109),Z7756,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3355⟩,⟨⟨Z770,Z5463,Z770,Z770⟩,⟨Z1547,(R Z6993 u104 104),Z1547,Z1547⟩,(R u52 Z2663 52),Z3696⟩,⟨⟨(R u52 Z1008 52),Z5985,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7185 u10 10) u74 74),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 Z2945 121),(R Z4771 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4799 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6102 u10 10) u74 74),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1880 37),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z190,Z5085,Z190,Z190⟩,⟨(R Z1249 u120 120),Z6593,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2265 108),Z7536,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3262⟩,⟨⟨(R Z639 u5 5),Z5315,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u21 Z1461 21),Z6887,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u121 Z2529 121),(R Z7805 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3472⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5595,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1596 91),Z7026,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2806,Z3817⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4838 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1112,Z1112⟩,⟨(R u37 Z1971 37),(R (R Z7264 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z300,Z5112,Z300,Z300⟩,⟨(R Z1330 u10 10),Z6681,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u37 Z2291 37),(R Z7644 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3280⟩,⟨⟨Z679,Z5373,Z679,Z679⟩,⟨Z1505,(R (R Z6911 u10 10) u74 74),Z1505,Z1505⟩,(R Z2590 u116 116),Z3574⟩,⟨⟨Z921,Z5750,Z921,Z921⟩,⟨Z1650,Z7085,Z1650,Z1650⟩,(R u56 (R u52 Z2870 52) 56),Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4866 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1164 21),Z6257,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2145 108),(R Z7312 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3193⟩,⟨⟨Z391,Z5141,Z391,Z391⟩,⟨(R u91 Z1381 91),(R (R Z6731 u10 10) u74 74),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,Z7720,Z2401,Z2401⟩,(R Z3315 u120 120)⟩,⟨⟨Z724,Z5416,Z724,Z724⟩,⟨Z1524,Z6958,Z1524,Z1524⟩,(R u52 Z2651 52),Z3641⟩,⟨⟨(R u91 Z971 91),Z5854,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u102 Z1750 102),Z7143,(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u121 Z2932 121),(R Z4755 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4901 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u56 Z1208 56),(R Z6461 u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2211,(R Z7504 u104 104),Z2211,Z2211⟩,Z3211⟩,⟨⟨(R u91 Z548 91),Z5184,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),Z6829,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u16 Z2439 16),Z7762,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3375⟩,⟨⟨(R Z774 u80 80),Z5493,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1551,Z6999,Z1551,Z1551⟩,(R u52 Z2667 52),Z3719⟩,⟨⟨Z1018,Z6009,Z1018,Z1018⟩,⟨Z1819,(R (R (R Z7207 u10 10) u74 74) u104 104),Z1819,Z1819⟩,(R u57 Z2950 57),(R Z4781 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4804 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1096 21),(R Z6137 u104 104),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u102 (R u101 Z1937 101) 102),(R (R Z7246 u10 10) u74 74),(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z247,Z5090,Z247,Z247⟩,⟨(R Z1253 u120 120),(R Z6609 u104 104),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2269 108),(R Z7543 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u56 Z3266 56)⟩,⟨⟨Z645,Z5325,Z645,Z645⟩,⟨Z1477,Z6892,Z1477,Z1477⟩,⟨(R u52 Z2553 52),(R Z7810 u104 104),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3491⟩,⟨⟨Z883,Z5615,Z883,Z883⟩,⟨Z1606,Z7034,Z1606,Z1606⟩,Z2850,Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4846 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1132,(R (R Z6210 u10 10) u74 74),Z1132,Z1132⟩,⟨(R u56 Z2017 56),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u56 Z2017 56),(R u56 Z2017 56)⟩,Z3158⟩,⟨⟨Z331,Z5116,Z331,Z331⟩,⟨(R Z1354 u74 74),Z6709,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2342,Z7650,Z2342,Z2342⟩,Z3291⟩,⟨⟨(R u16 Z686 16),Z5379,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1509,Z6921,Z1509,Z1509⟩,(R u52 Z2597 52),Z3593⟩,⟨⟨Z927,Z5759,Z927,Z927⟩,⟨(R Z1656 u80 80),Z7090,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u56 (R u52 Z2877 52) 56),Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4875 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1182,Z6276,Z1182,Z1182⟩,⟨Z2170,Z7351,Z2170,Z2170⟩,Z3198⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5151,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1385 91),(R (R Z6750 u10 10) u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,Z7736,Z2406,Z2406⟩,Z3322⟩,⟨⟨(R u16 Z733 16),Z5432,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1530,Z6977,Z1530,Z1530⟩,(R u52 Z2655 52),Z3651⟩,⟨⟨(R u91 Z980 91),Z5918,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,Z7161,Z1765,Z1765⟩,(R u121 Z2937 121),(R Z4759 u8 8)⟩⟩,⟨⟨⟨Z175,Z5065,Z175,Z175⟩,⟨(R u56 Z1216 56),Z6525,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u108 Z2253 108),Z7513,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3239⟩,⟨⟨(R u91 Z557 91),Z5192,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),Z6842,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2449,(R Z7773 u104 104),Z2449,Z2449⟩,Z3382⟩,⟨⟨(R u16 Z783 16),Z5508,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u27 Z1560 27),Z7004,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3749⟩,⟨⟨Z1029,(R (R Z6034 u10 10) u74 74),Z1029,Z1029⟩,⟨Z1825,(R (R Z7213 u10 10) u74 74),Z1825,Z1825⟩,(R u57 Z2955 57),(R Z4785 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4810 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1100 21),(R (R Z6172 u10 10) u74 74),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u102 (R u101 Z1941 101) 102),(R (R Z7252 u10 10) u74 74),(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,(R u108 Z3090 108)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z5097,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6624 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2273 108),Z7554,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3271⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5331,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1496,Z6899,Z1496,Z1496⟩,⟨Z2560,(R Z7817 u104 104),Z2560,Z2560⟩,Z3517⟩,⟨⟨Z907,Z5677,Z907,Z907⟩,⟨(R u16 Z1623 16),(R (R Z7042 u10 10) u74 74),(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R (R Z2857 u103 103) u120 120),Z3860⟩⟩,⟨⟨⟨Z88,(R Z4853 u8 8),Z88,Z88⟩,⟨Z1136,(R (R Z6224 u10 10) u74 74),Z1136,Z1136⟩,⟨(R u121 Z2100 121),(R (R Z7281 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3178⟩,⟨⟨(R Z347 u69 69),Z5125,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u27 Z1362 27),Z6720,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2353 u38 38),(R Z7661 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3297⟩,⟨⟨Z706,Z5387,Z706,Z706⟩,⟨Z1513,Z6930,Z1513,Z1513⟩,Z2639,Z3613⟩,⟨⟨Z932,Z5780,Z932,Z932⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7129 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2917 57),(R Z4738 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4883 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,(R Z6369 u104 104),Z1194,Z1194⟩,⟨Z2196,(R Z7371 u104 104),Z2196,Z2196⟩,Z3202⟩,⟨⟨(R u65 Z447 65),Z5162,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1390 91),(R (R Z6758 u10 10) u74 74),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z7743 u104 104),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3343⟩,⟨⟨Z764,Z5452,Z764,Z764⟩,⟨Z1537,Z6983,Z1537,Z1537⟩,(R u56 (R u52 Z2659 52) 56),Z3689⟩,⟨⟨(R u52 Z999 52),Z5954,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1799,Z7171,Z1799,Z1799⟩,(R u121 Z2941 121),(R Z4763 u8 8)⟩⟩,⟨⟨⟨Z182,Z5074,Z182,Z182⟩,⟨Z1232,Z6549,Z1232,Z1232⟩,⟨(R u108 Z2257 108),Z7525,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3246⟩,⟨⟨(R u16 Z570 16),Z5215,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u91 Z1426 91),Z6847,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2462 108),Z7785,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3390⟩,⟨⟨(R u16 Z793 16),Z5556,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u27 Z1571 27),(R Z7010 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u56 Z2764 56),Z3756⟩,⟨⟨(R Z1038 u116 116),(R Z6070 u104 104),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u52 Z1834 52),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z2975 121),(R Z4790 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23671 ok23671)
