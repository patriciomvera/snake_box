import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37050 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 738678309751390228) (lf 57349)) (node (lf 123705863938201) (lf 9328656424) (lf 140753058660456) (lf 123705863938201)) (node (lf 1695883) (lf 806222407751811080) (lf 1695883) (lf 1695883)) (node (lf 62129454243881) (lf 8117233999950018412552) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1188963496369373188) (lf 3391803) (lf 108861986488346) (lf 1188963496369373188)) (node (lf 61026049777679) (lf 13422911552) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544200348022960848916) (lf 9530433550) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926084202605) (lf 140746616209416) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 117108525703317) (lf 3457383) (lf 1062977066146562152) (lf 117108525703317)) (node (lf 8120639529) (lf 1035953267949748324) (lf 8120639529) (lf 8120639529)) (node (lf 123709890978005) (lf 990890335318802468) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023655) (lf 8191093036038052151308) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539877081226) (lf 1026927927625547800) (lf 8560181070686570725444) (lf 8043618172539877081226)) (node (lf 1441222253865304120) (lf 9150611967044938924060) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 15504023779) (lf 15570108467) (lf 15504023779) (lf 15504023779)) (node (lf 9445872513899808129212) (lf 990879888481943566) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1138823) (lf 3358995) (lf 103364025614356) (lf 1138823)) (node (lf 10773348927598900822020) (lf 107214866432046) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8707854109071898083468) (lf 9127223304) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355080077512) (lf 936836692550746120) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 25840603750407) (lf 3227973) (lf 8781695098869074690074) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 138551552344128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 936830091722645524) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 958515) (lf 5460875833932270125068) (lf 958515) (lf 958515))) (node (node (lf 5838725143) (lf 3539313) (lf 8191246171619522560036) (lf 5838725143)) (node (lf 855787295844221082) (lf 136352529055856) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 1062952873400696883) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056315) (lf 9445615748240659480588) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 85771235622940) (lf 8707854102468317904964) (lf 103914386186389)) (node (lf 8412670172896167502018) (lf 109963242897460) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 64328745918501) (lf 1044956071842349148) (lf 64328745918501) (lf 64328745918501)) (node (lf 9445881521099734106302) (lf 103363622961166) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 8191291198819703324692) (lf 1409392645)) (node (lf 22542605918217) (lf 98965375156276) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 806229005090111500) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 7231970428395444469768) (lf 1941613) (lf 1941613))) (node (node (lf 1712269) (lf 3244369) (lf 1062952876890751036) (lf 1712269)) (node (lf 466967) (lf 963886881576763476) (lf 466967) (lf 466967)) (node (lf 8255152219) (lf 936833390257528858) (lf 8255152219) (lf 8255152219)) (node (lf 2056371) (lf 6936642381429482881036) (lf 2056371) (lf 2056371))) (node (node (lf 1261038683667218440) (lf 3219847) (lf 8191345250811324891172) (lf 1261038683667218440)) (node (lf 11658630518499585720348) (lf 837755296490520604) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 122610245099679) (lf 1044942877702815812) (lf 122610245099679) (lf 122610245099679)) (node (lf 2072701) (lf 129751768203276) (lf 2072701) (lf 2072701))) (node (node (lf 17044242358287) (lf 107212853608476) (lf 130855172161606) (lf 17044242358287)) (node (lf 8486430125394151096454) (lf 1135030259721961536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705543946405) (lf 5682227753418909384712) (lf 134705543946405) (lf 134705543946405)) (node (lf 70926889590849) (lf 8191246159524894654478) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 10738679834) (lf 1543577607)) (node (lf 163834346553378) (lf 109964250529850) (lf 163834346553378) (lf 163834346553378)) (node (lf 5704933395) (lf 1044912087350706188) (lf 5704933395) (lf 5704933395)) (node (lf 62129856929839) (lf 8191246156226359771144) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161240211) (lf 3195229) (lf 999913477223727184) (lf 14161240211)) (node (lf 1564839) (lf 1035945575126450262) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 114359947362355) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114405) (lf 738678309214519308) (lf 16712114405) (lf 16712114405))) (node (node (lf 50031738724379) (lf 125353654517827) (lf 114361826410556) (lf 50031738724379)) (node (lf 8523358271) (lf 9297996768450533867548) (lf 8523358271) (lf 8523358271)) (node (lf 123710025212113) (lf 16577593424) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224768221) (lf 81373390077966) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 87421577519247) (lf 963857191004717086) (lf 8781641085360360095824) (lf 87421577519247)) (node (lf 1044949476249747592) (lf 1135030259722092640) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108608643271) (lf 6936615357632695353352) (lf 128108608643271) (lf 128108608643271)) (node (lf 1157564759124410592) (lf 8191345238716696985614) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 155655) (lf 3178765) (lf 936836693356052500) (lf 155655)) (node (lf 303139) (lf 117660831105064) (lf 8560289170271767347292) (lf 303139)) (node (lf 1794187) (lf 693629112828510216) (lf 1794187) (lf 1794187)) (node (lf 66527500738601) (lf 8781316786604770230280) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13490135177) (lf 3277117) (lf 8781541976481743814682) (lf 13490135177)) (node (lf 483379) (lf 117660831105088) (lf 483379) (lf 483379)) (node (lf 121510330785989) (lf 1044933529370951694) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926084202577) (lf 8781641045777941495816) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 6641530511650192507012) (lf 3195245) (lf 1153052357229019246) (lf 6641530511650192507012)) (node (lf 16711622809) (lf 1117018061242564708) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 1071955128611618852) (lf 139103322218709) (lf 139103322218709)) (node (lf 113643749955258445950943288) (lf 7231970430594467725324) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129237069845) (lf 1116999920173121560) (lf 8191291225207982391364) (lf 51129237069845)) (node (lf 680003) (lf 9297996769550045495326) (lf 680003) (lf 680003)) (node (lf 15504007331) (lf 15839158380) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726687) (lf 1071944681774759950) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1204363) (lf 3375385) (lf 7305793440084505690132) (lf 1204363)) (node (lf 15369412773) (lf 13423370286) (lf 15369412773) (lf 15369412773)) (node (lf 7449747535) (lf 990890333439754248) (lf 7449747535) (lf 7449747535)) (node (lf 893035) (lf 1044923083607834632) (lf 893035) (lf 893035))) (node (node (lf 1216014783430647814) (lf 3162439) (lf 936838893184614436) (lf 1216014783430647814)) (node (lf 101716973625493) (lf 117661167542358) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 990890334245060628) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 679987) (lf 6936615359831718608908) (lf 679987) (lf 679987))) (node (node (lf 14429659287) (lf 3473779) (lf 8117504231320823922724) (lf 14429659287)) (node (lf 1126004372998078618) (lf 139651063988336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 891820486345408580) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 8707754992490189996044) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914654638229) (lf 954848892238331932) (lf 8707908145663846449220) (lf 103914654638229)) (node (lf 8412670172895966150788) (lf 1135017069340753972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474425541) (lf 1044957167327445086) (lf 128108474425541) (lf 128108474425541)) (node (lf 2105473) (lf 9445579720543152078862) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 120956211920916) (lf 4630683653)) (node (lf 57728185999369) (lf 1008905281906409524) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040714383) (lf 738667308125552652) (lf 16040714383) (lf 16040714383)) (node (lf 68727060930661) (lf 8707709954294892953608) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1712289) (lf 3342675) (lf 13154648132) (lf 1712289)) (node (lf 516119) (lf 1026937276360065108) (lf 516119) (lf 516119)) (node (lf 6376087579) (lf 990890334647713818) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 8117234002149041668108) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349909) (lf 3441021) (lf 8781713118765142343716) (lf 101715631349909)) (node (lf 12685107381) (lf 1116978477548240924) (lf 12685107381) (lf 12685107381)) (node (lf 8265145767599913156766) (lf 1153029265336860723) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492573) (lf 8707854071681992327180) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52231030431771) (lf 1135014318951071772) (lf 8781650087062056714310) (lf 52231030431771)) (node (lf 128106595147973) (lf 139646433361984) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003056068993060733092) (lf 7231754255613330292744) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70926621089889) (lf 114358739402766) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 7674584209669826576410) (lf 2617368583)) (node (lf 1941669) (lf 1008908580441292858) (lf 1941669) (lf 1941669)) (node (lf 14698586323) (lf 806225706689396750) (lf 14698586323) (lf 14698586323)) (node (lf 61030076833839) (lf 114358336749576) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004497941) (lf 3162463) (lf 14899478622) (lf 29139004497941)) (node (lf 2023591) (lf 1135024766928781398) (lf 2023591) (lf 2023591)) (node (lf 53332555816989) (lf 2023584) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549845) (lf 936836692819181580) (lf 16980549845) (lf 16980549845))) (node (node (lf 50031738707987) (lf 83572212170776) (lf 127555966140476) (lf 50031738707987)) (node (lf 4228243487) (lf 85769423683612) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490593) (lf 1062963869255565392) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224719085) (lf 6936669404126758780942) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122608365592719) (lf 86870747643934) (lf 9445777915210640457808) (lf 122608365592719)) (node (lf 745539) (lf 9372081019704308629600) (lf 745539) (lf 745539)) (node (lf 131407143526599) (lf 78074452492296) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162371) (lf 9445723835731228196878) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548883) (lf 3293453) (lf 1044923084413141012) (lf 548883)) (node (lf 15235063971) (lf 126456924258344) (lf 8781695136252470034526) (lf 15235063971)) (node (lf 14832771277) (lf 806234502379896840) (lf 14832771277) (lf 14832771277)) (node (lf 128108608659657) (lf 84671522357256) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1269899) (lf 3408193) (lf 8707800036183045177370) (lf 1269899)) (node (lf 1532083) (lf 125357412614208) (lf 1532083) (lf 1532083)) (node (lf 121510330671253) (lf 806229005626982420) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084153425) (lf 8781650052977196253192) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7822230220957683957892) (lf 3342701) (lf 7674728330355460833316) (lf 7822230220957683957892)) (node (lf 4094124059) (lf 1144039659006836836) (lf 4094124059) (lf 4094124059)) (node (lf 139103053717661) (lf 882808893070671932) (lf 139103053717661) (lf 139103053717661)) (node (lf 141303956283625) (lf 8707709956493916209164) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537050976269) (lf 85771235426332) (lf 120959433146436) (lf 33537050976269)) (node (lf 1728707) (lf 13422297128) (lf 1728707) (lf 1728707)) (node (lf 59930162520133) (lf 15973376110) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358985951) (lf 7674584203072756809742) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1597587) (lf 3490073) (lf 8560172037099036901396) (lf 1597587)) (node (lf 2751782947) (lf 13087146030) (lf 2751782947) (lf 2751782947)) (node (lf 5302181903) (lf 1044933528968298504) (lf 5302181903) (lf 5302181903)) (node (lf 876643) (lf 6936714436824497684488) (lf 876643) (lf 876643))) (node (node (lf 1171597) (lf 3162443) (lf 1062939682751217700) (lf 1171597)) (node (lf 134702322458773) (lf 125357748936804) (lf 134702322458773) (lf 134702322458773)) (node (lf 122609976533143) (lf 1062930883906732052) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 8117206980551277395980) (lf 2007267) (lf 2007267))) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 8781587017975575740452) (lf 7895918115861830975622)) (node (lf 68723839311931) (lf 1144050657881211000) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 13153894451) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 8191291194421656813580) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 1008892087766876188) (lf 9445804930211334963268) (lf 121506572181645)) (node (lf 12027736546106338197510) (lf 102262098100282) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 134706081112293) (lf 1071984266676387944) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023808625) (lf 8191237152325639897102) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 130851816718356) (lf 13221568645)) (node (lf 10920940896786378440712) (lf 1035935128759353396) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 184724396580942) (lf 1112496869495832588) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127639781) (lf 107761266884616) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5570207763) (lf 3490133) (lf 1062957274937262148) (lf 5570207763)) (node (lf 1515699) (lf 1117009268907638868) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 1062947928685772826) (lf 14832853203) (lf 14832853203)) (node (lf 8121131061) (lf 720660612170072076) (lf 8121131061) (lf 8121131061))) (node (node (lf 828746454143238280) (lf 3408255) (lf 8117450201319434911804) (lf 828746454143238280)) (node (lf 12685058205) (lf 810733699129049116) (lf 12685058205) (lf 12685058205)) (node (lf 9371950412022486253726) (lf 13289021510) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 68727329366077) (lf 8781650055176219508748) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10551960982613777367054) (lf 107212987236382) (lf 122059750096976) (lf 10551960982613777367054)) (node (lf 128107132035269) (lf 125357748256868) (lf 128107132035269) (lf 128107132035269)) (node (lf 57731273482311) (lf 8117197971152999383048) (lf 57731273482311) (lf 57731273482311)) (node (lf 116061638510497148659695712) (lf 8707800029585975410702) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 11208351879) (lf 3522869) (lf 8117414153830718210074) (lf 11208351879)) (node (lf 12684927117) (lf 102263910432826) (lf 12684927117) (lf 12684927117)) (node (lf 8043744303020015894674) (lf 882803942785318926) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110620845065368920025317422) (lf 8707800026287440527368) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 83417800140907063963435012) (lf 3490145) (lf 17181180032) (lf 83417800140907063963435012)) (node (lf 4362543157) (lf 123154631360608) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057749) (lf 129753110380595) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443416757) (lf 1044923083876270092) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426366930962) (lf 837753102903230488) (lf 8560280145480326545468) (lf 10404369013426366930962)) (node (lf 17114325179) (lf 1117002669220626460) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214564942032) (lf 14764703795) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304224653501) (lf 8117261024846317568014) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140627843104910) (lf 1134993976845107230) (lf 129757136912476) (lf 8191210140627843104910)) (node (lf 1695949) (lf 9372081032898448162936) (lf 1695949) (lf 1695949)) (node (lf 9076843046387410583718) (lf 9445372551661757775880) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293443) (lf 8781695092272004923406) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 7674584206371291693076) (lf 1138821)) (node (lf 55528894308389) (lf 138547794247720) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758931085) (lf 891811141637423112) (lf 13758931085) (lf 13758931085)) (node (lf 136355080093924) (lf 738678308946083848) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 17985404941) (lf 3522881) (lf 129752707727386) (lf 17985404941)) (node (lf 33538930286629) (lf 13087146048) (lf 33538930286629) (lf 33538930286629)) (node (lf 990909030104334484) (lf 846758097833058324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974965) (lf 9445777875628221857800) (lf 974965) (lf 974965))) (node (node (lf 1677910023) (lf 3375473) (lf 8707745998485074772004) (lf 1677910023)) (node (lf 8254873627) (lf 1117019164512288870) (lf 8254873627) (lf 8254873627)) (node (lf 9298167940976811278492) (lf 12617932860) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153058410315284712) (lf 8191237151226128269324) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521223397525) (lf 810733704162213916) (lf 130855037943876) (lf 88521223397525)) (node (lf 1459221259480481796) (lf 13422690344) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 59930430971973) (lf 17181335680) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358756543) (lf 8707601871202370748430) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 872488965) (lf 3277083) (lf 8560181044298291658772) (lf 872488965)) (node (lf 3154436131) (lf 139647305891886) (lf 3154436131) (lf 3154436131)) (node (lf 14027448519) (lf 1071955126732570632) (lf 14027448519) (lf 14027448519)) (node (lf 16846266603) (lf 90169080578056) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805682313) (lf 3293515) (lf 891816091050360892) (lf 10805682313)) (node (lf 9002839869819446395028) (lf 136352864755832) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 846775146571595802) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023651) (lf 8781289767206029213708) (lf 2023651) (lf 2023651))) (node (node (lf 10330428896601853558792) (lf 3473785) (lf 127554355527716) (lf 10330428896601853558792)) (node (lf 35738221977629) (lf 810731500105793560) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 990899682174271556) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 9445669791436188024844) (lf 17114816699) (lf 17114816699))) (node (node (lf 8117414157133615939724) (lf 1026927927893983260) (lf 120959567364166) (lf 8117414157133615939724)) (node (lf 127008023060679) (lf 1135009369001164858) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644005) (lf 1153049059969204328) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023743041) (lf 9445615749340171108366) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 9445804903823055896596) (lf 13221666949)) (node (lf 7181131823) (lf 1144021519816441908) (lf 7181131823) (lf 7181131823)) (node (lf 15101206729) (lf 9396215820) (lf 15101206729) (lf 15101206729)) (node (lf 1135037413930598604) (lf 8781532959386884407304) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10134659219) (lf 3473751) (lf 990900780410830918) (lf 10134659219)) (node (lf 2023609) (lf 1008923973604081750) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 90170691870756) (lf 16846151899) (lf 16846151899)) (node (lf 7852564565) (lf 84671790792716) (lf 7852564565) (lf 7852564565))) (node (node (lf 17044376608787) (lf 3539327) (lf 108864268189756) (lf 17044376608787)) (node (lf 1135011022429913244) (lf 837755296893321244) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 70925010329681) (lf 1062958375723958342) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658288700) (lf 720657313769357326) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606352326811) (lf 86870747250718) (lf 140751448047696) (lf 122606352326811)) (node (lf 1044949476249747652) (lf 136352864600176) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 108203214782563847118798886) (lf 8781280757807751200776) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969569) (lf 127552879132686) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 107762474844186) (lf 7305658333200028598407)) (node (lf 3154436111) (lf 1135009370007896122) (lf 3154436111) (lf 3154436111)) (node (lf 46734814781461) (lf 936826795805245454) (lf 46734814781461) (lf 46734814781461)) (node (lf 139654017663206) (lf 122054918258696) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 117108257235091) (lf 3457381) (lf 1153042461624369244) (lf 117108257235091)) (node (lf 4362543145) (lf 1135030260728823904) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861204) (lf 936838890433151012) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 974951) (lf 7231862344203410636812) (lf 974951) (lf 974951))) (node (node (lf 6862900449933387776138) (lf 109964250251288) (lf 7674737355146901635140) (lf 6862900449933387776138)) (node (lf 11806492703664705601592) (lf 9150593952646429409308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6913040483) (lf 14898937907) (lf 6913040483) (lf 6913040483)) (node (lf 139104127525053) (lf 846764700405825550) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10805829785) (lf 13086605352) (lf 129757271130206) (lf 10805829785)) (node (lf 1679499) (lf 2023475) (lf 1679499) (lf 1679499)) (node (lf 62129454243941) (lf 6936642379230459625480) (lf 62129454243941) (lf 62129454243941)) (node (lf 3514795) (lf 7231817312605183361044) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 846764700808478740) (lf 155653)) (node (lf 15100813469) (lf 13086752808) (lf 130857722298476) (lf 15100813469)) (node (lf 1794243) (lf 666607515064238088) (lf 1794243) (lf 1794243)) (node (lf 66527500754985) (lf 8191020976244990836744) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1188972292462395396) (lf 3506491) (lf 8117459189826991996954) (lf 1188972292462395396)) (node (lf 11142328850567594819598) (lf 13422321728) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308438262509879316) (lf 16577052686) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856946257) (lf 8191345235418162102280) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235077) (lf 3539303) (lf 1071984265401319528) (lf 117108257235077)) (node (lf 8120639513) (lf 1035953271707844708) (lf 8120639513) (lf 8120639513)) (node (lf 139103053766869) (lf 999897534573559844) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023639) (lf 8707601870102859120652) (lf 2023639) (lf 2023639))) (node (node (lf 1286173) (lf 1035935126880305176) (lf 9445624786226239815748) (lf 1286173)) (node (lf 1597507) (lf 1116978477548830748) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 15570722920) (lf 15772459235) (lf 15772459235)) (node (lf 9335178535360133824700) (lf 999887087736700942) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1204359) (lf 3391763) (lf 8117414150532183326740) (lf 1204359)) (node (lf 10773348927599102173188) (lf 9328656430) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1695823) (lf 12013600776) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 10738532360) (lf 1925227) (lf 1925227))) (node (node (lf 43433863667727) (lf 3260741) (lf 9445777885523826507802) (lf 43433863667727)) (node (lf 93091568007182266614972436) (lf 139647305891904) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 9932529684) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 5682236762817187397644) (lf 974931) (lf 974931))) (node (node (lf 10268893331) (lf 3359091) (lf 8781541981979301953572) (lf 10268893331)) (node (lf 1126004373065261234) (lf 138547794247792) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332690034719) (lf 1062952874139287612) (lf 53332690034719) (lf 53332690034719)) (node (lf 8523849851) (lf 7674737324360576057356) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572230805) (lf 107212853215260) (lf 8781641078763290329156) (lf 121506572230805)) (node (lf 7822338331541218279556) (lf 954862082686713908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162274341) (lf 1044956067815817308) (lf 59930162274341) (lf 59930162274341)) (node (lf 9445881521099733975230) (lf 8560136005003482988558) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 8560226080294565445652) (lf 2483134469)) (node (lf 57727112241161) (lf 107214463828020) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165199) (lf 87970325880844) (lf 13893165199) (lf 13893165199)) (node (lf 62129722712165) (lf 103363220307976) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1319049) (lf 3260753) (lf 1071960076145508412) (lf 1319049)) (node (lf 516147) (lf 1008922874092453972) (lf 516147) (lf 516147)) (node (lf 6241869851) (lf 10335182874) (lf 6241869851) (lf 6241869851)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 1261038683667202056) (lf 3375485) (lf 8781641061171104284708) (lf 1261038683667202056)) (node (lf 11658900736126696767516) (lf 109961632088092) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 140202699612319) (lf 1112516664463523908) (lf 140202699612319) (lf 140202699612319)) (node (lf 68727732019293) (lf 130851279847436) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 52228882915351) (lf 1116978478823964700) (lf 140750776959046) (lf 52228882915351)) (node (lf 8486466154191170060422) (lf 1144037459110920256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229124) (lf 720652915320127496) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926889525345) (lf 8560181040999756775438) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2617319431) (lf 3440943) (lf 990879889287249946) (lf 2617319431)) (node (lf 1342130966965370914) (lf 954865384912748602) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6107586579) (lf 1112516660705427468) (lf 6107586579) (lf 6107586579)) (node (lf 69826572574823) (lf 8707754990291166740488) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 3277149) (lf 1044949473497514064) (lf 7748434236364146507923)) (node (lf 1564823) (lf 117660831318102) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 1310771) (lf 1810525) (lf 1810525)) (node (lf 16712114389) (lf 846764700271607820) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437673615379) (lf 702645114081869848) (lf 8707800054874742849596) (lf 32437673615379)) (node (lf 4228341807) (lf 109961632284700) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490653) (lf 1044949470746050640) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224768189) (lf 8191020979543525720078) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 105014032031887) (lf 1008893187278503966) (lf 8560289163674697580624) (lf 105014032031887)) (node (lf 1044949476249731208) (lf 1144037459111051360) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407277777095) (lf 7231763262812585050120) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304291885280) (lf 8560280120191559106574) (lf 141304291885280) (lf 141304291885280))))) (node (node (node (node (lf 286727) (lf 3195149) (lf 10738630676) (lf 286727)) (node (lf 319523) (lf 123158389325864) (lf 8781695135152958406748) (lf 319523)) (node (lf 1925259) (lf 806229004821676040) (lf 1925259) (lf 1925259)) (node (lf 66528037642281) (lf 6051225685288554807304) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900803497552822404) (lf 3309885) (lf 114359544709146) (lf 900803497552822404)) (node (lf 417827) (lf 123154631229504) (lf 417827) (lf 417827)) (node (lf 121510330785941) (lf 1062947927880466446) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084186217) (lf 9445723832432693313544) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7822122132367603810436) (lf 3244397) (lf 7231970443788607258660) (lf 7822122132367603810436)) (node (lf 136351858458776) (lf 1117018065000661092) (lf 136351858458776) (lf 136351858458776)) (node (lf 123709890928797) (lf 1153019921904435236) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872528070710259515448) (lf 103363488743436) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 33537051025421) (lf 1135014318682636312) (lf 8560226106682844512324) (lf 33537051025421)) (node (lf 811075) (lf 1008893184392560670) (lf 811075) (lf 811075)) (node (lf 15772442787) (lf 15838666860) (lf 15772442787) (lf 15772442787)) (node (lf 115457138711704186634747966) (lf 6936714440123032567822) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335435) (lf 3408153) (lf 7674728321559367811092) (lf 1335435)) (node (lf 125906229436549) (lf 125353654517806) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465167) (lf 999873890375589896) (lf 5436465167) (lf 5436465167)) (node (lf 7449960547) (lf 1062937482117349384) (lf 7449960547) (lf 7449960547))) (node (node (lf 1216014783430770703) (lf 3211591) (lf 11007164452) (lf 1216014783430770703)) (node (lf 103915996881045) (lf 123158725222496) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 1044933529773604884) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 111830139851395718072385586) (lf 7231763265011608305676) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429642899) (lf 3506547) (lf 8191291207615796346916) (lf 14429642899)) (node (lf 1548349) (lf 1135043454868357240) (lf 1548349) (lf 1548349)) (node (lf 52232909938719) (lf 1112497972765573188) (lf 52232909938719) (lf 52232909938719)) (node (lf 8255135803) (lf 8781541968785162420236) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506840682645) (lf 954870333855924252) (lf 8781695121958818873412) (lf 121506840682645)) (node (lf 1630279) (lf 1008905280094470196) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 1062971565098647603) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023841401) (lf 7305793436785970806798) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630814725) (lf 3375401) (lf 122055723565076) (lf 4630814725)) (node (lf 10920940896786378440740) (lf 1008913530995081268) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1712209) (lf 738667312688955404) (lf 1712209) (lf 1712209)) (node (lf 1639371844329750628) (lf 8781496930589865377800) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 936836692953890952) (lf 3375445) (lf 990899680899203140) (lf 936836692953890952)) (node (lf 319511) (lf 1035944475614822484) (lf 319511) (lf 319511)) (node (lf 6107586587) (lf 1044919782925033498) (lf 6107586587) (lf 6107586587)) (node (lf 8389599349) (lf 8191020978444014092300) (lf 8389599349) (lf 8389599349))) (node (node (lf 101715094446217) (lf 3539325) (lf 9445804912619148918820) (lf 101715094446217)) (node (lf 139100906021045) (lf 109961632137244) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194654) (lf 1153029268759904324) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889492541) (lf 8781641047976964751372) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52228882882575) (lf 1144000076588236828) (lf 8781695123058330501190) (lf 52228882882575)) (node (lf 110514274869385) (lf 1135043453861691456) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074083391570215076) (lf 7305541231908302716936) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70926621089857) (lf 8117504219226196017166) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 90170288537626) (lf 4764852231)) (node (lf 1548429) (lf 1008913531397734458) (lf 1548429) (lf 1548429)) (node (lf 14295916691) (lf 806229005224329230) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324271) (lf 8117504215927661133832) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46731190542357) (lf 3318163) (lf 15570567272) (lf 46731190542357)) (node (lf 2023575) (lf 1026943869671735392) (lf 2023575) (lf 2023575)) (node (lf 68725718605909) (lf 120957017227315) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549813) (lf 10738565132) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404224882845128286226) (lf 107212584583192) (lf 129754989428796) (lf 10404224882845128286226)) (node (lf 8523341871) (lf 1134992876326354972) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474257) (lf 1071971072536854608) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224719069) (lf 7305604285601620901902) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7010483411371519295630) (lf 107212987826206) (lf 9445804936808404729936) (lf 7010483411371519295630)) (node (lf 876611) (lf 1135043453861691504) (lf 876611) (lf 876611)) (node (lf 131407143297191) (lf 8190993954647226564616) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195139) (lf 8560289127390813863950) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548899) (lf 3326221) (lf 1062937482922655764) (lf 548899)) (node (lf 1017911383462019235) (lf 9329049640) (lf 9445777922907221852254) (lf 1017911383462019235)) (node (lf 15906513101) (lf 846751500763291656) (lf 15906513101) (lf 15906513101)) (node (lf 136904835915977) (lf 8117261021547782684680) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155085) (lf 3440961) (lf 120956614574106) (lf 1155085)) (node (lf 1466531) (lf 126453166161984) (lf 1466531) (lf 1466531)) (node (lf 134705007206549) (lf 87970862751764) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577380161132323242088) (lf 9445732839631948070920) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7822230220957885309060) (lf 3285391) (lf 107763145932836) (lf 7822230220957885309060)) (node (lf 8254890043) (lf 1144039662764933220) (lf 8254890043) (lf 8254890043)) (node (lf 9298167940976811344076) (lf 882808889044140092) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141303956283577) (lf 7674728317161321299980) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51129237020685) (lf 107212853018652) (lf 122058944790596) (lf 51129237020685)) (node (lf 1859779) (lf 123158724870184) (lf 1859779) (lf 1859779)) (node (lf 59930162520101) (lf 15972884590) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304358985919) (lf 90169483231246) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1597603) (lf 3162395) (lf 8707745989688981749780) (lf 1597603)) (node (lf 3154452519) (lf 136352529055790) (lf 3154452519) (lf 3154452519)) (node (lf 7449862223) (lf 1112516660436992008) (lf 7449862223) (lf 7449862223)) (node (lf 1007723) (lf 7231862342004387381256) (lf 1007723) (lf 1007723))) (node (node (lf 1171593) (lf 3195211) (lf 1071946882005975076) (lf 1171593)) (node (lf 6936804533563976614036) (lf 126457260564582) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 1112518860265586708) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007251) (lf 8190993956846249820172) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 3408249) (lf 9445669804630327558180) (lf 1253401)) (node (lf 33539064504349) (lf 1144052853146370172) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664121374) (lf 13154803780) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980598971) (lf 8560226075896518934540) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730837) (lf 1008892084880957468) (lf 114362497499206) (lf 121508719730837)) (node (lf 12027736550504384708614) (lf 109963645943866) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307766132933) (lf 1071984262649856104) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023808609) (lf 8560172033800502018062) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10000375941) (lf 3506473) (lf 8560280123490093989908) (lf 10000375941)) (node (lf 10920940896786378424328) (lf 107214464221236) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 184725470322766) (lf 891789700019830796) (lf 184725470322766) (lf 184725470322766)) (node (lf 16980484331) (lf 8191237149027105013768) (lf 16980484331) (lf 16980484331))) (node (node (lf 1812127763) (lf 3539285) (lf 1071964474192019524) (lf 1812127763)) (node (lf 1564857) (lf 1135023663659057236) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 1071955127940530202) (lf 16846135515) (lf 16846135515)) (node (lf 8389566565) (lf 6936669403027247153164) (lf 8389566565) (lf 8389566565))) (node (node (lf 828750302635278472) (lf 3441023) (lf 8560172059089269456956) (lf 828750302635278472)) (node (lf 16980091061) (lf 8264952078723155656732) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 13288529990) (lf 1843297) (lf 1843297)) (node (lf 68726792364093) (lf 8781695091172493295628) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 88521357615255) (lf 86870747103262) (lf 127557308317776) (lf 88521357615255)) (node (lf 114912455598217) (lf 1117018065336205412) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029942616135) (lf 8190984947447971807240) (lf 61029942616135) (lf 61029942616135)) (node (lf 116061638510497148122693696) (lf 9445669792535699652622) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 13355835527) (lf 3359031) (lf 8707709964190497603610) (lf 13355835527)) (node (lf 15906349221) (lf 107214866874426) (lf 15906349221) (lf 15906349221)) (node (lf 1744981) (lf 891811142040076302) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567638062) (lf 8781587002582412951560) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83418980840616371454885892) (lf 3514795) (lf 1044956070567280732) (lf 83418980840616371454885892)) (node (lf 3825639465) (lf 123158389456992) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767837) (lf 129753110470764) (lf 53332555767837) (lf 53332555767837)) (node (lf 9298276040562678857908) (lf 1062937482385784844) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404369013426501148690) (lf 878304192119652376) (lf 8707863105269526151228) (lf 10404369013426501148690)) (node (lf 17114325151) (lf 8265096193911231774748) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714698912) (lf 14765416540) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304224522429) (lf 8191048001141289992206) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191210140627843072142) (lf 1135014319085289502) (lf 130856648556636) (lf 8191210140627843072142)) (node (lf 1679555) (lf 135798813253640) (lf 1679555) (lf 1679555)) (node (lf 9076870068535266164902) (lf 5682263782215928414216) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 9445777878926756741134) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 90169885884436) (lf 1204357)) (node (lf 10773132748219717271556) (lf 138551552344104) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15906611405) (lf 936823494652878856) (lf 15906611405) (lf 15906611405)) (node (lf 128108541542600) (lf 846764700003172360) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 147336437276676) (lf 3547567) (lf 130852219371546) (lf 147336437276676)) (node (lf 33538661720085) (lf 136348770959424) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653364884) (lf 846775146168942612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1007733) (lf 8781713103371979554824) (lf 1007733) (lf 1007733))) (node (node (lf 5838675991) (lf 3441009) (lf 8781532974780047196196) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 1135033563021803622) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298154428528259072156) (lf 12617441340) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445854497302812360888) (lf 8560172032700990390284) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914654638235) (lf 878300893853155356) (lf 140750642741316) (lf 103914654638235)) (node (lf 117111747322053) (lf 136352864600104) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930430971941) (lf 17180917879) (lf 59930430971941) (lf 59930430971941)) (node (lf 140204578824415) (lf 9445471634152094990350) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1409359877) (lf 3293467) (lf 8781541973183208931348) (lf 1409359877)) (node (lf 6912598055) (lf 139651063988270) (lf 6912598055) (lf 6912598055)) (node (lf 14966989007) (lf 639588116323221516) (lf 14966989007) (lf 14966989007)) (node (lf 16040943843) (lf 8191093033839028895752) (lf 16040943843) (lf 16040943843))) (node (node (lf 1155209) (lf 3342667) (lf 12617777212) (lf 1155209)) (node (lf 9002857884217955877012) (lf 136352865214584) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 882803943590625306) (lf 1794139) (lf 1794139)) (node (lf 2023635) (lf 9445372553860781031436) (lf 2023635) (lf 2023635))) (node (node (lf 1261021641035644936) (lf 3506553) (lf 129753378816036) (lf 1261021641035644936)) (node (lf 68723839311925) (lf 954846689523925016) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862863) (lf 1112510067393658948) (lf 140202833862863) (lf 140202833862863)) (node (lf 16846250171) (lf 120955675049996) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414155484147122316) (lf 1035913685531148316) (lf 122059079008326) (lf 8117414155484147122316)) (node (lf 127008023044231) (lf 1144016568390123578) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108474179749) (lf 1153049056546578536) (lf 128108474179749) (lf 128108474179749)) (node (lf 70927023611969) (lf 7674737325460087685134) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 846764701211131930) (lf 13221798021)) (node (lf 163831125229602) (lf 102263910039610) (lf 163831125229602) (lf 163831125229602)) (node (lf 1008921229322191048) (lf 16577036300) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1957999) (lf 9445615746041636225032) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3490135) (lf 1062958374448889926) (lf 10403094675)) (node (lf 1564851) (lf 1008923977362178134) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 135800693194788) (lf 14967070875) (lf 14967070875)) (node (lf 7852564533) (lf 8117261023746805940236) (lf 7852564533) (lf 7852564533))) (node (node (lf 32437673631771) (lf 3309953) (lf 8117459208518689669180) (lf 32437673631771)) (node (lf 4362592315) (lf 900822190524940316) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313297) (lf 13959299123) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672121417788) (lf 6936642382528994508814) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122606352326807) (lf 107212987432990) (lf 8191345275000580702288) (lf 122606352326807)) (node (lf 936859236700815496) (lf 1144030862041284692) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108203214755541699262988326) (lf 9445363544462503018504) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304224751841) (lf 129751902421006) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1122313) (lf 3506487) (lf 8117450182627737239578) (lf 1122313)) (node (lf 7449468967) (lf 1135014320964337722) (lf 7449468967) (lf 7449468967)) (node (lf 64327672045637) (lf 1112503466699915278) (lf 64327672045637) (lf 64327672045637)) (node (lf 131407344877774) (lf 127552476479496) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117110136283283) (lf 3359079) (lf 1044957170078908510) (lf 117110136283283)) (node (lf 4362543129) (lf 1135030264486920288) (lf 4362543129) (lf 4362543129)) (node (lf 12839366271999406669852) (lf 11006271524) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974935) (lf 7674584201973245181964) (lf 974935) (lf 974935))) (node (node (lf 8043492070650799079562) (lf 954870333587488792) (lf 108864805060676) (lf 8043492070650799079562)) (node (lf 11806492703664705601592) (lf 9298167905236374257692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181475939) (lf 14899634270) (lf 7181475939) (lf 7181475939)) (node (lf 9445872513900345131228) (lf 882793497424855054) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123705863954585) (lf 107214463729704) (lf 130856782774366) (lf 123705863954585)) (node (lf 1695939) (lf 1466487) (lf 1695939) (lf 1695939)) (node (lf 66527500755045) (lf 7231790284410349322248) (lf 66527500755045) (lf 66527500755045)) (node (lf 3547567) (lf 7674539170375017906196) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 882793497827508244) (lf 286725)) (node (lf 15100813465) (lf 13423370280) (lf 140753327095916) (lf 15100813465)) (node (lf 1925315) (lf 806225706286743560) (lf 1925315) (lf 1925315)) (node (lf 66528037642341) (lf 8559955857719852957704) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1188972293469052934) (lf 3522875) (lf 8191246166121964421146) (lf 1188972293469052934)) (node (lf 1466419) (lf 13423370304) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 990890333842407438) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 70926084202601) (lf 8560280116893024223240) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117110136316053) (lf 3309929) (lf 1153049058694135912) (lf 117110136316053)) (node (lf 12416622745) (lf 125353654616164) (lf 12416622745) (lf 12416622745)) (node (lf 139103053766813) (lf 1044933530847346724) (lf 139103053766813) (lf 139103053766813)) (node (lf 2039929) (lf 8781388846397831544844) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 83572212760600) (lf 114362363281476) (lf 15944730714125)) (node (lf 565315) (lf 1144000075715706908) (lf 565315) (lf 565315)) (node (lf 15369789603) (lf 15570231400) (lf 15369789603) (lf 15369789603)) (node (lf 9445872510601273245884) (lf 1044923084010487822) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1335431) (lf 3227925) (lf 8560136008302017871892) (lf 1335431)) (node (lf 15369281699) (lf 13086752814) (lf 15369281699) (lf 15369281699)) (node (lf 5436465223) (lf 16577003528) (lf 5436465223) (lf 5436465223)) (node (lf 7449976939) (lf 990879888079290376) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215997190170861574) (lf 3293509) (lf 846766900637040676) (lf 1215997190170861574)) (node (lf 103916265447589) (lf 139651063988288) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641470535) (lf 12013699092) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007699) (lf 720654015100207116) (lf 1007699) (lf 1007699))) (node (node (lf 10671562903) (lf 3391859) (lf 9445624768634053771300) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 138546787516483) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 1112519962461585468) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615723) (lf 108861046964236) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572230797) (lf 109961632899100) (lf 8560289157077627813956) (lf 121506572230797)) (node (lf 8412634141899923931268) (lf 1116991671687970868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 1044957166320730163) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881518900173848766) (lf 8707709957593427836942) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 8707800032884510294036) (lf 4630618117)) (node (lf 31338833158153) (lf 109964250480692) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040845519) (lf 87970326437900) (lf 16040845519) (lf 16040845519)) (node (lf 68727060930667) (lf 8117414143935113560072) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14027071625) (lf 3293521) (lf 891820489096872004) (lf 14027071625)) (node (lf 417831) (lf 1008922877850550356) (lf 417831) (lf 417831)) (node (lf 6376087635) (lf 10335739930) (lf 6376087635) (lf 6376087635)) (node (lf 1728691) (lf 7674512144379207122956) (lf 1728691) (lf 1728691))) (node (node (lf 88520954929301) (lf 3391869) (lf 8707863092075386617892) (lf 88520954929301)) (node (lf 11658900734477227950108) (lf 1026906483658653724) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 140202699579551) (lf 1071964475467087940) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727732019261) (lf 140746884644876) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 34636696870927) (lf 1116999920441557020) (lf 8560289158177139441734) (lf 34636696870927)) (node (lf 8486466157489704943750) (lf 136347495825472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229092) (lf 6051162634893771505672) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889525313) (lf 8707754993589701623822) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 1044923084815794202) (lf 4764803079)) (node (lf 1548453) (lf 954870335869190202) (lf 1548453) (lf 1548453)) (node (lf 102157552558725185994768402) (lf 1071933685114978316) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856897071) (lf 8781541966586139164680) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 3293533) (lf 1062963872007028816) (lf 1220629)) (node (lf 2023615) (lf 1117010364661170262) (lf 2023615) (lf 2023615)) (node (lf 53332555817045) (lf 1466528) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712114357) (lf 882793497290637324) (lf 16712114357) (lf 16712114357))) (node (node (lf 50029859659795) (lf 878287699444989976) (lf 120958896275516) (lf 50029859659795)) (node (lf 4228341791) (lf 954848888547180572) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212065) (lf 1062963868517138483) (lf 123710025212065) (lf 123710025212065)) (node (lf 139105067180253) (lf 8559955861018387841038) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076303) (lf 1026907585788018718) (lf 8781650092559614853200) (lf 122606218076303)) (node (lf 745551) (lf 9298276029010826690656) (lf 745551) (lf 745551)) (node (lf 131407277777063) (lf 7305550239107557474312) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304291852512) (lf 8707854072781503954958) (lf 141304291852512) (lf 141304291852512))))) (node (node (node (node (lf 548871) (lf 3244301) (lf 990879888884596756) (lf 548871)) (node (lf 811043) (lf 125353654517800) (lf 9445777921807710224476) (lf 811043)) (node (lf 8634058124478226382986) (lf 87970057445384) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13282196222757368004648) (lf 6936669400828223897608) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1155211) (lf 3350935) (lf 8191291202118238208026) (lf 1155211)) (node (lf 417811) (lf 123158389325888) (lf 417811) (lf 417811)) (node (lf 117112149942421) (lf 1071955127135223822) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695761) (lf 8560289124092278980616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309074) (lf 3260781) (lf 103365099356196) (lf 7822230220957885309074)) (node (lf 1531963) (lf 1135032459752079460) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 1153011673151234084) (lf 139103322218701) (lf 139103322218701)) (node (lf 13872496543863466164280) (lf 8117414146134136815628) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51129237069837) (lf 711654512359882780) (lf 8781587035567761784900) (lf 51129237069837)) (node (lf 1614019) (lf 1144001175227334686) (lf 1614019) (lf 1614019)) (node (lf 8634112179769926238370) (lf 16577822828) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 115457138711704186634616894) (lf 7231862345302922264590) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597579) (lf 3424537) (lf 107762072190996) (lf 1597579)) (node (lf 1026919682161262724) (lf 125357412614190) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6375989319) (lf 999897532694511624) (lf 6375989319) (lf 6375989319)) (node (lf 8255299691) (lf 1071944681372106760) (lf 8255299691) (lf 8255299691))) (node (node (lf 927828394254614662) (lf 3227975) (lf 990882088713158692) (lf 927828394254614662)) (node (lf 134702859460773) (lf 123158725681248) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 1062930883168067604) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023669) (lf 7674485122781442850828) (lf 2023669) (lf 2023669))) (node (node (lf 14429708439) (lf 3539315) (lf 8560226089090658467876) (lf 14429708439)) (node (lf 35738222026805) (lf 1135043458626453624) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364418591) (lf 936856486645727300) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 114358605185036) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506840682637) (lf 963856091493089308) (lf 9445777908613570691140) (lf 121506840682637)) (node (lf 12027736550504854511682) (lf 1135006070466281524) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 130307497681093) (lf 1062971569863491678) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841393) (lf 7674728318260832927758) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10000343173) (lf 3408169) (lf 127553281785876) (lf 10000343173)) (node (lf 10920940888539839889416) (lf 1026919680415924276) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 62128917192783) (lf 882782497342382092) (lf 62128917192783) (lf 62128917192783)) (node (lf 1639378441600868458) (lf 7305793433487435923464) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1204243) (lf 3391829) (lf 999906880153960516) (lf 1204243)) (node (lf 974871) (lf 116561319690324) (lf 974871) (lf 974871)) (node (lf 8255135771) (lf 1044933530176258074) (lf 8255135771) (lf 8255135771)) (node (lf 8121131109) (lf 8559955859918876213260) (lf 8121131109) (lf 8121131109))) (node (node (lf 720660063086346376) (lf 3359103) (lf 7305793462074738245692) (lf 720660063086346376)) (node (lf 12685107357) (lf 1008892084880785436) (lf 12685107357) (lf 12685107357)) (node (lf 9371954918371161129118) (lf 1153029265337278532) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889361469) (lf 8560289126291302236172) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52231030431759) (lf 1144021518205829148) (lf 8781713137456840015942) (lf 52231030431759)) (node (lf 128107132035271) (lf 1144050653250650176) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 7674476113383164837896) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70926620958785) (lf 8191291195521168441358) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355786375) (lf 3473717) (lf 7231970438291049119770) (lf 13355786375)) (node (lf 1941693) (lf 1026922978950807610) (lf 1941693) (lf 1941693)) (node (lf 14698602707) (lf 806234502782550030) (lf 14698602707) (lf 14698602707)) (node (lf 69826438291503) (lf 8191291192222633558024) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801155093) (lf 3342687) (lf 15839002732) (lf 46732801155093)) (node (lf 9076653869361316282518) (lf 1026943873429831776) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 51133398294557) (lf 135804451291228) (lf 51133398294557) (lf 51133398294557)) (node (lf 16443547861) (lf 990879888347725836) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404368998033204142098) (lf 83572212219928) (lf 130854501072956) (lf 10404368998033204142098)) (node (lf 8523341855) (lf 1008916278163537948) (lf 8523341855) (lf 8523341855)) (node (lf 123709890896033) (lf 1153035862406725683) (lf 123709890896033) (lf 123709890896033)) (node (lf 141304224719037) (lf 7674539167076483022862) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191075032088930599054) (lf 1116979578335592478) (lf 122060555403356) (lf 8191075032088930599054)) (node (lf 876635) (lf 1144050653250650224) (lf 876635) (lf 876635)) (node (lf 9076870068535266394310) (lf 8707502788712033533960) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227907) (lf 8781650056275731136526) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 6936714443421567451156) (lf 9518817198302440767492)) (node (lf 1351717) (lf 13087146024) (lf 8781713156148537688168) (lf 1351717)) (node (lf 14832738501) (lf 846775145363636232) (lf 14832738501) (lf 14832738501)) (node (lf 136904835899593) (lf 8559982879317617229832) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 147336437276676) (lf 3473729) (lf 122056126218266) (lf 147336437276676)) (node (lf 1466515) (lf 126456924258368) (lf 1466515) (lf 1466515)) (node (lf 134704470204565) (lf 135800424661012) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992464) (lf 8707908112678497615880) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910035) (lf 3309935) (lf 8117450188125295378468) (lf 1677910035)) (node (lf 67624059232283) (lf 126456924340326) (lf 67624059232283) (lf 67624059232283)) (node (lf 8265136760400524181660) (lf 1112496872717058108) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 136905641238713) (lf 107761535320076) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569877) (lf 85771235475484) (lf 127556503011396) (lf 51131384569877)) (node (lf 1613893) (lf 125357748158504) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 16577839214) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358887647) (lf 8191093037137563779086) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7158066364012550996100) (lf 3195163) (lf 8781532965983954173972) (lf 7158066364012550996100)) (node (lf 2751782919) (lf 138547794247726) (lf 2751782919) (lf 2751782919)) (node (lf 6375989263) (lf 1062947927477813256) (lf 6375989263) (lf 6375989263)) (node (lf 16040960235) (lf 7305649318299359805448) (lf 16040960235) (lf 16040960235))) (node (node (lf 1319055) (lf 3244363) (lf 1153011675298791460) (lf 1319055)) (node (lf 9002857885867424759972) (lf 13422911600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 87971265404954) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007219) (lf 8559928838321111941132) (lf 2007219) (lf 2007219))) (node (node (lf 13745439023113) (lf 3424633) (lf 120957285662756) (lf 13745439023113)) (node (lf 68723570860085) (lf 1144052856904466556) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862875) (lf 13154312260) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816747) (lf 8707800028486463782924) (lf 17114816747) (lf 17114816747))) (node (node (lf 6936696433977169445004) (lf 1008913529384468508) (lf 8191291226307494019142) (lf 6936696433977169445004)) (node (lf 98531217821735768159698950) (lf 1008908578629353530) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307766132901) (lf 1112519965414375528) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023808577) (lf 8707745986390446866446) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13221601413) (lf 3522857) (lf 8781695095570539806740) (lf 13221601413)) (node (lf 3959808035) (lf 1116999922052169780) (lf 3959808035) (lf 3959808035)) (node (lf 1513271053890756686) (lf 9395658764) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980484325) (lf 8560172030501967134728) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570256915) (lf 3359063) (lf 1153029267484835908) (lf 5570256915)) (node (lf 1515687) (lf 1135023667417153620) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 1112519960179884058) (lf 14832853147) (lf 14832853147)) (node (lf 8389566549) (lf 7231817308207136849932) (lf 8389566549) (lf 8389566549))) (node (node (lf 828750302635262088) (lf 3473791) (lf 8781532987974186729532) (lf 828750302635262088)) (node (lf 139100905971869) (lf 810733702350274588) (lf 139100905971869) (lf 139100905971869)) (node (lf 53332690051153) (lf 16577511494) (lf 53332690051153) (lf 53332690051153)) (node (lf 114852675792889672658419804) (lf 9445777877827245113356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 88521357615247) (lf 878300893987373086) (lf 129756331606096) (lf 88521357615247)) (node (lf 128106595131529) (lf 126457259884646) (lf 128106595131529) (lf 128106595131529)) (node (lf 61029808365639) (lf 8559919828922833928200) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304359002361) (lf 120955809267726) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13355901063) (lf 3408183) (lf 7305793443383040573466) (lf 13355901063)) (node (lf 15906349197) (lf 1116994971498381370) (lf 15906349197) (lf 15906349197)) (node (lf 51132995625029) (lf 936826793187762190) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203773452495) (lf 9445669789237164769288) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83418980840616371656237060) (lf 3539297) (lf 1062970469076795484) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 1117015862219309152) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 130852622098542) (lf 68725987057693) (lf 68725987057693)) (node (lf 991351) (lf 1071944681640542220) (lf 991351) (lf 991351))) (node (node (lf 102815008792731) (lf 83572212367384) (lf 8781695117560772362300) (lf 102815008792731)) (node (lf 70922862583869) (lf 8265105201110486532124) (lf 70922862583869) (lf 70922862583869)) (node (lf 1153045214564843680) (lf 14764925020) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 139104664527069) (lf 9445426598155821203470) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8191210140077751713934) (lf 1144001176099864606) (lf 140752253354076) (lf 8191210140077751713934)) (node (lf 1794253) (lf 98415418466312) (lf 1794253) (lf 1794253)) (node (lf 9076870067985174806694) (lf 720657313366704136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326211) (lf 9445804900524521013262) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 8707601874500905631764) (lf 1335429)) (node (lf 10773348921001831055364) (lf 107214463729710) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832738445) (lf 936847137911209992) (lf 14832738445) (lf 14832738445)) (node (lf 1117020816129425608) (lf 882793497022201864) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1286285) (lf 3178821) (lf 140747824168986) (lf 1286285)) (node (lf 64325524299813) (lf 136352529055808) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098995421161226388) (lf 882803943187972116) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 958563) (lf 9445795890026731372552) (lf 958563) (lf 958563))) (node (node (lf 2080563219) (lf 3457393) (lf 9445615761434799013924) (lf 2080563219)) (node (lf 105016045559963) (lf 1144040762276560998) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976408625308) (lf 16577429564) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153058410315284664) (lf 8707745985290935238668) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682651) (lf 837755301926486044) (lf 8191345268403510935620) (lf 121506840682651)) (node (lf 125908377215173) (lf 13422690350) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 999920075568562268) (lf 57731139018789) (lf 57731139018789)) (node (lf 140203773386943) (lf 7231970431693979353102) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 114359142055956) (lf 2483101701)) (node (lf 15503515811) (lf 837768496066019380) (lf 15503515811) (lf 15503515811)) (node (lf 16040730831) (lf 806222408020246540) (lf 16040730831) (lf 16040730831)) (node (lf 16846282987) (lf 8707601867903835865096) (lf 16846282987) (lf 16846282987))) (node (node (lf 1319053) (lf 3178833) (lf 990895282852692028) (lf 1319053)) (node (lf 516153) (lf 138551888470140) (lf 516153) (lf 516153)) (node (lf 6376104027) (lf 1112496870435356698) (lf 6376104027) (lf 6376104027)) (node (lf 2056419) (lf 5682263784414951669772) (lf 2056419) (lf 2056419))) (node (node (lf 1261038683667218452) (lf 3539321) (lf 130852890460196) (lf 1261038683667218452)) (node (lf 68723839311901) (lf 1143997876692451352) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862815) (lf 999906881429028932) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846119099) (lf 122055186694156) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615890572) (lf 1035935127148740636) (lf 127556637229126) (lf 8117414157133615890572)) (node (lf 8486466157489772093634) (lf 123152819290176) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134706081079493) (lf 1071986465699643500) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926889590897) (lf 108861181181966) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1105927) (lf 3309867) (lf 882793498230161434) (lf 1105927)) (node (lf 163834346455074) (lf 107214866481210) (lf 163834346455074) (lf 163834346455074)) (node (lf 1728595) (lf 1112511163147206668) (lf 1728595) (lf 1728595)) (node (lf 62129856929895) (lf 108860778528776) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 3539287) (lf 13959954512) (lf 14161191059)) (node (lf 1466535) (lf 1026938372113596502) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 103364830920755) (lf 14698569883) (lf 14698569883)) (node (lf 7852433461) (lf 8559982881516640485388) (lf 7852433461) (lf 7852433461))) (node (node (lf 50029859676187) (lf 85771235647516) (lf 8560181066288524214332) (lf 50029859676187)) (node (lf 4362592303) (lf 8264979100320919928860) (lf 4362592303) (lf 4362592303)) (node (lf 1585337444088922204) (lf 13960110160) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 114852675792886373586534460) (lf 7305577264003856629774) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122606352326799) (lf 109964250300446) (lf 8560280156475442823248) (lf 122606352326799)) (node (lf 8560226109437932765320) (lf 9150621006130030886998) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108203214782563847118569510) (lf 720654014831771656) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 1157564759124410592) (lf 130851414065166) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 22541666164743) (lf 3522871) (lf 8191237158922709663770) (lf 22541666164743)) (node (lf 4228243471) (lf 1144016569262653498) (lf 4228243471) (lf 4228243471)) (node (lf 51132995510293) (lf 9529876494) (lf 51132995510293) (lf 51132995510293)) (node (lf 139654017663182) (lf 129751499767816) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 86321931657349) (lf 3408231) (lf 1062971568588423262) (lf 86321931657349)) (node (lf 8120705081) (lf 1144037459983581280) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 12013830180) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2040055) (lf 90169349013516) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539944263818) (lf 1008889888743620632) (lf 8117459212916736180292) (lf 8043618172539944263818)) (node (lf 1441222253865320508) (lf 9371954881531346681884) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 6778806307) (lf 14899142750) (lf 6778806307) (lf 6778806307)) (node (lf 9445872513900345131196) (lf 936836692953399310) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15100813471) (lf 102263909990440) (lf 129757942218856) (lf 15100813471)) (node (lf 1794255) (lf 806221308240166920) (lf 1794255) (lf 1794255)) (node (lf 57731273498665) (lf 7674512142180183867400) (lf 57731273498665) (lf 57731273498665)) (node (lf 3383707) (lf 84672327663636) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 891800697082265620) (lf 548869)) (node (lf 1008894837821505688) (lf 116561319460904) (lf 140753461313646) (lf 1008894837821505688)) (node (lf 1925339) (lf 1112470480947937288) (lf 1925339) (lf 1925339)) (node (lf 62129454227497) (lf 8707529810309797806088) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1188972293469052932) (lf 3178813) (lf 8560181047596826542106) (lf 1188972293469052932)) (node (lf 434227) (lf 116561319460928) (lf 434227) (lf 434227)) (node (lf 12544308438262509764628) (lf 999897533097164814) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856913489) (lf 8707854069482969071624) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136348821) (lf 3178861) (lf 1071986464424575084) (lf 117110136348821)) (node (lf 16711622837) (lf 125357412712548) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928845) (lf 1062947929356861476) (lf 123709890928845) (lf 123709890928845)) (node (lf 13872528070710259515496) (lf 9445471633052583362572) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 33537051025429) (lf 107212585173016) (lf 8117504248913009967172) (lf 33537051025429)) (node (lf 581699) (lf 8264952079822667284510) (lf 581699) (lf 581699)) (node (lf 15772475619) (lf 15838576691) (lf 15772475619) (lf 15772475619)) (node (lf 2089087) (lf 1062937482520002574) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3277077) (lf 8781496937186935144468) (lf 1597575)) (node (lf 125906229436579) (lf 13422911534) (lf 125906229436579) (lf 125906229436579)) (node (lf 6376005711) (lf 990866690986631176) (lf 6376005711) (lf 6376005711)) (node (lf 7315742819) (lf 999887087334047752) (lf 7315742819) (lf 7315742819))) (node (node (lf 1216014782356905990) (lf 3342661) (lf 882795697656070180) (lf 1216014782356905990)) (node (lf 103916265447573) (lf 116561655914580) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 9933086740) (lf 52232641372183) (lf 52232641372183)) (node (lf 811091) (lf 6051171644292049518604) (lf 811091) (lf 811091))) (node (node (lf 10268893319) (lf 3424627) (lf 114360215797796) (lf 10268893319)) (node (lf 1126003273486450842) (lf 138551552344176) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001951) (lf 891820483057057843) (lf 53332690001951) (lf 53332690001951)) (node (lf 8389615675) (lf 8560181039900245147660) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730843) (lf 109964250284060) (lf 8781650085962545086532) (lf 121508719730843)) (node (lf 8412670170696942895236) (lf 109963243290676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307766132963) (lf 1044957171353976926) (lf 130307766132963) (lf 130307766132963)) (node (lf 9408965512754617893054) (lf 8781496933888400261134) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 8781587009179482718228) (lf 2483200005)) (node (lf 57727112224777) (lf 954870335466537012) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972559) (lf 135800424595468) (lf 14966972559) (lf 14966972559)) (node (lf 68726792478821) (lf 8560136001704948105224) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1712265) (lf 3342673) (lf 936856485370658884) (lf 1712265)) (node (lf 516135) (lf 1026937272601968724) (lf 516135) (lf 516135)) (node (lf 8255168603) (lf 16577151002) (lf 8255168603) (lf 8255168603)) (node (lf 9224480056518695862450) (lf 81373255860236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954912905) (lf 3416479) (lf 8781650068370359042084) (lf 88520954912905)) (node (lf 11658900736126696718364) (lf 85769423487004) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 9371954918371161194702) (lf 1112519962998456388) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889558109) (lf 8560280119092047478796) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 52228882915343) (lf 1134992877333479452) (lf 8707863110767084290118) (lf 52228882915343)) (node (lf 114912455614661) (lf 138546787516480) (lf 114912455614661) (lf 114912455614661)) (node (lf 8707908163813707907236) (lf 6936606350433440595976) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70926889394241) (lf 9445624756539425865742) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 7231862351899992031258) (lf 1543626759)) (node (lf 1351821) (lf 963877535123947578) (lf 1351821) (lf 1351821)) (node (lf 14430150867) (lf 1153057303689166860) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 9445624753240890982408) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46730922074131) (lf 3342685) (lf 14765260892) (lf 46730922074131)) (node (lf 1368215) (lf 1117010368419266646) (lf 1368215) (lf 1368215)) (node (lf 68725987057755) (lf 1310839) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549861) (lf 891800696545394700) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738740763) (lf 711652313336627224) (lf 122058407919676) (lf 50031738740763)) (node (lf 8523341883) (lf 1008892084880932892) (lf 8523341883) (lf 8523341883)) (node (lf 141302345490641) (lf 1062963873282097232) (lf 141302345490641) (lf 141302345490641)) (node (lf 139105067049149) (lf 6051225688587089690638) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 122606218043535) (lf 1026927928028200990) (lf 8781695128555888640080) (lf 122606218043535)) (node (lf 876623) (lf 9372063005305799114848) (lf 876623) (lf 876623)) (node (lf 128108608413863) (lf 7674485120582419595272) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304157634784) (lf 8781641049076476379150) (lf 141304157634784) (lf 141304157634784))))) (node (node (node (node (lf 286739) (lf 3260685) (lf 999887088139354132) (lf 286739)) (node (lf 11208532131) (lf 125357412614184) (lf 8781713149551467921500) (lf 11208532131)) (node (lf 14027432133) (lf 738665109102297096) (lf 14027432133) (lf 14027432133)) (node (lf 136904835916005) (lf 7674539163777948139528) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1171595) (lf 3375425) (lf 8560226083593100328986) (lf 1171595)) (node (lf 1482931) (lf 125353654517824) (lf 1482931) (lf 1482931)) (node (lf 134705007206597) (lf 1153019920428040206) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926084186193) (lf 8707863076682223829000) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230218758660702340) (lf 3309933) (lf 7305793448880598712356) (lf 7822230218758660702340)) (node (lf 4228358203) (lf 1135032463510175844) (lf 4228358203) (lf 4228358203)) (node (lf 139103322218653) (lf 882808885621522483) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872528070710259417144) (lf 8560136003903971360780) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 51131384569883) (lf 878288799225069596) (lf 9445669822222513602628) (lf 51131384569883)) (node (lf 1630403) (lf 98960341893160) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 15972810803) (lf 1876069) (lf 1876069)) (node (lf 141304358985967) (lf 7305649321597894688782) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335443) (lf 3473689) (lf 8117450179329202356244) (lf 1335443)) (node (lf 1368103) (lf 126456924258350) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 1112511162878771208) (lf 7449731143) (lf 7449731143)) (node (lf 909419) (lf 1153009474664923144) (lf 909419) (lf 909419))) (node (node (lf 10805698701) (lf 3342663) (lf 999889287967916068) (lf 10805698701)) (node (lf 134702859460757) (lf 125357748478052) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 1062947928283119636) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056437) (lf 78074720927756) (lf 2056437) (lf 2056437))) (node (node (lf 14429642887) (lf 3252619) (lf 8707800041680603316260) (lf 14429642887)) (node (lf 35738222026781) (lf 1144050654123114616) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664186958) (lf 1112503470323793988) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599019) (lf 8117504218126684389388) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719763613) (lf 963877533110681628) (lf 8781713136357328388164) (lf 121508719763613)) (node (lf 12027664488512300269574) (lf 1144013269855240244) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 125909316706469) (lf 1062977067421630568) (lf 125909316706469) (lf 125909316706469)) (node (lf 70927023841345) (lf 107761669537806) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 129752305074196) (lf 11074084997)) (node (lf 89464347826474012186542088) (lf 1026927929504596020) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1513271053890756686) (lf 882782500765073420) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1639378441399517284) (lf 7674728314962298044424) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1812111379) (lf 3424597) (lf 1044942876427747396) (lf 1812111379)) (node (lf 93696104730989123072213014) (lf 1117009265149542484) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 1044919783932100634) (lf 14967087323) (lf 14967087323)) (node (lf 8121131093) (lf 8707529812508821061644) (lf 8121131093) (lf 8121131093))) (node (node (lf 828750302635278484) (lf 3383707) (lf 107764756545596) (lf 828750302635278484)) (node (lf 16980091067) (lf 6862999529118679597084) (lf 16980091067) (lf 16980091067)) (node (lf 9371954918370892693662) (lf 13288128563) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68727329366109) (lf 8707863078881247084556) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10551960982613777399830) (lf 86870747054110) (lf 120960238452816) (lf 10551960982613777399830)) (node (lf 128106595147913) (lf 1144052852273938496) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 76974940848136) (lf 1892455) (lf 1892455)) (node (lf 70926084087873) (lf 8560226076996030562318) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 10134610055) (lf 3506485) (lf 103364428267546) (lf 10134610055)) (node (lf 1941645) (lf 1035935129162006586) (lf 1941645) (lf 1941645)) (node (lf 14430134419) (lf 846775145766289422) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567834702) (lf 8560226073697495678984) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46732801187861) (lf 3440993) (lf 15973220462) (lf 46732801187861)) (node (lf 1515577) (lf 1035951072684589152) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 135805256597608) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443547829) (lf 999887087602483212) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501156891) (lf 878300893584719896) (lf 140750105870396) (lf 10404369013426501156891)) (node (lf 12819325087) (lf 109961632677916) (lf 12819325087) (lf 12819325087)) (node (lf 141302345474209) (lf 1153035862407045200) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224653533) (lf 84671925010446) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8191210140627843104918) (lf 1116999920575774750) (lf 127558113624156) (lf 8191210140627843104918)) (node (lf 1486246157188972610) (lf 1144052852273938544) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 9076870068535266394278) (lf 8781289765007005958152) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3252619) (lf 8707908115977032499214) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3211535) (lf 7231862348601457147924) (lf 1106053)) (node (lf 55528088969251) (lf 136352529055784) (lf 9445804950002544263272) (lf 55528088969251)) (node (lf 15906480325) (lf 891787497708085256) (lf 15906480325) (lf 15906480325)) (node (lf 1117020816129425608) (lf 8707556831907562078216) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 17985282052) (lf 3506497) (lf 127553684439066) (lf 17985282052)) (node (lf 1482805) (lf 9329049664) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364932) (lf 738671706172063764) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13577380161132323209296) (lf 8781695088973470040072) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 2080579607) (lf 3342703) (lf 8191237164420267802660) (lf 2080579607)) (node (lf 4228341787) (lf 1117019160754192486) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976811344028) (lf 12616958003) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141303956185273) (lf 8117450174931155845132) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569869) (lf 107212853067804) (lf 129755526299716) (lf 51131384569869)) (node (lf 1459212463387459588) (lf 126457259802664) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 64328745951333) (lf 17180917811) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358887615) (lf 8560027918612425900046) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1089541) (lf 3244315) (lf 108861583835156) (lf 1089541)) (node (lf 6912548903) (lf 138551552344110) (lf 6912548903) (lf 6912548903)) (node (lf 7449731087) (lf 1112518859460280328) (lf 7449731087) (lf 7449731087)) (node (lf 15906726115) (lf 7674584199774221926408) (lf 15906726115) (lf 15906726115))) (node (node (lf 1712271) (lf 3260747) (lf 882808891795603516) (lf 1712271)) (node (lf 9002857885867424759956) (lf 13423370352) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 806234503587856410) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056439) (lf 8707502790911056789516) (lf 2056439) (lf 2056439))) (node (node (lf 31337759285257) (lf 3449251) (lf 122056797306916) (lf 31337759285257)) (node (lf 68723570860061) (lf 702645109048705048) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862871) (lf 16577495108) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 8781587004781436207116) (lf 17114816731) (lf 17114816731))) (node (node (lf 8117288054694580748428) (lf 1026906486276390940) (lf 8781587036667273412678) (lf 8117288054694580748428)) (node (lf 127007486189767) (lf 1035930176393625658) (lf 127007486189767) (lf 127007486189767)) (node (lf 134705812644037) (lf 1153049056546455603) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023743073) (lf 8781532962685419290638) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 8781713109969049321492) (lf 11074183301)) (node (lf 7181033507) (lf 1135014320561684532) (lf 7181033507) (lf 7181033507)) (node (lf 184725470445649) (lf 12013633548) (lf 184725470445649) (lf 184725470445649)) (node (lf 16980484301) (lf 8707745983091911983112) (lf 16980484301) (lf 16980484301))) (node (node (lf 82814444134824463330082835) (lf 3424599) (lf 13288865862) (lf 82814444134824463330082835)) (node (lf 1515671) (lf 1144030866671910996) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 90170691313700) (lf 14967070931) (lf 14967070931)) (node (lf 8389566517) (lf 7674539165976971395084) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269787) (lf 3506559) (lf 9445615774628938547260) (lf 1269787)) (node (lf 16980091037) (lf 9297969746852769595420) (lf 16980091037) (lf 16980091037)) (node (lf 70925010329693) (lf 1062958370958917683) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658419772) (lf 8781713105571002810380) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 105014166282395) (lf 837756401438113822) (lf 130855843250256) (lf 105014166282395)) (node (lf 128107132035209) (lf 1117019164847833190) (lf 128107132035209) (lf 128107132035209)) (node (lf 61029808136231) (lf 8707493781512778776584) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304359002337) (lf 122055320911886) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 7674728324857902694426) (lf 13356032135)) (node (lf 129754989887628) (lf 1116999922454822970) (lf 129754989887628) (lf 129754989887628)) (node (lf 51132995624981) (lf 936847138313863182) (lf 51132995624981) (lf 51132995624981)) (node (lf 1144045712696983758) (lf 120955406614536) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 86321931657363) (lf 3391845) (lf 1071977668331552860) (lf 86321931657363)) (node (lf 8120639541) (lf 1117015865977405536) (lf 8120639541) (lf 8120639541)) (node (lf 68725718556701) (lf 891802890870874148) (lf 68725718556701) (lf 68725718556701)) (node (lf 1040503) (lf 1153009474933358604) (lf 1040503) (lf 1040503))) (node (node (lf 120409073901723) (lf 107212584779800) (lf 8781713131959281877052) (lf 120409073901723)) (node (lf 1441187619047702584) (lf 8412724189696705167388) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214430625952) (lf 16577691740) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 139104664395965) (lf 738678309348737038) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805829789) (lf 1144021518340046878) (lf 127558247841886) (lf 10805829789)) (node (lf 1925325) (lf 98416223772692) (lf 1925325) (lf 1925325)) (node (lf 1908841) (lf 6051198663690790535176) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 6936669407425293664276) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 7231970434992514236436) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 102263909990446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15906480269) (lf 936823497270362120) (lf 15906480269) (lf 15906480269)) (node (lf 136355080093896) (lf 891800696276959240) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1171471) (lf 3195205) (lf 8560289133987883630618) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 138547794247744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 1112496870032703508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958547) (lf 9445804897225986129928) (lf 958547) (lf 958547))) (node (node (lf 5838659603) (lf 3482023) (lf 108862657576996) (lf 5838659603)) (node (lf 138001394393243) (lf 136348770959472) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 1044938479656304700) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 8781532961585907662860) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86322065875085) (lf 878304192388087836) (lf 8560280149878373056580) (lf 86322065875085)) (node (lf 125908377182341) (lf 837768494254080052) (lf 125908377182341) (lf 125908377182341)) (node (lf 64328745918533) (lf 1044956066809086003) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881521099734106334) (lf 7305757407988951777294) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 8117504222524730900500) (lf 4630585349)) (node (lf 126455045701766) (lf 878304193998700596) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966972615) (lf 639588120886624268) (lf 14966972615) (lf 14966972615)) (node (lf 1126030764565946594) (lf 8781388844198808289288) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14027071629) (lf 3211601) (lf 1044938478381236284) (lf 14027071629)) (node (lf 466983) (lf 139651400097918) (lf 466983) (lf 466983)) (node (lf 6241869907) (lf 891797393312735258) (lf 6241869907) (lf 6241869907)) (node (lf 2056403) (lf 720657313635139596) (lf 2056403) (lf 2056403))) (node (node (lf 10330428896601853558792) (lf 3187075) (lf 140748495257636) (lf 10330428896601853558792)) (node (lf 68723570810909) (lf 711654505716105244) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699612375) (lf 1112511166905303108) (lf 140202699612375) (lf 140202699612375)) (node (lf 9372081034554964132026) (lf 127552744914956) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 85771236016156) (lf 129755660517446) (lf 1302559)) (node (lf 7896134315035445444742) (lf 1117015860944044096) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 5460866824533992112136) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926889590881) (lf 8117459183229922230286) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 936836693758705690) (lf 1006706695)) (node (lf 163834346553390) (lf 109963646165050) (lf 163834346553390) (lf 163834346553390)) (node (lf 5839167571) (lf 1044912086343639052) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574827) (lf 8117459179931387346952) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403111059) (lf 3178845) (lf 990906277968969808) (lf 10403111059)) (node (lf 1466519) (lf 1026938375871692886) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 135802303807548) (lf 16846119067) (lf 16846119067)) (node (lf 16980582645) (lf 9445426597056309575692) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437539397651) (lf 9328681024) (lf 8781541995173441486908) (lf 32437539397651)) (node (lf 4362592287) (lf 837755300114546716) (lf 4362592287) (lf 4362592287)) (node (lf 1585337444088922192) (lf 13959618640) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224768237) (lf 7674512145478718750734) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122608365609119) (lf 954870333990141982) (lf 8707854109065387671632) (lf 122608365609119)) (node (lf 1044945627757707400) (lf 1117015860944175200) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131407277777123) (lf 6051171642093026263048) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304291885304) (lf 140747018862606) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 9740061028098481635332) (lf 3359035) (lf 8560172040397571784730) (lf 9740061028098481635332)) (node (lf 7449468943) (lf 1144021520219095098) (lf 7449468943) (lf 7449468943)) (node (lf 12544308438262509879364) (lf 12013649934) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139654017630414) (lf 130851011411976) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 99516339658901) (lf 3424615) (lf 1071978767843180638) (lf 99516339658901)) (node (lf 3825541145) (lf 1144037463741677664) (lf 3825541145) (lf 3825541145)) (node (lf 12839492372788973043740) (lf 11006828580) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2089207) (lf 8117306059743079727116) (lf 2089207) (lf 2089207))) (node (node (lf 8043618171440365453450) (lf 1026904287253135384) (lf 8191246189211708604484) (lf 8043618171440365453450)) (node (lf 1441222253865320504) (lf 1026906484464451612) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7181492323) (lf 16577708126) (lf 7181492323) (lf 7181492323)) (node (lf 9445872513900345000124) (lf 10738581518) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805813401) (lf 107214866432040) (lf 130857453863016) (lf 10805813401)) (node (lf 1925327) (lf 1112466082901360648) (lf 1925327) (lf 1925327)) (node (lf 66528037642343) (lf 81372987424776) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178761) (lf 8117261028144852451348) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p37050 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0220fc425084e1134214842b07f2105c20f841b26664cbc99b8fb1234e46748bf8f1900e6433491281d503ee41f40c68b6ea66f4ccc20b83f707e24cc499ac7950cf94cce20d84172322156c8cd532f882e109c8c98417084a10ac2a983f707ea0fc499793310f2a153433b83b91f560774862533188524662997c417085210ac2a983f507e215242a387951f6e0774869532d83ba1522978c04525e14cae0a5808aa653016420a849107454c9e11b9218a64b010404d92350c954c8e475890e8a9f016c1d3454b8a9e0ff42a5532187fe101c2a4531f825612d2959c6ff06e24aca3d1c6ff0f454c0e39186f70f5a199c3c54b33851e03fc18282b6965f0244190c29106412cae53c87c114e92a8e5978b2b153e1eac5514b2b8f6a1f045994b2396462a6c59587c5163d4a8e13c928895eb167492c41f1a63e4c0c0f892a315e94c7e0fe89d913e21f044f6531d8aca146245dc8bb07dd4c6e44f88bea633011498bc097262b1144989c813111a231a190c36f06411c7637e871ca623025c4068083100724bc401530f92822422986c7a90942493e37e924ea56f4adc150530b8612493a93ac02d005600640108401025249d218dc28902b60c6a984c28906354c1e048808f260b0b5c16981ea93eb0d6c1b089d710e227d24a6c94f12994c0e0f88a9aa60313240e3816ca5ff1f3c53852fd819e05b297dc1fd0406263297cc095000605b244fc941113d26b693e839883eb07d44d652f782da4bd691d8808a5e34bc404a52f3825a119c25b52f1872e4bbe409888d114d4bb6456892f1031252e474893f1179226644c889b129521ae49b886aa5d703b4150487f929e21fa974c35b06ba287a973c18d1ff121a6048834b25211fde3fb886905414b962d386c68957048422f84aaa5c7408c15052bb81d24aec15052d995021f3c55552cb8d7e1dfa418c83115e22c7c3e68a96906320c496587c915154b2e3e587cd15e1128696584a0a5a31bd4367922d0e1a235696c88d4a48b092c1679245109549e60e782cf24f220fa965d2cb25a140960cb90249db7065476d52d38466288a438c37125a51fee3fd887085430a1c15052e18dfe1cb43cf52df928e233296ec9a10f9626fa96dc18920b924ee49d813ea5b3253c4984b2396461f043de8a9696472c8c3e58a9ea5af4ab409e52c786021bd496352d5a58a0942428c91f10a104c629e8130a5a7024414887390651278608d811713c14b4655187cd15f94b3e4498935926e24d256cc11b022e2b640fa89e2a59b1b9c3bf493b8ff224ea15dc28f05754b2e3d987b515154b26396877ca58f094438692c590a2247c49c5023a56a24ca0f8c1f115f21f0454541f18f7e1f3454f41ed83da0b8c0f841f586e607d27fbcff7031a408a961c6eb0efd4b063fd8898905b24dc41641f58122023c09681f491b32364480c91f12014afe37e86e5060e1c6a95dd2bb0279248e4a3882a8ffb1ff449186aaa57b10241fc81af0a294aee95a882aa57316042f852b791224ad64a38868a5671ce43d148738ffa21cc16752b19126213e49b884e91f7253c47d52af827a0b3c9228828a55b20b449b8892923b247c48e52ab85fe09440a08851123e20ba954c72d0d8d4a9e4478376a4c31cb4930877a90632a6c3e78af4826304c417647f98ff220c20fac54503e948a61489228a54b0a4437f87390d8d0ad614782b485730a3c15c4b2f96562cbc3d78a9aa4531ce491452a38f8e2caa950c8fb129e212a94fc6290c994a764a788d4a5371cb43d052998246054294bc12902a14a56107823e904f244c413529388ce12723c2c4d502f50ace14782b28f031e143578780a5230a443998326971f0bf417b8b8ea51f1c0c094846709694a361488320a5171ba43c1528986ba4a1e1bf9285859e491444752738dfa49ca2e6c701047a16242f745c78d5e1afc24d41558b8e1ac42e6414d82aa0b5c0a6528397862f8c3e58be697d72f145f587af17d94a060d584910a2949fe37685c2920b054c0ef82ec8fe71fcc482527d9216228649788a0a4470154911527b85060b3c4319279926e21da1e0c38f078112865978af50f762a6a24cc4990d661282432c91f10c949de0948152a4eb04940918549081200d2939c3090e3d49c63708718a4df04b42a28373096a1afc3d1526d927e215a935c5990c9549a627e9267901e238e48988e2a4cb0e142d18398a4c70e142d1804b07314986136877ea4bf00f4123808290bb1fcc42e525d8c6a103292dc3990fdf1fbc450525980960e141cc822124af2294423c8eb108d21664a08858a46f48dc42c525589b61032919c0432466025a929c43d0cf549460328082a49f1b7c38e524d928e24923f7c7ef101a025a454c93f1151492e421894110014926314864aa48f0b3c4339245929e21ca921c857127e2022920c06b015103f61b9872d01f948fe1f3825ca47b202440ac93f102948ee49f8832a47320d491bc941102d48d648788eb102148ce10e8845901a24bc42252318b36192a164c2c105920dea917c4f10daa1d62478c8f311e148b622f84a881fb1bfc29e87d70f4503de07b80fd006948ae222867ea4530dc4194522786e21ce41925225889202b2911c419074948861af837ea43f02740ff81bca43b04a425a4bdd8df21bec5ee521b85e20cb41bc52198af21762383c6f50e0d) (ReplayFast.packedGroup 6 0x232423243ef916e0fba458c8b507dd21ee45983ee90f322e41f7487791620fba167c87b059d21d643c82ce904721dc167482190ea0b3a06bc82101ad1fae41180d6802b1fac00a47f58fea00523f8c7f100291fb63f680148fd31fa400a5241886249029e8c05107494c2e37e930aa6070dac981531f88de4c7a94dc6ff2535153e1c6854ea5731c0495c478581221e125c7c301171d49be37f926ea4e31bf4938417d812205f20bcc09102f105fe048817e830302440c043c5871e0f121dec38f077948960479224815b023c056479f8dfe1e7a194c29106510c9e14883268f4f1bfc3d347a18dfe1e820bdc09102f511c61c884708e3f1bf438f471b8dfa1c6a38cc6fd0e310e8e1c683a28f4b1bfc3d240e3852a038a15bc28f056d17c638085f08beb1c042fa45ed8e0217b22f7c7010bdd17ce38085f287870e3c1e143bf871e0efa2c6c3930b190e861c683a087530e341d443a7871a0e9a1d2c38d0749084e1498212a43b1c0c90e44b38e0612ca25ac703096912e638184b8a78f0e349e35329871a4ca24fac35f13e92f7637a8bdca4470e3491153cf88e6145297bc185019e4bdc04d53cd85da05241548108a797227c40053bb870a4eea9e4c5e10d8d4eee9dd8396a78f016c20a848f0b820ea29e2c44108194e76269939ca7870fc41fe8514922b23ac48a53c18b5216dc36353bf871a0f841d253258c524c92996c447099e159499653bd889219ea9ddc0eb01014ee603583871002205c45580810106029c05483af02360da411993b2a76f01142d1925aa76b173c30d53b3883e02049d8c2ff24894ebe22284cf0aca1522950d2a104954eb693e864aa75301149d453ab80724ea2403c88d100d4ea622988bf274f202c04a53a58ea613f29d1c065083d493616786ab249a21d29d0c6e70f054e7e0f082eca73b134436351b5a36a10b421791e4a0bf3ba40c5905ea73723d443ec2cf113621f29b1c7e326c61f9241ac94110694e6638887e6a72f1b7c3be53959dc6416e85e818d20b54e4e400880b9282202a9c8c39108194e3e1c6805b0749455e8a8874922ad4d260489348a44f0a44913538d951a2a943d98a9ca717133c28a53758e6e1e8a831c7530c991c5601c871490af4dd442b432585220dbc1924ed1a0c6065c0c78ed0a0c73bb40c59062a7131b1c9b78393081923fe49b88fea70f05c40078260a70b119c3634925924a1aaa029c053033e036c088484191e621029c1c38d07aa4ca29c0c0450b32496a9bec4fb11c222fa935c457121324244a088be810f10549be4085810e000404249ada4d616644d6537d871a4df4289537f891e12249b7537d891e12249b852f38e064bca9bdc0410076372a9bcc0f3104b24bc4125377819e05c29bac93f11394dce47788d7926e235a191c29106454c76267931ca6e310349b7c63d0c761b1a9b6c2a905d946d649191b7086646d2491c429084e4722466c92311994dae0d58514a6d300c420653678266042a9a3c569268d4d963ce854ca6c71b7c3c15281882a4a029b0c73306454d7e1c986c6a6bb155c27e535b8922042a9acc3e525f9244e23984fe9113244c4444813911a204a9abc18b01314d563c7867c91c3250447044b78e0612da9a9c4cf0a994d3e2678795269d4d46267934f8ac615329a6c09101b61e129a5c03926614d2606d84db02f54d0601c8096a6630f9c99e532f8e061bfc2a852f98e061bfc2a34f7187ee0fc4419c5e30cf51c5604a8809101624fc4a08833100205b4004808283bb1c5420a81dd08563f5438a841503ba20e605a90e68e2b077421590c9016a4d02379c7150d8d07760ee842b0ab63f7c226c0b521e1107e01c808283bb4cbc20f8425085210ac8e083f507e2154c3ca854d1f7a077486b4421922620e220fd34b265e4cc4210841f089a10a421583e707ca154c7b886f325f2480c3a9916c8de7105437980b521ed3dc620a842b0aa60fd41f887950a9a4d3c9a68f7103164d227b8cf711f0207948314f7183ba07647b8534fa17607747d0534987ca0fc41fa85530f2a15340df9348a69b113421583e7267643b40ee8fdaa69710ac7d7932f0852154c1fa83f1269615343ca9198a6974cc4997842107ca06fc0ee81e520ba42dc0c593498132202449f8833062205ba998d32f0856154c1fa83f1269210649988faf0f2a15340ee90c8a69310a42158eaf0aa60fd41f88eeb1e8607749a3c7950a994d16028808a8edb1d8c3b686c6a68701b41e583c0a6833f5420a8fae88434cbc210879507ee0fc433e4fb787ee0fc42f18676884310a4997841f08424cc420a91f28de73edc20a8fe68843024c226842908560f9c1f285530896138c21092f90e8213d41fa83f126821bcc2a687950e2702d487746f380e60fdc1fa83f307f20fc40df81dd03ce07a40f28ce519d243bc87690610f2a41f4487854721d6026432584ad1012163c2cd893f215620cc02d816f02da0c3406680cf0e7e00d48058211041e0aac36382ed092a1c4c37953419fba4ce63ca87e2a5f30fd41f893410f2a15340df93391efe3f6c0ec8f6f031a1934487c907121e24fc475883310224be299cc1dd03ca43b4830818d26714d06877933f816a3f7299ed333012d4cee3a981972673193491a8098a66f0a541498034a66748d4326532f884e43a405a842708563f5a83ec5e30792)) (q (ReplayFast.packedGroup 6 0x540e21f83c0aa032054a7454ff89b607caa7ec6350cf953ee44e9366a9f3207c45d534983ca4d22a73c6ef29cd53de1cc88a5114e211c403821d0016020aa7ac3e12445492e925821ca9e7163c9115257a4ae08721b1c36324f553c62179458a9df136426b94c4a9db21f449e54eb8c5221daa74c06b0862029a9b3c03f072e02042399366a9cf08a415a423d8c5221ea112c581047a0894109547587aa51d2a72c3e12651538e2209370a9c318a412e54df861a0982a6ec17f291605eaa6dc2f70e11536613f924090af215c1cc54d788e60e5aa6ac73906e21e82a69c8f1116d53460df9380a99f0dbc0bf542b809250aaa66c8eb0ead532e233849aa993171c31f54c789be1374a62c5ad0b7a1b1aa61d3e9246e4902a60c5bb0459162611e8589042552fe1e59328a97b22841cb54bb809a12449d9810b02221bbc0a582b4a973163c91954b7825a12e2a5ac43310ed52ce18282b6894f129c92654b18916519aa57c1e703d20bb2a56c1a301b605faa55c40d02fe1cec19154a9899e144aa53c80110164eda442c0dd095a11c2113c22700691aae44286aaa94b0ec41d9842d095101c6317825c80df01bc03882eca7ab10bc9ea539f83c64e7aa51c4cb099a120c46888b6a943519c20652a1846e4a84494549fa64e0602a4ec87310960942a4dd36f24a9526631482612486026246ec87d11b9525e91b80aaa78b0e3c9e25495837e029a027c04f0115524e03b82eca6b34d640535491814e48f404a548f88361dd4249851aa91b18d492ac09124a9522e1b7891ea913513436354878b7e4ecaa42c24724a1520e1e580590922042c0888125060a054aa40c05f010151aea358094a4b7110492d547f8bc6186a9e2c635278951f604a8827101d51ee3b7924ea8f31b94a275477838e256aa3ac4170b664f42a39c435038e02aaa38c1090de2042aa37c56f0a3151b604b946ba5de0e62a34c80b012d519e31c86370d8d5196084810b0de20ad2a31c0cf030a4c02a30c3b128bf173c33d53e98c5e08249f4545da73a1b1c31c840ca8b718bc43b54598c5e21eaa2bc38d082e1032a2ac6c30969044e20b8112a8a718d44195435886a50d2a28c6c70bc21632a27c3070e39513606e8470822716fc9c7410d8226006c086544ba68251269c9841ea88f002c91953cb8072091ca0993cb083d07560ea80ac8ca3105c2d685bd073a4e7428d86510819511626e86c6a8874e4c04b544191fa23a42d2543f883619649c8c7750eca4e749c886c6a87b173c1d852fd830a4bf2a1dd393268150e60c9847d25e150de4068803010150d60e380a6a867106ca18c76f0cb1486e408880910ba205490d542f801602a2a16c417079616fc9e8542b88fa0e5aa14c7e9284d14fe236853f0969509e404809aa84b016c2df83a8a8471f9c3f2872d0f4d50861b887390f4d4b962d892e4a83f16042f748f98b4a23e4459523fa47e4d52a0ec7d50efd506e21b827f26a921d64808874a833119c25a5417898605c2a0ac8130129504e2ce8398a74f4e9c45554118dd21dfaa07c8a90ffd4fbe496879527dd50363ca8546a817033c0c4816ca8132054053481b8842206c05354078e82193aa02c20904b9500e2f183bca4ab111492a540187464ffe37685c48447011c11180f30b1e11cc1d453fd80da00d29fdc40712594fe694783bea7ef18a410487f511754fd69e58398a7e709749f8c85f11754fbe20386768b5708442d553ed8c0e020a9f5c19927a54fa613f825ca7cf173c25183b4a7cb083c01a53e3898605ba9f0c48d0d8d4f7e0c9804101354f7602c83a8a65717a42c645c183324caa23bc5af0b821b1a232c4db1259034623b84a501a211929e6c05727994f6691d84c327b205b29edd23b098605c49ecc01110ed4f5e2619376a7ab174c1d853d381b605ea9dbc03901294ece20a805909220ea29d5c3c9265120ce2208832a703017c0534145828a0524176536588820efa2d5c5ab26c3177c2c6535580be02a29a7c8990eb14d1e221807301594cae06d810aa64f1ce41b88322a5ef071c9808009014d496e2f183c0a45b01cc467521b8152002c12e5219882a4f428dac039276524160928904a0fb011492d495b80824bda4a7c4252755251e2128452928b0e149c04941870a4eda49fc63d26a924de026932a925f111499a492d888a4d1a495c44526c912ae37d84aa92531be499349278df248622edc6f90bb5177637c85dc8bb31be42ec4397870a0e5a1ccc385073112a637d84a8924b1bec916470b8dea1c2a387c6f50e1d1c2637a87088e1b1bd4386478d8dee1e323c5c6f70f150ed61c383b4875b0e1c1d643b3870e0eca1d8c38707610a7e143829e85470a1c15143af870e0eba491c35b2435247e148936091e746d42128922919f110483e489b888a4d3a442c89b1109215644d8854916b24dc45a4823926e208a446c937119d1fd644687f490bf223442f4849911a212240fc88d103d21ee4a0887a802b250400a48439282210a46dc8f311b5234647988d091f3247c47c48f7928e24923f5c9470fd523ae4a3894491d3251c47b4881928e220206bc94f01ad21864a78860907b253c41e48c991d6256a445c8eb11151fb649787ec915b24bc4564877927e21da3f4c93f0fd122e649f88e88d5724b435548b792561aaa45ac9270d5522ce49486aa88cb) (q (ReplayFast.packedGroup 6 0x1b7c36486b316f22ddc5b98b5305ee48745ba845f0906234c96f87fb12660a8c2ce958696731dd487648c39186114259bcb65166e03ac59c450d8a1e1ba4375960b021a14342a987750dce1ddc876856d0aca413c5d183a9006e015459d5613a62a02525d1c0bd232e012459dd16b1e8257dc40588bf23aa47e42138450967303a45d14b37966e2ce40778b3aac171dd4b05561180e6110c1df54038882500ab07c129096d583617182d302a5582e10290ecac1308641a35369a6d205fab03c415075158160df9224ac07015c0879601805e08b2a76c35b29d957fe20a8051075157f621895b096cb2cdc5a880ed16c957ee2158450abf3071c9c055f783220252afac7750ed64812af9c5090dd21dea7f7c53d06e61e927cbcfef1f1a3e5c2cc8f989fdf57cc2ce85a31fdd57ce7da859b1f65540e25b95030969040e08180f900692f5e23b8b9b80b60ea25cbcbd7173617fc5cb55e780be502404155db819e0104aed8170a7eb0a4414795e6a7331dac9cc486590ca2252093c03f27ea57ba091c127024600d2af8c1ab0922016408855ef807e0202af6c045012d57ae21580a8abd306bc3b98516abcf06bc3b98358a5ef48ec40a843525ed579640588bf08a5578e2cc8398a8d70114a3555e191420e62095c12b0069577e2ef867aabbb17a41e255db8842203c04d40a580be0292956d2ad06f54ac61ae8233256157661199288abaf47e40e38fdaabab10ac22955d3a636114a5bdcb5316ba0cd45bd54db8da2536aae8c87f12852f5e305860117ad573e02287ef072d573638086ff0ced572e02f8082a60301d41e04bd38c261c7a5e8d23926012e565ca8bd317a218245ec4bd38c0e182c5e94b9597322e6c3028b94ab93202404b55c7887a116aae2c625085221daae1d21b013157060df8548ab7f0634261816cab7b064c9ef95bba4ce13eaadcc4bd084e21eaadbd3132b3956d6406880b114222fc1cb845108e6154c28b451d80d60ec228bc51707ea1472999d333013556ce0ce8784ab6301ac1d755af89b607642a4540b8986502aad6d31308a956ae02f9355014e107c0408369022e08cc8da55a9917a1142ad3c2a7021156963148260ab4701941d755a1a6360e5aacfc18d2b3b011404a52b185f24ac2acdc7a50f3e0b4c357871cab33136c0be55978d9e1c2c49e92c124414ac61288731a5620dfa397c72f0e621032acac30902a5564e1b5878aab230f3c036925aab1f0e3420a840cab1b10740d68514ab17010c2cd9512a0fb0e1483e55898e5a1f5c3bd55878da21c32ac2c7292611560e391878aab031bd4385870f02821a841218872aaff0d841bd43258d5a1aec24e417582ea0c92abec427089e252c297557b86be55663e082fd2ab21c2aabcc42b08a654c405455778e5a1e8aabac017078153e6209845aa6bb12f49ae54cf838e1324a7c80a6a4cb203440588a124ca533c1cc5573899e111420655718086025aa24c09700165122ab7c4290d0e114aab2c4510482046cab2522b8f2a48aaab6d3d50d0e55aea8c8946aad3156c344844eaacb15542ad9564aacf145428e84bb0e8221dc483864caacb1a4c48d956391fe235c2ec86a709515586104955f841a082c2d254cf80ca2004455808101060ec417f92a090db2144436484da99e4f4a2d2c24b109a1692474c19d09aa1452426c8e9109955762038514a77700fc45f88c11016227c40193bb0129556e3849559a59e0de2aabc5632819555624a93e0aaa703340875551837e0c8c0c0554f89465032aa6d52508a1552e26a817ea4f349e4a99c0bd21755036222940ca81350243ff5279a4f2390aa6fc859101618a443d809709760014a6f817e82c32164405862910f6026404b8161000a098293cd1592a6649e47855549833207649e95279a2c242e41f092792175551e37e8618a4f300e4aa3950d1a36345c01c8451016a49e47d055479a36345c01c806501ca17dc04b881110122034405885d1152200c45f83af07624e8c0408947023608dc17f813d105220bc47d887310a20c5c125820904b6098433286310bb155162d993b2aa6754cc7215429841250a2aa1c7ed101954ce8ac83e122c242e4a9955418ede15bc28c9537880e1962a99d5372a66458478581571a2e42ec68d80b51f4254342289279812e0194404880d102a22a44019355014e0ebc040808304f209f4090852705fe49e2a9bcf0b217654dca9fd06f030a4082a9bd53720dd54f631c8637091e54ee24486c6a47b48f4a0d553780ca0e1ca998f0b20420254067880910161fa41049536aa73082400a553780ca17dc45583b10df2345c78593b92a6b02d47d05533807200ec760552d885654b42285531903e231aa97c877117954b645e8815270154ae06784c327ed54a634686290b36192ca8d884990922442a93c68d007a52144a39525900e231aa91c0150fd71fac4105517884a545c4a75521848e48caa8fc76f0a2542e621590b8aa3b2044404884711520ec430085f90439546e104821caa2b109401c951128d25452a8cc8ad11815456032880111565452a8bc065012a202440688a9100654561d8860127455136a26936eaa27192c91a8096aa2300e4a87c9472a1b4c4c04b550b898621ea85cc425217202d47cf55098082025aa83c38f0b0a160401a83c3078210fc98f5505887e4a3aa71c38f29c5) (ReplayFast.packedGroup 6 0x4949e781f9055d4f3e0638152a61b03d407f808f10d2267418883531f410abe064930d01ea03fc082840907f2023477582af0316063485d90e70e8f0d4c28d42af81924c34a3e80f501fe0c14047898d194e15842b390e721e24f3c4e3874d0e8e42ec157871d138655ec4d053cf81ea03fc9e7547d81ea03fc082840907f2023428a8eeb21ce06344d88ad3279f21a44ce831106a642ea986c0c9252f024483042b3830a063482440f58566032407a42b3856603d2653cf7f038e43a2159c0c7029903d61828091011a03d47638ed90566329c15b8f0b0d5e0c440c3832703fe2672653c2b3011a024407a8ed91d8e10241fc8ca70306062479d9297040a146294bc08d01ea3b1c0488ed9194e062479d82b3060a1dcc7a28409080207e410280c3261a4a5c0a8854905c655da95ec55b1e89329e195830506a60d24132835105721b94377962294c7071c79e42b3811a3bac07ac297026602445318ffd0082329c04a880d104a03d483084730122331c7fe8305051e10241fc92bd056e0acc35986af0dd62f5c83c847d2126146c1008512a57b11cc0488ffd060a0fe400c9275212611f483c83a90dde099415c5275840a4af2653c0910306064c0c89061212641bc102840907f20d4c28c4a63852e04ccb12830528fa40f42158a63031a402c82493cf1012205493a80a700be329a93ac1c72096159493a80c302a1589e05580a90016056c12d53cfa016025c01c8ca7818637fa531c099052e04ccb12947d207a10ac1828809102a402c531800f0012029c0b194992c4e413a531c29702665894a3e880925ee412c409903d08560c141fc9629209e18a4531835306a2257498e88bb09864122531d23b194e328c04882b720421b2435786f106224f3c1938a63293205c410694a2ac530c14b13c26904da0aca006c00d01515896048808d011e3d847578f6f28fb0104067818528fa03c2b11c9c3136e1b344d089c7133a0d6caac562183123b62569d62109e613d45695621935213c44e3561f8faa493a939c6e324e51e663cc81df0a9923b64768530a52b179c94a561d8eee1b1ab0dc0d3022e05b25bac06116e9586628c8515081a1ddc3b3848b26bd57e621a95f8ac2f1b1c9b783932ae54f6e188862f27b554bea97844e96671b945995409a8120202b0ac1bf0266081ab05c0db27d613743c29471092e042aa42c0250b9a0f02a07c03d2909245e42f891691db23b440f80a6907710ac02f84532a4a020a1f4c06524a2503c9ea401187d200441f595f5062220ecafbc85d04c157d6188818f02e1074e1a087c70689037e06f81d302f5575e0c6816ca4cf499c04c55d3ab5a4f7aae0c555084e11520eec45303ba115aaddc429084e469aad8c051074d56361f1843907bd547e3a986252665524e214868308a94da604884df063e4da27e8c4311fa151861e6845b0a6e500a9c7c40f271d23e621484528c5b189431688f8a82b574caf1442180d622a4a3043ef8c520c441f78879084221740b8800f2b494f3e0c7862906224f6a9ddc4bd274945de01f8396a2e701141cb516387aa4f42839c40f078e0e827e8c8a9102a01acad880a7094657027d2c05f27953cd603283b09e234e742894d6983064f3a6b2c12d09692e9620783c707452e8e27e88e7a82a239a59cc0e108e12496374849a8d3f133c2b1951e890f56ec04c436386c60982240c3c9271d0b06243869f0901050e09089248277050c160813a815f00e4057407580ea524a286c41907450c4e97b880880a7014cafa87750dd21b9c3bb87410626143401d8b39232e10545cd81ad22d63d0489d819105360254408880b111622fc1a390ed016a3f6c21584510f9e114a59cd1d50afb0324876450d9cfa030caff90d086271dd41898e7d06eb030c876431380a601241c295f50eea1d04364850d174a2ce405a80c9174635a46b28fd1032257dc978946b00be2044404880d08f2222c4018081083e04dc09a80ed01ce1fa42be8231068e0d141ba831324992e963ba90ed0a1a1dd405e80b51e82014c02495f50dd61dd436f81912bee202c45f8fdb0856017c22884530f9e1f245d2450d80a61434afa86eb0eea1ddc36f86af1e6a458c86080bd016a3c447d2842b00be4eec22884530ab21f3c3e4868922e645dc2678ba50306061483981d902fa24ac1914ba580920e149788095101a200c04080ed1749553634884569e6b03248604f1d818639f2767c08903fe05325d1c0bd01923cd25c3c4cf087e151a5bcc0bb07b5014e3ba8053209d2dde02f842b1012203440a88030152029c04195ef022e0da411982ff255d014e02987770dce1ba43ba86eb2bea2ce45bc81ab021a04cc0a38b7722d639f45c38b8b816a3f6a5c3c045015e017c5c395ef099e552440090991016062cace4b7796721dd406491d496a7062c97b42a396ba2d9c1968b5280a71dd437486e700a62e8c20e8b77206606b602a83a880a71dd459c81ad1d9e014c7a040af80be10acaa6808080a72ce437486eb021a07e428695f50eea1ddc271958d017e014c05784cf054647545c3c55923f10a8e37582a3170e575c84c4b8797162e1c19c916a9d9f02f476741ad835606b47674ba39d9e4ecc78e4b79a09e2dde9d9919696eb018c4394b73884a568a5b2c31121312cee12588d3a58a1c323fdc45f09050a8e37586e90dce)))) (q (q (ReplayFast.packedGroup 6 0x2674130825b10e20fb44e581712c361bdc3d7828d2bb1284e15884790136204442e829706a2284c2ca8269221a4ab4188888904c21d04591862f227e44f43ca87de8b2b02442ca4a13901208d4048826920d64bdc89b459584d241aa158c47901362044445885d101208d414b840b07f2023400c840127ae09dc1148595142619ec33e82b10e5a1d04375928b0efa0ea43ca8a352b4a0d148b54a35846a024451a80c30192286453c87478e8e425a53cd2f70622459a51ac091011a06d4b17831120c10ac604d881110ba11e42ca8a35056211e404d880d104a204442e8235052e2d9454f8a7904b6296c53889fd14da09e413e87c50c0e1cc25b2c40907f2024483082030356144c37882b7060e2c8c3f3909c953f10241fc83112176080c0d58513204211cc06780f2942702445098b6529c209fc8b683112135284ead28a1304c128d62058401061a21c4ad282610cfa284e3179202856308d407a83f90122023400c81b90376080c06180c901ca0aa41588107075251f450c8a13061a21c4ad287e3240928662fb892107c62e52509ca1314322a7c51a92e92c5309e43984a13942658a417c92e906fe1cc444982cb046620b409e896cac532a3c52d9629152d1cc617c87310495284e4fe8a13141a58a63248b64a8fb1ea438e8b22a89f0c1c15b528b820e14442e3928a92430c1c38f4595846a03d44b189a1132226dc4ca89bf05f608cc303824b1096215442788fb1242224ca3e85948233046457c4595938e21a44ce82890dd626444db89bf0c0e26541ae80f512c60bec04d8809046a0a5c13f8929137658a44448d1b06f216543d4944eac5326444db89bf0c0e08d404890970e8e426a5b2c09116ca45aaa3ec7c50c9209fc34953d788f2026c404823506a60d444d089c708160244200826520d626544df92f704fe1f1489b913d266a44fa23cc09b102221744238809046a0a5c20580910802088423c835306a226844e393d727d209b484c920325ee19f44df91f90f8a1e5490253d78c9226fa992c1b709c61d62956c3070dca0ad223cc09b1022211c14b82210b1e086c10a885d101208d420583f90122023420082770cb21bac15a830708f24fa484d867b0e8e425c3038609163d1d1e20580910802178c84087458862108223cc2150816023413b83f90136204442382970442163c32c880910ba08d497b84788b2b48ec40a8963132a26fc4e182330c0e1b3438692c71262017c57c887288f3085437582b5060e0aec3a0823501ea0a5c2058019080200a49f4888922da459c33e879b0f2a1dfc8b788310a1e0c66284810a846b0a5c20583f90122023c7b787451f26082402182351f42062c188888901361d04408884710ba0884ad2858f0cb23f6a11ac08f01223dbc07a8019005208d40c18185031a3d847ea810b092211ccae78fae846b0cac04787451f26010c10480911ede03d414b809b06a62044404880d101e211c91d88e3043608842c782351ec20c64239810712c6271c17f83491342267418b95cf1f5e4ecc7ea84c309f6586c3e392ad02790c6607a801900520d4408542358b1e20940478209190202447b78c7d052e0fe400c80cf01e603c423986d905fe1d1c1d4831706323ebc1c284790b2a1fb447b8119046a20823a2c08f0e8a3e8499282731fb54c9604780911ede1d147d082ab1ec2061414b80cf28fa026c406882501e611ccb1483f900324f5c7ea847d1f5e0ea41d185bb0b1e0f4c7ec93250d1a3f229ebc353011e10241fc851b035e3dfa3a3c08f01223dbc20483f927ae3f541a887468e8b023c64080911ede31f414b840103160c441348fdb26ae52644048005001e083491d888902e205ac3a287530ea21d2c26484cb037e3f547ef8fd7116a158c9a888ef10e21574534488983160c4404d83451112203ab14c08f1bd200e40488f6f052e58a47b082ab1f42062c188809b1022222c1a29597011e0aac7d0808d019658b41348fdaac5b1d0420483f9011e1d4c3a58fd51fbe06aca375629811e37a401c8c8101223dbc63e8185019e026c408880d10ba222c41280f1026a04dc13282691f423f6c18886292b4a0d041a2825f04161d2c944559781923dfaa3ec04100863d841558f92a61b082410d52dda5ba270a57cc1172c362b4e1f280a6958748f49db495da0c2063487342af83164182082d061030a402a07ac0f501fe041420483f9012202344ae8ed91dd60abc10285151e76063c785835313532b4c57c84f715850abe0468eeb01223b640478eaf055e3cb407a80ff020a0c1420483f9080226a40fc8205131a268428a89b1038e3cec2ad8f3d15a61534b0f89c305fa565a93ac84f0495257607a80ff2c5249d4157808d011e51f4b14927501ea03fc082840907f2023c1028515136225749868ad31fa92576b14927501ea03fc0fc898d040a26c44ca8409020a0fe428a895d2c5a028c2618ad3013221a4404899d04b221dab14c0f5026602440478f6f20c2051cb158e10a4eb062c0c6962924e958be85d82ab215558a60c6818b01ea03fc082840907f258b428a96290556081485d562d8266439c0a38e772c5700e4a1bc05f286e025ab14c0f501fe0414182840907f2146c3758353056949d607a8105011e3dfc7d092751fa958960219316aaf72424326547d819602244d253cf929a212a157c305055e) (ReplayFast.packedGroup 6 0x8d407a8297051e102c2048091005600640108401005215a43cc813b198e424c0c981971ffa41bca38810b054e0aac103906b03b6010c10482ed012e2044423885d04424fa42c7909b281a1e5423384b7092e233c2f589210b1a1db43f0413b880215a420487990a3e1ea40348183046a03d414781850316063415991651aee35c46ba82a70556081c89a81db008608241768349028225d44af8a8b14b615740af88ef105a04ec12bc05f02b3550c04b4141845e05042ae8a6912fa0c5c17d837d1126223c411894d15b208c457e414191de23d441692c105920df415e835b027a25c2051c2b1046a05040e38069030a06fc0c180f501460acc0b6904a814708d4034814104ae0ac40e3815d02b2056c0c6818b037e060c23c9165055644d40218209012e2044404885d04b609841f580a288f300a400c80f5021612440b6919284af05740ac815b070a011404b88111012217440a80a32c4e0f9c12f40a38142028c3f4825710ed0ac6034814102b2056c0c58183046a03d40488019005204144ae810b092258bc864804304120e1404b8811101221743f480a104b50a9604880c92116030c7088039054a51e484e8cc5198601a40c1823501ea006401482070ae20ac483781911ffa4d04085849116ee41e2158c35316450a96152809100d2060c11a80f5052e102c20080c31c22081c01c85652126064c7fe82ab20d64d0410488111012284c423827f0436426c12387470cf50a960488069030603d48378197212605b62b28206828308d40349297012206fc0c180f5018603241038e112116154c2158119a62a4d02034c0910232418403482a502da05040df8b2f133a0ac41bb831122c90dde26195d725ea0262158c00f00060ac20a0c0f500d2258c4c882ff028204644c6811719c6339c4d095d9132905b607a806912c604644d0816d0082402c07a806912c626840b6804306560464b1742ad8ee61462152c0f500d2258c08c82a5219201141bb42a581ea0a940348963055a0dde0b689a0855b006401080f5011601a44df89910052010402182ad021657fc114901a855b0f54248839d209a181c4db42a581ea01a44b18019005226840b68039008a01046ff935b1ca101a608c8091011a0d440da81b9020e01a401c80450086388c86490ab045257fa034c3770122046404683510372050411a82970562026c0078809102a48ec03490f1055a158c1528741146a4182156c091011e074a034c40b0122029c0348435086e427484a892f21350a9620483f9012202340da81b9020e144a118c7290f19074e653906082830464048808d0f5251e45698b2325ba0d5428781b8823304644c8820315a604644c88a0103ee03d44b482fb139e045c0e981410ff2225c91041d3823226440fb8a0113ea273c07a81d312d1082e01c805f294e020a0e9c2fb022e024401c82b102da0a2c1058cc510e6223c910411983a6046411889f506ba07dc4ca4231855a27641b48a2283a71ea45698203134226fc3e594791385046607a81d3023226fc4c28a97040607dc4f482a51569074e17f82f912e9046606180c901ea2a6c23c81d3046208cc158896d007204620e9c1d30e6111e607a82ad12ea276423c81170e1d11e6061811900720ac411883070dca1c7c4dd82170e620ab454089a113b2080c1a882a52559046617f82350122384404c88090232050495584cd0462010c23c49bb937608dc54f92ad06a2269430a89b6953f08541148731151d26ee4dd8229155e184c58049bb8dca0c1c9568351134a2f4c4dd4a9b8bee181c30586010472270c5848a9b15722c5c0fb837f07c60f841dc89ed11260e741d58ae511ae12ac5674a9785fe26fc54b81f706a20dfc4f492ad1126223c08b8b1f126a20b4ac0470f85fe288c54d82330dea1c3c9558931007221cc14582b0854b2b4c1148a9f054a2bac3038af095a71ea4a3c8830953f08d4064822904d2045c17f80f5040e0d4406183f90122023400c82a50bee0f8c1d486f1020e4a2c49081bb16ca1f9c27181c71d02365c6cd855d04864e6a152c235042a045c17f8409012213340a0803900be026c1588809101a0a2c11888151006506c8da8cc5038e0a92266c82f0ff2214444b824b06fe4b4a265c58f28d50dde005800105610ab60fb89a083a7010c104847882db0ac41058297046a0ac404d8809102a48ec005800f00d207140e982fb023206fc97b828b08122a7c0b693d7086e0a94411889315a50a966be923f1b3505b614b82350562074c18687a902da08241888cff1a3608a415282ad06a60d4438e962282db0ac414582350136202440a923b0016003c0348119038a0a5c0e982fb02d908e6372892083a70bec04d88090232205491d800b001e01a40e281bf25ee0a2c40688251022222c0b883e50986133426580a904724f5c0e9882310e620844498829027a03cc145820d11ee0ddc36a888883a710242008d7d19ce35d4104856519fe153413288711a36074c53453d7815210249448d7d19ce366c13f923f925a364a569c31106f52a7e17d8ce702db208c449831106ed01a6569816c80cf019c0348822823348ec40a8118946b222485d4a1390122054408885d247d16560618e1085630ac41368a13132203d423c82b10b2a26844b18297146a29e6134910c946b0bec04d88092476204442e83111112)) (q (ReplayFast.packedGroup 6 0x244046875909c613d44db8351149a0a8407281b7093607fc0fb845d08ce25fc4f28add13c2149c25447298d96182c38444cd8f521f5458482fd0b2a0d4c52684cd29b516560468277042a2834515860b08f308cc125437b86b61ea42ee42a786b61ea458882a712b24b041bd8479136e0cbc2ee447986b61ea42ca8aeb08f22c3419885dc8e1f1b5c15045dd86f20be4506447986ae143c23c4595894202342a987e306ae09dc294c06703e10dee3d48b11054e2564960895111020dec4db820315d61f8c1ab852886f70d6c197837a89431ea420583f901222c1432c877125221dbc53684a116121f543ed8a8f16222bac1ad84790a5226dc19782a712a2256444092c106f756141bd815b05f627940fc897e854f0a9c515452981224a44536872906b607fc0fb897f13ca0bec294878d12b24b04159837a8943024420583f90cb21dc49488a6d0ede2c143d4808d151e0bf423c84a1136e07fc0fb81bb12fe2794072811700ce04f4526882b065a1b443fb44a186b60bf4197837b1126223c49a887f09424c2434d8709099b182c50644a1811a3c2c0c6916488f3024404681b9136e0cbc9ca43eb91321d5a18cc091251a0c9c16986af0e3d0c5e368829e85931bac15a42b3865a019c52642b194da0cac5268091011a2c341ac86d70e4e4c92153c6670f721ca4ac942a58e4e4c2212fc7230f1908d6a3c822c83eb1b7c93041f180560064116414180ce10241fc8091011a00640148f43213605040c1818503160634877905122da47cc0848149040a14643b9924f1062481a0edc81102bf4c8c94f4141828239fc06190ee8283024484d808f1fba02347a180390136202497b91fb101622fc40688032476205402f81410aa6364c6c7840908023f44041808123820bfc57c815f03b6475c1e383cd233247fc4a28fa5240609a489e41db8aa61024200842b2baa029c05481bf038a09e42a4887d0772240c0ed8a930c0217720edc7cf2511057e55a8a2715024b649514141a1de05040478fdd0122426c0e391fb011a3d0c03380190052076c10182050aca04244cc896323e64144261815e83b7023c7ee80912136071c8fd81bf011a3d0c0338409080226c42a68a4903fe21c44be8a690622059c8b681a9035e41448f9815f81da56f20a0d2fb136207dc4f140f581220d3c94840a3929a1e2a034c0472a55019e046806901223b64051831100ce03d47a29479028221c44348aa28283296c53a8b2b0f6a1f343758a7d14d2143c93040f5811a01a40488ed901460c440338183011e3abc14b840b080203d41a08887020a09fc7a1867d10e2296a082d26d2476097c12d83ed001e05c207ac08d00d2024476c80a306220cac0478eaf01ea0d740e28a1f165e274a07ac0a3065603d40468069011e3abc0488ed906221ea4033840b08023bac082827f1e8619f40fb88710f2a298c4eb410592da041417d895925820dfa082c091143e21c41938b2f14721c844e981c70f19028e0338069011a0d44785406781ea028c4b1808d00d2316462a808f1d5e024476c8105138e050478589a105f60d244ce835b03b6270c37283070e3a1ea41bd8893105a3bac13282b901ca019c09e87e3040e046c0fa414186560c444ce899110e22cbc17f89cb134226343d7899503824a8a082c0a3011a02440348ed910d20d4c4ce83111e15028e0a080a310d2023404880691db21024082832b030e063c1888ec71dd63cec52d928115a621a44fe8069011a3bac375808f1d5e3d143b782770192030c10a8229143e4ba450c96288283028c08280a3011a02440348ed901ea00640148187031e3b1c18c8f3a820b023403483531e15028e051808d012201a476c808f1d5e03d40828f450282057c2b785691e763cf40c481c700ce07f44b34067811a023c0348eaf01223b640828f450ad23cf40e3856f1e76130c2a98c5518b207f421a89d913ea0bec1bd8893105a019c09e811b11d9057e04680691dd505060c78eeb0ade3cea082c7a928f22c8a051c08d00d2028c5698f448147023403480911db210241fc85191e76063c7858eeb13521bc40c48ec7054e023c75780f5081610043f182070fce028c13f8f4301921e5433d8f2d1e7a2f4c2aa8aaa814706fc046806901223b640c48ec7031e3c2c1558efd0412023c75780a31e861e5479e9473102e2164a70826d1e81028e21b949727d101a601480690306006407a809101460414085847312ba1244ae790c88277211411040a380d2060c20483f9012204ec051856f0a321dcc0a0953f031606447fe41418812060c1fc851508e6024424881410316573c83c4141ab9e453a051c13b014601a40c194790282062c0af840907f214640fe89f113b227b44fa81db8d9655620afc069030604ec0a081850316057c375947901ea0d4c00c802922de1df4810872d02161424250415f80d205040c581850276060c07a801900521de48b7902102161424569414181220a9484e81fd15a504ee0518069012204eca3c8141212642740cb81f106a641ba0a0c13b28f2028c034818b031a45948fa835303e104ee0518069046a04ec0a0818b031a0acc8b291ed055610d489a8043012e06344048815014e017c0618e76828304ec0518069046a024484990950326065c21a8ffd20de0aac8358043012e202440a80a700be165209dc0690306) (q (ReplayFast.packedGroup 6 0x143602a850c835b10640d645ab8c7616aa506c703263d028613680a0940318bc13049eda47205ca4f2c15908a5278e1c7840c914718bc4e74257a48609820acd31b0731028605080c5008a0e14146828b02b2228c134809713c6095c408880910ba1fa402f8c271812106c04884d527d24f146c74257808a0e14146828b04ae303a4f1c045070a0a341458257182d2786a3c861882b301141c2828d051605624e7c28905160982131c12503e50286050818b1a2d02861c2828d05120a2c4f2959d1022202442e923b02d605c405083ed04c5228e0618ce2904f13540ce8518863b0e6498d956e818b03144e788a3104e278c65140c5939e227491d831d198627844e788a7102656740c1889d102a03146c7839519c6013421b81472c1606fc13f80aa93c3273c1c28045051a0a2c44e87e900be48ec18e80c51b1e30246068897185612f45004531897a14c24e7c9e1139e328a4a5c94b0a65278602289f513c2330c67194d713d9280621b8385051627c6317827f27e5278e23e89e293c330840628d8f008a0e14146828b00be1fb440c941a863b06344f440c5818a031c4f840c5808a0e14146828b018a05660358158818b27c40628a0d13ea273c1c2828519462fe46a78cc31842280406d805f002e01dc4f28183032e345c671831d13c128366a783cd1b010316062838513ca017c50689f0943306640eb8206941b031c61040c5832e273c4f88045143228341c2828d051632646498a1f073222743f4805f018a300a50fc5990b3a32b41398c96943327c421e8045070a0a34145806b08621fa43f68015113a22ac1cb83b109da173c45886230cf528360c189f513e201141c2828d0516031c5068a1f1432095c6044a1f808a0e14146828b00ae095c14582871445286606d8183008a0a2c1438a19143e288e57a8c0e943f0e14146828b00be1fa43ff94fa9433036c0488197030601141c2828d050a0a2c2ca8a1922e622743f4805f17e6304c60682ab063a05140844a1988e604441558d16941b01141c2828d0516305c65f805f2796036c3f48cf70ffe227402b93669403353c92d8d8093eb0634acf92f513d127c64fa8a01031a064c5068a1922e611cc4f84a19914223044b88ca31986338c44b8d78941b27d4500818d032633846508cc113da11ccae74a01808a0e14146828b02b2017c61049f5870a27d44f2959d139e017c404880b1836300c91d88bf12e227a46158c0d112e30224fac38525e256744e78473101248ec4f489f19986328c67189ed809a051c2e049e9851a0a24a0b49e5851a0a2c02295432b39278e14682870082064c07949e180ea0514ad349d9899e275e2b28514939f0114146828727be11f44e749d38d1a50522a7c5bb0a9d273e0c993791019272e8b98d692b39271e1c292f0918f10ac1c2828d0516017c01f84530fea231a4e1c1a3269926ee1e593d0936f0194af749b1884a3cd24d6c4d5034e146a18ec19b063a075c0bc49a983b2136c0cd817a932b12f4ade498d8b3a51aa4c2c4ef10ed25fe184871c92fb190c43b4975887e10324b8c4270aaa11424b6c59526d925a6a3c862092cf068c9b3496384121674a90496187224d7a476c03d11d9257e371871892b31d143ff4501871a1224280937092a310a4341845292430f442dd938e91eb0e1c25e842d10ed23be33d867906e618f429e87a291db091ca9448c380b24efa44bc4db2a9122561e894f89103105c1e885b3074921a627d842711c6230a422c417284920b602883cb07451fde123803d10751f8692b83988f1b05f40c080db03791d1e21a80a68d330e144d6467f8d1a251a33cc67f07fe19e218bc3172046536a2eec5552b8a237c9dd4595871e01dc9f244cd8326064472244a18252053a1bdc6d30e4e19243ab42b39da24e52158c52702850a9e366860904ab0c0438440f5951e0a9c58680f514da0acc5478a2b06ba283417c8b0504aa0dec1588b090c161f2c1bc84a111261904427859485630dec1538b0d151e283417c8b0514560954046802b00321b7ca3c8719045a17dc13b864109421ee41588b1089430d7404783791f52225413f845d923a1a4a1bdc2a7161a2a3c515835d160a283412a840b00321004014835306ae29344db831916124c2c158897f02122c4433e80e90f72199c82c431985f2182c36887cb2ab50ac612a840b08021b7c927871905a64a6c33d8613155d0a9e5478a2b06ba283417c8b0504aa102c1fc808d0e821f1432c82a706f2224c447889110d624d446b894d11d61ca49818b09162251e44388a4d03e229b436b82770e4e0a841ac80e50562080c575922f158e1b8c22e42a788160fe43a08659151e283417c8b05145609541958331067629b4526887128f22c445849303279e165212ac08d0f52128412a8a6d10e22c4407a8b0d141a2a3c5158b050fbe0be411983612606254c4ac884f258217741958277063208542fb824a84ab2a3c58284a1011a0acc1bd8893109e095413b821503e2283451582f9046616541258b090bee08e212ac4a1054e0acc1bd888f10fe0d6c449886b126a213c2668b0d0e4e4c2444888eb11ae0a243d48a0d14560be411982550e522c243ec8aeb245e2b1c37186990bee248452686d708b91a6646b884f10d625841258251007a117434c86d710462dd411080d3108e1fc222ed22f158e) (ReplayFast.packedGroup 6 0x186c2e783668c874de463b80c9018639a402283850856025c98c8c0920fa573c404864310ee139473b53ad832e547a9cac55526314de663b9325818637a263bcc7701924c949bc9394a737063410553799282017c0228385268241f4ae78809101622fc8938b012bf625f49bc84e522854e56992936792823e4a992cc7701924c949ca936692fb10ac4be95d4a72b017c0229341101a200c0408133101622fc45095cf08e641f42c78809070a4de46b8805723ea170414b82ab22c2473c3a9888921154e3e5558340a6f3205421595d52bf6029c32181bf10ee12ec2728523125a47b29b3d32518ee03247e485f7008a025c32d862d008a025c40588bf1faa25c47de8fd7269b178c9155325a64a017c10a80c90bee01149a08809101a2054401808101064d342158b0126cd496e0648fc89a9f11042f1925b0c3e4c0403b871705da1e5e3cb867898ef011404b80c918ee4de40228097101a200c02f8081010641f42c78941072a4cd4404881500be203440188a900f617dc1ed861b0b9e0d9c8d9842b014e4d5408b83690466353c6a991b4a6f303242fb935ea6e306fc103536d822e0da414091b4a6bf0114406880300be020c0408941101622fc404881526be10ac4a89367814e4d546c7811706d208cc6c991b4a6bf20549a6d41b23ad31de4a08c771f2518b6022862c98ef4c9483e858f008a025c40488a90ade4e64064807b0bee0e542d58aeb266a0f6c30d85cf18ee26c47de4c778cb620244548c771f764d349ce80652a9e0eca9a6c0451f763f342169264a66b15bc22085e30c323dc433d8679080e1f5460d53258192011404b880b117e3f244a88fdc820b0c440c58105284d272e405889f1395306e02285130a3211cc0c18c1aa63f1bdc37c866ea637382423e8e88a62b10442b5845a996b068c65a517388221584a544ed1808a0e648b9858f1da12c063418b00a5f7250471b52f586220412978c56526a54bbe2129318a5d3130ca5152dd833a05f2803c19b040d036606c9006a5b306ac28b4d779aee0202969d39f268d44b62d1859922594a8e3048b7ea5371b9c2e552978e824a7a945c42918194a2645489b08c5b1094932462b8c5618b234cc68d0d3124ae2b284cf12551bce36385b90de5288e3418a22a4fb12dc2a85277917e25c292bc55b08ad1bce17686f30c3148fe1cc927d0c9d48be3768496a44318942178876a3eb0204099960292db015c4b64cc18c52330286fc7610ed6585a86cc30f24f5416e39d8326a0b30efc1e285e307c5408e87387532175401e06d81eea0072834088810b060a49da7d4c2110b193b4623996029c5f0174b024d7d8c4a19326bcc79b0e7d35de07387e89aeb15e4a2085d89ae714ac43d48fd91ee23f44944d71a07a50ac8e74d6986a208b267bc4c32b89177625e85dc99d71e542b187e499c30cec18b4a238b46288a66ec85929c1331e9628708998b0a3c149822c834306840bf4cc38c525012511c62514450fbe261818f07dd25b604781a31386036c08881e103c625b2649c443192533063a5864c909321243274cbf801e03ca65ac4d50a3505f626a817c95cb18d45724ca789aa52b2115c1912011089e1158226994b0b0c0bf80e128cd328e0498ed120b532860cb90de95fb06f457e81b8993301140c688e7192f130c0c684fc99271c043818073078930ae61581970326400a615d0bd03224032613d0c3032e43da610c18b032237ca60dc09b25de0e5a60bc429084a3992609c5550ab63a4a607cd7308fa3292606c045181354342294c039c5e156c7124bf99c5a1a247174bf3a00e50ac86c4bd3a212156487f4b758e020f125b2d00b032242ea038c20900e12cae20d945c963f39fc3448e8093eb106c32c84070a25111e223863526692236264887690c712f431794b48d4301949ea42c5898612f484642c3852a0a440bf40a1814231f405b80b5008a025c40588bf05162044445885d04da27d420d80a1058a0b0c144828704c2096c45183e70506218c67095cf08a21a8423985530e8233741a288890306145426a8cb48d4322340228097101622fc27186a90d42024cae7847308a2154c289851709aa06d4072848293eb02dc05a89f504da011404b881119d62c7c1c2828b051a20243f4805d101622fc40688a111162174144828719ba0d145978ce101662caa597c44703ca02b2595cb2b22ee13c422883e7139d2cae4b88c2a890f11cc2434b1f832e337258bc4df28892c4698d8456961b22fcae0459583ae16549e64b09ab5a0252582c3e307812c0604b84292bc92bf606d818095f31bbc15a4af58d5e1af42e44af18e0604b41764aeb8e02551a572c5e3277927d665a89f519d52b7620d8779035e4c7256cc55308ad2b4e47a88bc959f0e64563d31b12e11f8602587e0956b063c9ed4aaf88725182555c2f92bb11ae635c95069547010ca144a9f886a533a54dd48326510dde0c68376952f1324a3b4a93830a576a547c41b2a812a2e01c951694fb10a4ab44a75888a4fba068c38701a10c5e17b831694db130cafa47998ad21e62394c7bd0e510046009801094c7012ca094a4d807a504a28ec3852871035e14680d686cf10c428e423186ce08c2524c4412bb928e63718bd2946b15bcaf44a2b85ee561a513c1292b2911960ec8464925317f44944a23a75a0e6250fc7db2615))))) (q (q (q (ReplayFast.packedGroup 6 0x46d47dd422b84564582210c431088a108230fc7010dfa187a8dac045279945c60df94e8a0b344a428e90189283490433283668c5b18b44a0494582fe0384363462d928a18b2812c2472a353fa6927871d0dc6146a6ddc183269135be4e18ca7291632d2316c62d1b75259e06d89668c5b18b405b8d6f0c593dd6a0d90509adf41f42c78f750c36011404b80a51ade025c40488150bc63dfca0d90ee9eeb011404b83cd1adf202440a80a51efe435ca0d8d6e9ecb447ca0d85e3227918b63168e99928a36ee05290ea9b6f437c60d4db38856274a6d1c8a9101118b631680a521b918b63168941814a388a316c941008a025c2fb8b010c5a029486b4d7d831635b2619d1fb03ca426a4a0cc3300e6324c221907d0b1e2504052839521564a549a38d710bc6416433c8619025a0dcc2a2926f03de12d438b86c5273d35c60228b01014a43ba6b6c3112b4a003c0b54cd58fb651e2619c0930196029605a80a490cb0d7411982f9050621941bf4c318976060259dc863032e509a4bec301167525a62d1923e889f1564227490b99a6335417648b1886a21da3c2c7491af9191e9008e812b22470a2ccc1bf2b31076e0618e4282ef01b41e140a5928a03248da817703b602940228599240201148f591d28b333fcc7b28fcf1f4625a431491e68adb031404a44b1986630c4176407580ea12c41e241779ada076c0528177128a09942b6859920fa191c06491e88c8f16442cf86291b7636dc0728045070a10ac04b95cf26322024239855310ee12ec272920d03564f0c28a83f70cfa4c9c65392e921451666132804523d6191c2cc907c8c8f1d2c4be45998b1e191c34c80450306026c40688a1072e11cc4018265033247ac02f859923e9191e02291eb04ca015c3238699818639ea323c045286e573c0998473021a17042ccc2970192368c8b0456da0fa099410a80450ada485c6db8dbb1b66030c74c456d808a0e148f585990e82191c3a5874922ea45848b88437035615b481292d9097611cca5e88b08b3347fc061804523d6189421b8d7d0d0224449998813268235c4737856d0822242a0bbc0a5008a46d492d85990732229445393231026026c0c1924922de062c0cb86291eea3fa434c923f01b6329c3c281771fa61d0481252498d16492292dc1db1fb146d61328d6ca0a71a34aea50258ada104428c4ed1832245c2742d02520a5366e02f94089adb076c6b64d978dfe19e26b8ce47032e3a126b6c9e120f913e625e84f893c3168c2cc913892fb03248b049698d1a1a3c7f941db83b64d9c0ed80a524b609944be41db819202947688265018603240528d6d008a250404b880d1006202440a85f71b3650dc0ed8d9723b1076e0228d9b286e04cc04b880d11420e548f591611ae21d2c4b489e107b6178c0ed4d9b808a4db47404d6d808a025c4068803101220544a080c3019217dc05293d7286e4d7c6cb93971ad9365e02f841f08564d54053823306d2045c6cb8d9b23694d7e05293d7008a025c06485f723d64d7c9cbc04527ae573c239907d0b1e025c06485f70c82196c6b791b30882178c7b893db0c3219ec10184070c7a4e5c60d53db8882178c7b886190cf6101c31e93970a354f5e0618e8101860324022936da3d639a2055c42b2baa54c40555335a68238e2998c1bf25b94bee1e6947e921701141c286810c4a1934999890b03062284a6b9566a4cb147473b4d6f808a35ba91ec4cf1fa147ae347855ea3cf1d2c0c89332a25b3d8428e8fd49afb1a046be4ed19da225048934ed1808a157c4a0868f227d35be218926492d301143f783991da2163c4b441db83b61a048eb459589aa037c2ca41db83b64d026b6ce751ada35bc8f58db3818a4d024f0d07d2b9e163c23989e12c0516560d58057012213549f580db0b2932662c7946c92fb01147ef8fa10d1e30343a59330814b030c05246438dfa1bfc3f2455f88563022052c64312fa029406492fb008a44b423dc399114e204c9a04315a47a4d02155c8152835031621b805f1012203440a8803014e02a49b68080814b190c4be93d7128a02943d480c90a3a03140228e6f1ac6410c9a0805f00ae2044404880d2b9e41f4445880308e611ec23a858f0b2202048fa8133052e0aac2e09161211e065c3a9834519324bdc18a94d30abd368e444908e814b03240228e6f23ba4d0402f881110122034ae79323102a48ec40184730102020c09982ff014a506c8f340a58ade08543d4865b014a07dc0d5819d1136410c847946323c502963148517040e1d040df864d014a1a5c13c9275123525f69eb864312fa011421589d31282368a4bec94112f9368e04b880d1006202440a842b1602363c74b8db32b55367e2f486c692fb367c1c28045012e202483e880b117e25f42158451101a200c40a89d3266a09e413e8e7b00be029c04081bf0a46045c44d8da51b5246d26cfc045012e202c45f880d1006202440a842b13a60e1422895cf20fa25f42728e851b3e368cad553d78c8601143f780452bc63f629e7c6250d06192a9e6c43726f309fc90dd21b012d4cd621580971022202442e8815285e538263bd5a108a5190e06180c918ee4de43219335008a025c4048815102221749e68e7304fe538421b942ea79b01145808e7ea77f247c99387e2a66b0324022839520fa025c2c78809266a22a41ed8e5d2777) (ReplayFast.packedGroup 6 0x173ca3d83670cb218d40a4456dab9e011404b880d11420e6436c8809115220542398385012615b432d90d700d646d4920836722c208ec2e78d7520be186455192ad2aa515b60228097101222a440a95cf08e620341c2814900d646d41b385cf0c324ab408780cd0fda536410491308293011404b880b117e106c0a486590ede46cc8e088f9238505260228097101622fcae784730c46194c4fa85532bf63eec8db40f7883609a4026838f079e01b430d8621011624dc2f085e72b9e084c239947b13ea19642b6840b01ed035e678857b008a052406b8c990ff6011404b88091cba205445483670b9e20a431a92529053536473f47fb808a025c408885d04d238e497d93e91cfd1fae21d8561247915b69da8a1f273d120e0c58e1081af33c40a484130af6039402294372682202440695cf100622841cc80c90906035c0508045286e573c9a08809102a22a440688030cae22841cc95cb04d209b42b64657808a572c21895fd0df619822b6c58f05fe4d04404881500be0284022838522b215b488f86350482086410b86590fd21d0423081151aa6284c13e88890fd5035e678857b019201149a0880d11420e642c794371006572c17f95cf08e6202440a813300be03941c2809307560f34310861b276a09a413681b902ae3d9410b87e908c2045406b88290279120e07280a1102a22a436c84e30cae163c1b7826d08260114ae58473090609a44154657808a572c17f84312bfa1bec08d87fb0cae232a415c58f0ada18d432c874122b242049f2911e8adb506c8e044838b1e09b420980452b9604cc02f80a108720f3497d931508b61884a3c93b523ea060c28788150ada506c10c8b9122122e9c3e28ba8829333c42bd80e5029220ac73484831057028431682cd1c450526678857b0292120c734466185fe017c9aa80a704664db232bc05f26aa029c119836910e5120e02293411012203445083990b1e22a4241839507b64eec8d94483a682202440a941b28a6475a0a4cb1f19e215ec05080e50c5a46d4166826d0292011404b880d11420e642c7842b2632154c72e84830c861f9c3f18711264e198432b86588cc3101c31a86610332329232bc3f51ee2198406d819902fd05261368045012e203445083990b1e573c21593190aa6195c24187690ebe190c2398e5d04d2194c419866101b6225c0cc93cd07fa13740a493b51432508a0a4c199112e036c0a481f9243a0ad40bc81110522005c36385e107891a8e6098e830ab23a2a330c045012e202421586611c22390c55a8e7e8cc3198413f8e888cc3011470981051c89120e740855b1ced0b36ae78045012e203445083990db2200c404881508564c642af8385286e572c679935505fe0b34351813d105e20ac48e92df0906156c27286930cc221da58fc0930196011464c8cf10af609b4022839506de2c7c8b08d6b1012203440a88a1072e11cc5fd4d6b808a4d0404d818b1c1d2fee57581ab2616186431083db0bc2178c1dc83b717f630742048407287d307620d948f0a361d94a444bfb983a506c6b54b1f99e206ac547857b083602840728045012e157c21595cf263256d423985530eea14549858407072a2bac30c862107b61784419939d163e2fec5bb457ba7de15ea9c3c3e507ce4e1a9f7c0c31efd4f9610c88888af715ec7ec49d7899e06ac4eb457bab2e15ea5d0c1971ef12e462c78b910c4208649568ba0a7b70114473c19711ce49322bdc093019615ec678524d8e9a4d722bdd3db1f92011404b8de901423f54640880b117e25c47eb88971ede09b47d0818d2b9e11d40228097101a22841cc86d91006202491d881110ba04145368311001e002406993e304c2020498883690c6615ec17f823324990dbe20d8ca713860dbc9eb53db8126032c0228097101a22841cc858f101622fc40195cf08e64f6c7de8de9035609b4022839500ca02040998269021a4ab41ed8620a7b706ac5478fc91fbe23e4a298fdca79b05ec0bf81d727994f5e13693cd8646247c31c8658a61706ac547841b276a052498595371fd14ed6134810d04da4ab29cfc659272f101c28d538b88523fb2678c37519e14dc62c793b4a36b011404b880d11420e6440588bf101222a440a95cf0abe2364afd50db8c5e46d2678ccf124de4d9c10a80e50c5a01141c294372682017c404880d2b9e200c45095cb07320bfc36c955f0fd2045409e882f10a2092c1198a1299e318b467891fc99e74d040228b7699e349bc974936701ca18b4022943726822024406881510062284ae583990b1e032467882ff00be42c467990db048202a4053936d822e4abe1b492aea5d349bc31692e91cf94d9e3168e7ca6bf120c466c8cd02794ba697493409b6f10acafd8db7014d4ba602280e50c5a47546c58d8716ed4b662b0938aa4df18b47ed525b81b649260cc81088adb011470c8cd90ada42ca86dc431086e436c97d9106a47f23e48b752178696044246cc94111b1483606190eaa0fb18b48b543758c5a0dd274cc0c31f092c46588839889d313a443b4db78aa64dc247cc68911f118b63168e989ae311043ca85470cfa12b420583f71b6d18b631680c70c5a02cc05290dd20fa35c28f5c5cf0cf141f631680a52b22196c2fb8045012e41f4ae788091016205445488bf1efe57ec86b88d986ce57f4a7492410476249c46c82b09f77)) (q (ReplayFast.packedGroup 6 0x3e6618893769f2f016c20a83a49213242486e4f75807202049c995089ecb09a4876490992123baa74ac8c1128d392634186871d292426724890900722c04876490984d224224fac76f13e93a7645f88bd113e22a41cc89b10b1e3a2e2e78618921342ac7248e8b21b91e1653e89090f093a2e775803d085e025c60488111012217445489b11d0719940384e71819e2a8a731d39d082a158c28987e309121e443634e498166388a6f6c043181135d62d983a09a4718bc104885d1152348c12e43e9807a0fa26b8c0b31c7135ae1888c369a47199479a43e9848e0fa2690c301049533ce2c793b299e3036ca6f4cb3920e4f3a658c18b195f010c04d4cad8b9a084ca2a83c4994b160c31f86af0b892dfe5bf8b4704322d5261bc2091401308614d822098272fec76180471df12fee0218041202d04ee0c8829b0276026a5ecc909279d2f566598caf05d9288e0258a2290af012c42b8070975315547774ba78852109c7a84ba1830a41c25ccc68924092e5e348844e8d671acc9654b9190c622f25b1cff70316065c7ff4b4b8d0e1a448a549e3830205ec0cd832292cf086489c4945a48601c23fdc7672c39195ead680968ca72e847c0459589160374085456d972e2f645ea8603173105be20d936a82d7308470681851bf1003e0b5816f001e03de1f6826080a70dd4029805781921fea029d26f0cae035c31680450ada025c406880311420e6402992e901ee194c02f851d27da157c8ef4053808a18b404b880d11420e642ca80570ca6064402990e5008a025c40688a10732157c303820b1cf9014e31680570ca6011404b880d11420e642ca91d50322011404b880d11420e6440588bf101222a4ae784730c5a10ac2af95fb2ade181c2fc855304160d9c61b8c351d36398c4a28e17033a1354ada851507ee014a4a2c045012e202c45f956f03222a5c4b34595812e20344018e4913c6458202bc0450c5a025c40688a1073203944a280570b29259e0228097101a22841cc880b117e2024454855f2bf61a4430385f90aa6082c1b38c37186a3a6c7478e9d1cc6133c6b84595812e20344018e2b13c6439202bc0450c5a025c40688a1073217dc1ca81ab00ae062c1f18b6f0c0e2d0a02bc057008a025c40688a10732200c40488a912ce157c30385f92b960d9c61b8c351c2e165473149679ce2424402f8966928b34846918e4919e64582029c4d50882014c33d867d151e17a43968944951f4c9c33e45958356165232bc2650cad278e02f93ed0abd194e3298e06926f53fc0bf47e186a2043a32bc0d70c5a011404b880d1142298c89d456d8ada195c7388fa5225d195e022855f012e203440188a10732298c30395cb1c7915b62fb8045072a37b47cc8f97048e51243f040f1a182065c87a40d781e2483406b42cd8536222206bc0d701e215b4316904d059a39ea2b6cfd901e303c4063856c8af71474873456d8af6195c078856d04d243740228097236a204442e90d72b2242ac9f490ee919710942284657a7de03c22bdc0c301e10b360228385012e573c406857b2bc103c607882cd0c5a01141c28657012e573c40688a1073215ec417c0c91c45195e078856d059a028406b8dff008a025c40688a10732163c401880911522054a1b8657105e4bec81b482f902a3dd2078c0d71ec237a4ae78045012e20342b6826d104a200c408884710120e141348f931f420a6c104819101e10b361668e69105e0b340228097101a22841cc95cf01ae18b41c2857b207920be7e482cd8ada028406b862d13c620bc16688cb24ca0b346ff48cb808a025c40588bf2bf6154c2af880d11420e642c788111116573c23989f50e821dbc6ff82691c86064471c829b068e1f3c74042cd808a025c40688a10732573c1c2857b059920be06b912d1bd220bc4f188cb126e011404b880d2b9e20944018811108e20241c28fa1151e0a6c10480f0919715b4ae78045012e2034401880b117e22841cc858f13c620bc46588251022211c40483851f422a3c14d80f10016085c9884a8f8ada09a47c940f19aee086c004807d01e1232e20d8183030a06440758a8f1ed2232c4db809109aa4f147cf4b1f8ede15bc4fa4a198f9e58224f1c26d0ad915ee36c8097101a200c2bd8808926f06447bc48cba47e3e9a417c0d71ec120ae2128118905322fc40593408c571b6423a862a8adb1fec061856d0ff718b48764653995a41146588cf28adb032406b926f0c5a01141c280972b9e2024406880311420e6436c856d1ce241142bdd43700be572c17f857a8adb18b473e8045012e573c40688a107321b644018809070a50dc02f95cb05fe15b42bdd5611aed15b66568cb116ed03de703851d1d0d035e06b920d01ed0f3e0c692f681ef035c678857b01ee052e06490ea829356344f183de81ef0284072862d23a60b3473d40d781ae031c06b8cf10af6011407b8c9904da0524061804d008a024c04b95cf101211cc454814b23660d9c2e7861b0c3202249da81b901b6043c13492ac829746d486b414981860e3cac883cf00da186c2f085e704da05240a590db23ad052604881488297011404b880b117e57ec2af807b0126328c0dc8b4316c62d2c3e792b08293013406d803504d2084a07bc045193233c406b80f701860dbc136841b04d201342bd862d008a025c40488a90ada052c044861b0c42) (q (ReplayFast.packedGroup 6 0xc3e03c868f0d1a342c6a589851b710a1603c862908560a54aea933b117e202c5fb816117ea3322026cce500f20294147829518e218a46478c6d0d1e0994637874b009a06440cb8c692be23212026c079253e2444409885f19ca4ccc9db800500823004ad28c690622013463541a9823e339403c80a5035231c43148c6d130a3224346828518d627f4148828f0622062c5d88b9f06764a7c9998907000a49b4ad2428580f233940528c71023e31b44c28c890d1a0a141878c85190e570445f930f253e1d4c4fec26518dd06a66728079014a06a453a8bfd117e27f44c28cbb050a0c3c69c89711a7927f66728cb7050a0c3c4fe4bfd99ca01e4052829510162fdc04b8cbb196e00dc9654a7580f2339405281a90856058440b88bf2bf6154c0ae88111012217491d8a75014e35f4004805f06ee030c61493f5182929d636282df037e071c5fe879514ea152c2f184b697fb34f44c28d0282bb10ac0b088170c52025c04c80050002001c053815b02ba4fc4ad2498580b64b2a0d4c42b19ca01e405281a9117e22f4405898502c22fd66728285051e0a5465d95f12a1232424c2d30f101601e414a8bf5130a2fde405842b012e0264003818329bd261621580791992333431480970d1a0264326800713092fd6215807902c3202c04b800702c106a66728079014a190436095fb20a6154c6828d41035236844b88da70f2a09949b141a980f2339414782952be20a149fa8cab199a347c0c89509152e20444048da710ba48ec6b6889a823f01e45fa868f0d0631fc6c880790086025c40588bf0856202440a8ce50c82024c10a80c3184650dc02f80a7037e04cc6db8277035e047c0d483571b3257ec2a987e30f2a2fdc4b88d7a97ef33246548a971b392fd6021855f18fd2f5634680432b160f9c604490b80e6110c1e0404d809a242a51ec3111479242e1478295028e4922038d23700e101e603c890b1a65296e35a86c5051e0a5424b8110948310ac9aa490b9b12219402293cf01ae025c40688a114c6242a509c0b501ad27f668089711a050c3e26d8291052a0c3a161c0bd19c90a4e24e8512850b0674161419b8c6a106cab9411f85220a540cd407980f23622079d51d2a1d01e6444841701e60a4c2258a13096216cc1d2838d05ba0b7c04f8079266e09b493c80f50122339405e890b18460a44147811f18820c4451e821913f9047e01e805f19ca0a141478097286e4c44404880b0266085c10c8815117e36dc5208183023d284e6c182931112242c611805f048e512c432c86519c9278e0678a6c921709a467e488981863392258c41709610a4e9e7829290cb02f462b429381e6322c149826918d90a4e67280bd187a0e3414982950086082404b880d1016200c45f826d18de219401a805d111251d40368c8918e61094a8e894690cb010c04b881110ba0a440488c6b0622062c082899d186e080c4fe8a5b14d24bfc43248899802105c16e82df00ba01e492f8c89096316cc1e483a481e74f3c0798c7e85b7163c81240f380a203cc258826d186a017c16e82df05b60b4402c8bd500b6341c2158037002e082404b8809101a202c50988151152200c45f827f014e497c6de81bf1b5e233c6ac83872bfa1fa42288527019e3342258c05518ad03ce02a8c5700b633f49e780f318fd0c3e0ec818081e700dc04b880d10060c3c02f80f324be360a079c30f085600dc04b8809102a20344018059050a03cc5fb95cb0cc250da079cd19006e025c408884705364c34104830f279e362401b813b03220a6c215805f012e202440a80a7037e203441288a91022217402d801719ca12c40798e83129d03ce36082db05be0a546a88d75079211cc07980cf1216278c1fe84db28320efa258c811111600dc00b82850c6a233c9da87412c12047e6a8842b101220549aa880b117e22a4406805f070e253c4d887ed2bf657f437c811f0f9e2aaa187d3cf00b2016c0288055006e005c1c682dd05b60b4414282df17fa30d46008c1117ea301460a84170536064404b88111012211c42e888b102a30e431a82090276086c2c786590e8222241a2960918160c3c17c9255185a4f9425888cf18324904a748233039652729f2c6070abd30e660093e91871066e0cd8178a79f02d467249958aaa2652741c9b119fa3a0c6c853cdaaf200042af53bb808a51ac04b81832b693a7601f8e9ca76b105c2d98658a73f0cec1988b9ea6db0cd4ad2536b807248763468c0899a30a4414a8cd1243a36b25b5cb6116ae0cb45b54c218412011c61052fb8896032a485c2dd05b60b4416f8c6b25f6242a985c27f0c5e486a97dd3e904d232da974d50110114b2e149828f298149be7d280d69aeb105c1e48d74a4cb106c9e252538c5a315a921c4490c6a19ea91fc0412c2548f61498295071e4ff291ac2f1065a4adc491521d89b606025accb6b066a2d62906c1a70587135416151f582160c1408851df8b622caa8dbd571236b48d49e7514ba4be3bf2897c247010944b62c794070a25442624893b3082a06cc26788852b1e146c2c187fa8343036c18f81a0a1cb0f2483850c18b0e17ba848c6ef0d8d41c62dd8f969adb06fc6b65045a632573c279946aa06f3bac7ffc0391601194620b838d03661de49948491276619441fe851a9fef16fc7ddc41711853e9e99493b30b760f82484c0b11211) (ReplayFast.packedGroup 6 0xe1c2188068a80700e460448cf919e005c1e4940307ee18f41d183a508ce4f02a04c369022e21ca637c05f0856025c637944aa80f2164104823d002a05a4ad24db98b7a36e25b8c05f024d2dbe2ad90c696872dc45a1860b16dd50161c8838d07e6146424f53fda7f23b920c4ced51e2e062476146bb8d76126a96dd2db20094fe68658193200933262158cc8a7e743cc84b818d1de14fc676396211e754f5620b83a886370d9418d53b9937203d401a53a9934a269c01a53a78cce564a9cbc41727b94dfe3058254a6c7056c8304e45a2c206540c78ffa9c27384c6e8818b1c890fd61f883f50a9941764cb823313253af67dc80d71d752e860c5905c96c70fcc201851493fb3af44fe8b6303262e824fecebd13f94ce6119897c91a708cc69083010d9e234a70fc9091c3d3b9e77a89091dcd4cde21b862526f146861fb9396828714b40a1506582ee0efc22085cc9db71bf437f87dc9d933b248ab916a9d931d343a591a099db42fc832818f21e524de49b81ea99bf163c6768cde9d7b4cdc76d8ebd031e3b2276dc1871db54cde0c88b62926f24dc0bc4ced8c12181450a4cdf942e2c843038b0a958b13dc27a8ac4988f311c676819719bd31fe7d0915918fe390a999cf0b20fa453a990c03f086a082c28e809518df20344018809102a00e46375311928e33dea8c95fc996733dc6594bd997b22542986c03d048e36f26c8c06b27aa1a1c6c852ffabfa24bc25184072819197632e8f3488f700fc23d52f38e3249c436f8658a59710ac44e88a1102a22a446092b7a9d257f42938450a533142424c40f981f24a62943c6cd0c0a1c22934c7350f3d497631495f6a497106c267876f0d3e14642398183138d49261c28862a47f0f1c72e47f585160a343fa5239811e112492e51b5a36a0262910c3f72ab9485e36894db23bf5334499407f807a01fa83fc38f071a0f7a812c31120fd3c3624a81ac8b0b161410946c38a7252da270c6c30d7a1382769c03d204925a602589688d2f1b0c35884968973198c34b43bb941a00d41dd812f09711e2e33386978f161a5c48e89549d8345bc18890a29d074a3419180db09be347a6dec1c72bcd36e61c694ef294136c64e3946b2752202c6808db09b6f53a4a9888ca9b6322fc4654daf80724e9c1b34da78c6a1114a2b4da1882e20b26cec059298a0e926ccc05909613646a8c95d49b07518c91c95f89af7064c91f4d7797b2524a6b6d36f0a75359e7e88d59880e1d1221dc5610876116a6a8c5e11309340640488a9102a340446c406980d601a244cc4df09ba4f02436d5cb1002227c526437b8f8a0cc41bc889906f51d6e39387572ba24c2234dc609043221b21c0c75b0d361d721bec6f905f208dc94342bd87020af41be4d4f85e24adcabf4be98f722fa2639c6d125c6536a5f5c7ab17d631cc5e44d4b85aa0b9c0a94c6b80a231aa63fcc7f2a663c2a63fd341101231fc25184251012202c40a88bf185a53a4228916d037e154c29391672642108242fc41710bd275e20a89d6988301441e5806d01151eae3c387aa97f7105462045c588361712442c38729e1034625e80d0909b036c42644d789ae2212495c04517f5077e0ef892a8e530c043944d3d80f2359a69cc4312771141e0d996188a03141c2804d1f812252aa685c80311424fb41cc4d098e6a1032683c78f0ced170626a80590922270c94081fb0b813416222867c9a070e1c9104d019012203445488a106ce17e41cc4cfd808a543a670c3cb00da16ec9a28cdd937656c41f893f899a708243f44b118b3a2c42668c5a723bd015602a84b0999b17a44c24cc988a65494a404cb98792353a65bc8bf09ce524a655c03d2496572a654c8cf002e12c2648c4731ae9323e1ff8658991b0ef498094189917064c93493de9913065c6574c87a5da57f2642c7870a5d31fe45495fc97e331cc5f58bcb98e62fc23d5cbcb17d631cc3d54bcb8f621ee43d68bca97e31f145f84c738f961ed463947ab8f621eac5e34c738f822fba638c05f010631be330948098db13540d185148343137c0d04c6b93760f2c03686b9182131a69ce8c1c98af036c54d4c4180a2036c0d184912976300660089ac8b8b1dbca37403b807635da2c1c05127a20e8c37685830b8930f631c83ff00da20b442f8467077d30e605a890892eb136c048838f12e930d6a9e958e985b205c45588bf1859275e24889d6985b2504aea4c2983b256ca611c569267130669bf853a982b159cae34c1193764ffc4164c0b8ac2133c3bc81b30a3130160c693b68d3f106c34f4c018366036c90b8ca697fb02cc06b4bf58dc6532a5f3c60b29b521b63e08ce0849f0a7c436824e91fb1be42bc88fc8d8b1b1435a849694eb29d45fa8bbf0f722f9a5fac7b70f9e2f3253ac7cb0f921ec45e149fd9e1a3b040c48ed2930b18dc2c6491199ba205a42fd4c513751d1e267940d25e6226a29dc38d082a55ca29ac53b0a6a1032187c18d01290a5602f8746850b1b8c38e41a98086157a08fd56b1361013608f8ce500f201346468fff0186300208fcce500f2029408f804d035201e4341868d1a1235144c28db0835301e421582952baa4f3445f827f17ee0584669404d823e339403c80a5052a06a4026842b061e575445f828504ca2fdc0b08cb6850b339403c80a52baa22fc2158079052a0a145fb81611971)))) (q (q (ReplayFast.packedGroup 6 0x170a45dc38511754d3e17c934f2945528639686df0faa1df2387c0ed0e1d4b3e3e194a69d7f4b3ca504195985652d475f81951dd952de3998782973f0cbc19c8b9ea96b30ac7714cc7998e094a61cc0b7187152b67ed80b31cf952ae06b8eea8e1b1b3c386510d8dda4432955c11b255552a608b835f10e54c260ab9308a94f13c41c054a38f8a0de29d0c655274152861ae8378a7e3579404c4ffda7e203147fe406f80de02b2387c2f50e1d524e07780eb12dd522e4c9899b043226e2127c6db0432093aa44c6f90476502295dc6d125754b8e36880e925c628aa6cec4171b3950de20b83a2a84718d433b53898916124c9c454158ebe1962a05c6292b1548f6025884099a3334491c46578856195a35ccbdf17c21f045de40c5818a061435c8e10855b15bc15646b9830a030c8304409882a20b4244848f137601b41e5805107fa10242699293247a1ae43635333a4e2257cb0340c5818a0614845818501924182949c7030e020ef284ec0a522d50316824818520c20644062818520c2010484e90972526157c05a8f6ea5271a34a05509d830a4184020818325264ccc2b7941521394a4e0c292930306010483094230792543c8405423a0e241acab8880b117e508c999c0b526663dbaa11c5530aca11442139094a82b1a3ca05c26d2131009620a84d109a64f041d0848f07fa101c9ce85e10b1a00941e05293830a4a4a999c09710122054215805f286e4cb6b0a80a6a52709b483c862d2131494e2f48fa8a1274e74244936f2b1d41260c2819321253ff6824818d1ff9459605d8ec6a21b0e74949507d81de0a823f0c7e10215300602c841509223002668c4d108120ff4668506fa9de369a810c33b14a53f4601f89e49acb53749484c7385ee31ca6acc40507260e441fd85b90c22341c3634d1d8dd2125a045c97f0115346e3af876912c1326601f94f6910701143bc8c990cb121062ce951a8a8315046b24759a5be23ac3ac847e86cb0d9498481cf1082220a68cc40f0741345e25e88b09a1700fc03280830c0226c263fc04718e3033c42d48698aaa12f44344bf784fe530a5b9d2cb22ce111444e8d591fa12076312842b04fe486c0028001282a538240cc81903b51a8635088af103e506a40cc0c9217519c6a0d881d122a206401c805f0c5e09fc21b94231a1619c20edd0bb03b6458253cc5330f0e19f216dc0db17ed076e0ed81d5a176031606280bd1e15031603d948b14f245a40ea914f018a105401c93411022202c42388bf2ade45b45b986910d1a45bc8b5876f04d218d488682db0cb12dce53c91692682202c45f956f22da11044089323018a07548a7838d1a3a346422984572baa109c2a98fa122ce023c267819b010e4a5c8b542ab855622f253cd0bb00f629e405a8c7e94f307548a780c521ca443468e8d192ae2202440a80b51f42233ca0d916c919f233c41940c5818a10aca448fa0818b459401c8093217631c42a980c520de3014404880d14f248ec40190210376502c0df907c818b42ec5b9916718e2154c2ad916f0072494c68d8d17112e119405a902122da3e849ef956f246e0312929c039117e23044058803012a0c3c0c1906f03b241f610380b5026652047d04a79901a200c4048815217600e468d8d1701ca29e2638cb7322ce42ec01c8d7b08a2408445f889710160c3c8374b73a17600e468d8d170aaa25c46bd88bd118220544018a7998e254d20eaca791f4242ec5b9916529265284221807303aa41ba5b9d3331e1641f485d803f16e6459ca86842708a215648b7924b8ede573c92993ba96e729e47d093331e1641f420d90bb011e4cb42b284cf0946492c4e5916f115622fc47c916d24ca2dcc8ac533394f202c47d04a79aa6629e2038c27f00e257aa53ccf0b00be027c1ca933301ae4f2c53c54a1807e346c68b94891f4254cc7858c050a3a2ddaa4bc79522cd524e03d948b98fe522605a90baa90753a4a98867e93db071cafc84c913d93f4644e88a11fa223042a988ca91bf4bdc46f547f8ac6492aa3ec0450e8a5722a3bc58f2865048e091814ea8e30f5483850638c52418aa37c68d0fed510e0219443281d1406247850092b301944ac8082a8db156caa64c71885631c242fc41710be12344164db9882e01649ea84d71b7151861f19610a48f18d42b9892f0aed0a1e143835f248e0a7a46ac7d52aed050e367814311aa1c2a14fc6d706760a7aa2ec6e312fd51561aa92c2a89f0d444abc20306db02740de425f8a5a0db40a1825f11b6255a9b9c52705624dcc2ae54498dca513a097c6e5060e0ae2095c12f025504fe08d813ea88b119ca8147598d4a1d62a20c247215550ee21584291d710b0e67280c9058550e62fb80d6a4bb142c24b52598a12125a161c2c31ab9494e239858f163d0b0e161925292d308242d1862924c625a492c88a5066a4972a17c27f2857010c90d4d5d80f235729e7c4bd0aaa2e8a489c741122521969e78ce501922192a03c05f27ef50ec92f485b84124fdca0387ed102e216c05381672b492fc61898096979f1eac5f88bce8877104421d5423807e506c40b8819113e200ca11839890cb21946ae5237a7d248dca0d49078c96241c93693e8a853017ca12c27f2af121960268864a74700e49d18096a84717f4ae5541990aa24f412a53a3a7264e8aa0bc6292675505691b95ea80d3) (q (ReplayFast.packedGroup 6 0x344e0458d49071a0e3c6898691206a3eb405983dd218b2aec3058a04a06b0e341c78d49011609b4689869122f210c4035902107f60fcc1c6886507261014ae6802d27220e3c8bc826904de444478982090086535ca8e8caea04341ec6a44d13871a0e3c1ec8ab69a1f10141f98393005a0fec9c8872d25992dbeae68d468ba7174c3428b14811709b40454201a9e20802045cd49080a0e341fd91b101161bf437f8d2f2b9a351c344820196522c843da8a9881170e348d8808b040209bc7894201811610141f982691a920e341378f09040219645b78b2720f62a64956902096df0e3420283fb0d123c7c83d860f0cf508061c6808b1a9209bc784840507e609a44328393005a0fec9c88f170ab60d143448f1f071a3c2477c840507f6343c5b7829b1d8619f4201801f00621cb4993941103ea043c0888a8d040253da687cd4925864ab439694f096df3524a808a42868b352454c834516421ed4594872d264e4b0c0fa8a52868b4ab436f8a5312c21ccc0fa4293942a0864529408ba36235240459161071a0e3c8a68425080a0fcc134910b008621942018393005a009c1fd803104120a4c3a0939129ae454404d855b1022203c42e88e326ba13f464b916707da41b41308b2f061a3e740c0806b037e5242149c38d22c20e3c8a68425080a0fcc134910b008617dc32c858f052649e4a2a950285270824021838d071e45346898d0f070601ec0598f9d00d6025c91988111012211c40a87e904424904a74811d05e609e413e949c81170e348d88865080a0fcc1348d49011644441498659068a35223f0c03929a50d1683d92ad0c2a291455e833b15090a4e20283f304d20e341c7910f084a0e4c01683fb0e824e4488a81970ab60a4c7c680b3023238ca149c55b080a09a41c6838f221e100c1fd803101322024407880b102a238c45f94e9192e29f40df90672236527c33e408b871a35248d8834507f60fcc4328393080a00b404593910612010c149430996de432a149c38d071e4314a7f90c681170d14049838d236210141f9826908060e4401386590b6240d4184808b052612742ba851b036a2cbc065429388060fcc1c683910525022e6a4801f004e41ec30a808a8613352400f803120f61854956871d06121f84084850b2a0541eea708b2716421f0454c50359a9240d46a4838d003e0e440188577092e1efc4bf87e08f7f1efc57b8afb0f7a2bca81ac093071a4fe40de82bb1392266c3a6829b205d0d168d8840507e609a46a483450cb216c481a80c320f652f48be8615255a298455e8335148945f602187bf22fa1d34a708b26a2fb0e341c7918722fa53fe2129316a97b53fc0d582bb0406540c30a94bd0f7f1efc59387c916591efe3e187bf1641540e5568abd0f862adaa7fc38d0066007c0138031071e0f6c9d4507b8086100c1f9838d00620e3c0c18197031605fc83d907720ea146421294558aa64c5a81ad1b11a924c9c1c6838f01860f6c55f8abd0f5a2ada1a2c043071a0fec1f9886507261014016939129ae026c408888b10ba1d041348403006251541868733264e0c9c1a28c3729ba066414d94fd20695156021838d29ae026c408888b29fe5154a81899ea8ab1d041c69455068e07d41a19503862241e20facd49065a29cc3dc87cb14fe07d453b43478e8235241a38a532a031ee43e58a5903ea2952a2ac7411a920a5ca2a92ad068e1cb4a788b290f6a2c82a7fc403006253740fb81809497292c3dd8a58a9e353c43dc87cb166153eea7d87b90f8a2cd2a7dcb290f5e2c9aa7cc615156d53de07e8afca9e32a943d88a9ca9df1f2c57b54e1a9c21ef43e28a9ca9c32cb43e58aa0a36303248d854d788060e34018818329ae53748a8818d20d9535e201838d0062060c0cb818b29ba41ea8d8c38d2191463e188800e9283205445489409f7317dc1c9838d231e2844303860b16063ee458c507f818e41fa8c7c393071a17fc30085f9142e3ee450751838bfe180450b5133880a0fec33d4fb98dc2529a75ec6eb04593596201803113460cfc6b28aa09ceb290c19a8a5c9a9b2c1c507860b161535268788d49017a3d126a4cd49071e353404f80c300a6035c73a8e671f4a09a48924e759cea0e34064838f0186353404f8d4901ae17dc1ee8045080a0fec035956d1d7a545474f8745156e227430383989d7b0e34064838f0186353404f8d4901ae17dc1ee8a049ceb03240618d4d013e352406b80531cea3e9413491329be3082c6d785fd28d536c621880451b6256726a6c09301920e341c780c3016a37c47e98ebd2a2a3f1a6a4c38d0192463c05e80b51e423ee46a4911d071a0e3c8c1840507f655c4404880b0e8a30b48d84d4981920e348c780bd1e42030c72d838f23063524a8a91ac9a9308541c6838f2306030c72d80bd1e4200e405a8fb91a9a35242fb94d3a8d234e2a67c301198d53361c7838d07b12d865508a57065a29ea436c24710d904e608b81389277046c181893b0e152d665ac832d06762d822c1c3f70b05532e0c88caea9870b7c1688150a983024426a9264a97b2bec525833514d552ee45088c1119552d628981070a314b9e25a8975096d113e213844e972f109c5cb5049a0924b9c8174d0b9a16251a682c0d71ba91e7617581f28be741bc20b83a48b0f17c42f985870f3a34123f0c10f0fc24ab2a53c5c904d2) (ReplayFast.packedGroup 6 0xe341c88031051e0d2c0bf8a77065e0d44138898901d6327c3fd901e84e31bac1478393071a0e4418294b305721fec1388cbd193e061462843518306007c018835102150d2e375873306961df21a8c3550306100c1c6803102fe29dc197835320da056c4f781fb83f642da11acad10306007c0188a55022203bc1c6902f0306100c018817f14ee3fe496d815b03fa27ba0afc0ef205d05563e687cb15e504be097815506a2057c6a4823520f61f2c3e6850f15e508d6097815506a2057c6a482350a1e0d564688af6846b4084097c23502aa0d440af808b1a9204bc28794a10367292c3e787b915fd04be0978155011635241c9838d0066007ca3c822d22fa1b843e281b2846b05546a4815f0f6e04bc8be87c501160e4c1c68033003e35a437081b39a5a170a097c35102be08d41aa92ad036604ba1aac23502aa0d440af808b1a9241ec6a4850f06aa1bac964829e846b352411a907b046a05541a8815f1a92143c598c8d129de2bca468c7cf0f9a2c8214fc29f15fe1ed457b429f8f9a1eec5984235853e08d40af83510a1e05544688d4894972ca43dd8af291a328543e78a0a8f6f1bf41a8839307221a063fd82d1249d08d614f86df02be0d44287823502aa022c6a486810d820d5c3be46818dbe1bf41c9838d07221fec4b094a10e66292c10c910b065a29ac3dd8a7e853f08d414f8a57157a286c0aa82f1011635241c6821922321edc89c8613164e2c6c34092a08f6f35243458b26853f08d40aa835102be35243db86d30f8e1f1427194fb14a62bcc2f882190a162b8c14f8acd08be21bc468847e8f6f05546a487c5142908d60aa835102be022c6a487b720f645e411a47b787260e3428787b725362bb43e68b0a8f6f45e457687cf160d08d658787c5160d05560458d4907260e3411a87b70b9605543738fb88f6f1edc54848e5813a09da3dbc23506a2057c0458d49071a2a643db8aa120f6192488c8a0304324b0c52147b78a1e2a343db87c9154a2a741ab94a0846b057c472835704692396966823591ca352411a907aa59b0d440af808b1a92143c5468a990f6e1f2455294a1153923961a8815f0116352413288e50a1e1b9c3be8a8d0e5a26d655287b7153123960458d4915420e348cb874b229d0d460af808b136a0d444728aa086a30e346a4808b27f24d7476492cd22f22a44501821906a2290a9fccd4901160e341328ec8936b057c0458d49071a26d47648351259a09941c68d4901164d743e2917905270a4c583535da2321d2488a45f187220e3c2f852cd9a921d0483d49b582be022c47289b52041496637785ca936b057c4da917d24b24b0e1a892aca4b345f452b808b22f22c3c1c68a1b0432444a8d8c8fb0d0224a28c1c6e3092d45e61c9838d22f145f60458393071a08d437085c30c2a2af211ac033003e08d28bcc6e10b9526d60af808b11cb0d5c3c0415f811635244d1917922fa27140af87c70f7627244e686df0e5a1dea0afd17d138a057ca3c899a82bf26d48be89c522f2268c0458d49080a0fcc1c6801f07220fec01882972306259408491b113921e0436f849f0ef656244d59369139a03b43dc9033205e3fe426184fd02be23928d8c29722fa27148bc89a3011635241c9838d07221d043d78ec9139a0d648cb92a50e921b8c81780ed1355460e8be89c51346352450f89c90f8a27028bec9a322fa35228bcc9a31a9245e44e2917d8f9627028bcc9a31a9245e44da87cf138145e64d19179143e259428489ab0062007c085838d28f2266c076902ca2f3352420183f3071a007c1c880311392146c3e089c528ba51e43719034a2a31ba424e5133993a1fea75ec033003e1b9c75e510f871a4662824c53d256535361c6919699bf337c6a64189a092062281ac10909394096374849e857f01ec1ed425382b641b2126c253057e09327dcca850c2a41ea696d4f920f5344e019801f0b6a08b2687c6e924b126f659887af16592516317804126f1247e03c8d2c8be314dc25945d39632181458142dda3060b7459045c98bf217c21a3c6ff068b1cb44b0429f85e20a7a1a1c4f1136907d637085c88117022c13681f510ca0e3c1c985ed1a9210141f9802d07f60d1c1a1943f0cb209a413785d3068a3ee458385f18bfa28521a2cd49068e21941c69153235644e48cf8f1b068a065c3328945195d174e202808b04da07d4432834304de09a46a48347005a0fec1c9943f071e17b41c68383004e2c547dc9153235644e48cf8f1b0d12010c0cb918b167632bc4de91a51022032442e81b927d22cbc7d943439a92022c1a14347871e0e4c2f6838d1a56350c2e98d4686870e4c1c694a70caa1b8483d42dd8c0628520fac26d01163524202838d07f6573468982dd1a8207d433e8d0f20f507d681a808b071a344c16e8d41071e4604136915307f61014ae68d4908060fcc1c9802d004e00c4a1f82690cb209bc8cf82c922721d0478d94d7195e2044404880f11162054471834726ba469489985f105c2247c0fa8343204a2cbc0c091711f6540d604583fb080a0e4c1c782d50be219ea689c40507e64bca16ec3fb080a517c1fd84052b9a09b40458d4907260e3c6899035162a17c466f82dd0cfa2c1c6878ab708b21efa81acd1304da21941fd84052b9a352466f867d206a2c2c68787bf08b2431281acd490f7a182c5078d0f1435))) (q (ReplayFast.packedGroup 6 0x213c3948251046e2c623e3c35b0662528a3e0c35b06620de23dfc9fb0676280a3c5cb070c022c0a0fac393071a07d21b5c36b0f1504ee023813a80eb0b7c03a41b38aa606ca3dbc63928290ab60d782ac8e8f1b7483e447985f211e2386c2f525d51a06036906487a70f4c91f46098f722f2a2d2c045073115e6181870c890316ec240454188224b6203bc077252911b6236854082bf1d040af450b807234e21aac03f16ed0d1621f9108860b0fdc61e42f38082479a03ac2d700e90a1e2b18746850b010c580425388364f5a127c08907b50526202840307e60e34016838f0292031c1ec415f82aa3524127902102aa094c52186d715322a1409786150bee184c5018a91152a0bcc10c82370c92057a138c1c720c1094ea3c9020849f2a343e18a9883f70e341c886e3093d05566a4815520f5056e9528a7a82ab056c6a4815503f62af430a812e82ab056c6a48b0f03f62c9c0aa8ad50db22af409785f70c26286ca3c8b1b05f208dc52b85790432092c2d291b1109505561c6801f072200c4a2e86e3050a05541839034831317f411b832d049d056e8108d4902b60624a7d8d490f8a3fbc55b83fb025e184c477418983f635220adcd4902b607ea0afc5790b49056e8108d490f8a0e4c1c894fb146227ac2f8835d15c61bec090815b160e1b8450a897f254a0be4119898714e60a2419894a9254d056e6a487c5142a51e417c823314a608641434155871a0e442859182825f0e341c7845907b103a6a498a4701d225ea045cd4902be0624a7d812f030605540c48271060a056c0458d49071a2a8452191970e9240bc07480ef12ee5174543418982be35240c48355036706cc4da41898312055437e839307221a041a281890a12055450f86df04e2056c09781830116100c1c680310efa1ccc0bf8609200a493c0c18031080605fc12980b12609182630480c51e12061c76a4609a03e3fe40c58ec286ab057c6a4835183662a321a2c18902aa1b7c138815b0dfa04bc0c1840307e60e4c1c68391143e14240fe8fe905a225843fd8733205a094e0c18031080605ec1c68b3711a2094c51f80e912e506260aa86df04e204bc0c1808b080a0fcc1c683fb0f021dec9b4818884e3056c0aa812f0306007c018827082bf056c0aa812f0306007c018815f04e30444a2e810882bf0d141388a43154205540978183011635241c9838d07220c147648359254a1b8c54384f702bd0d160aa812f0306022c20183f30dbe1cb41a3877b053f0b447f4427182aa04bc0c1808b08060fcc1c6801f0062056c138945d0a36044414f812f0306007c0ad803102aa09c4a2e811107e6100c28d838d14ae2b5419c80ef203e40bc2798afb068a1eda138c271025e060c0aa815b003e00c4084830501160e3414fc29f232d0c1620183f3071a0e4428d86e309390a7e097833d071a277c8ab4271825e060c0ad801f006204241f9838d1316295c0748339203e40141ac92b313524c743db42358062060c201817f14f64d8c4f941fb83f62c9c3e78afa83f71f143e38af282b751e40aacd4920f60554097829f03f629dc19782b90062060c201817f1a920e341aa830501fa27bc0ad8cbb068e09c4375823483f7055415c902103f60d4414786eb068d05566a4907b153a0ae443283470dce1bac54881550c12280a0fdc2b9025e060c1c6801f006207ec08886e91a660d1a15ccd4929e22a646a494f105723524a788b20846b0e341c88d1d046909c6097818307260e3400f8391006209c428487fb14aa044456880ef193d0c16097818301160e3400f80310f0209c42848a5502222b44077901e853f04bc0c1808b1a92007c01887bf29e20a7c3e083050e660d2caf9811106a22c823e0cd490f7e53c454c429f853e4e323dfcd4907260e4495287c10f7e04bc0c1808b08060fcc3748515069e1e023e0c12f030648a41a2c403006205fc824817a860b26f43e087b516690ae63da8b2883f7022c1a5812f1a9207ec1a9878083f70a3c37583470062060c201817f003e0ae45528a5d0f662a34284810b06a60c1454682b504ce0e340fd820517423b920fdc38d20da056c0fd89da85730a3c37583470062060c201817f071a007c3da829f14fe1424197810b06a6094c0fd89f682ab04bc0c18d49003e00c415c81110dd228ac2848155071a2a343d98d331a6e0d145524a2b825e060c00f803102222756374838d0722125a15cc12f01160e341c8835114860bdc36882b90f020cac5158933256a41f48128a8685733524097886503060e344ea8aa50f662a342848a8701de0ae480f83331aca29724eac72d0dfe060c20183f307260e341c880310ff625843748a870a2a03bc07e901f02f60ccc9138a5c86a335241c683910f6a1f2c8a8835113a9277e4ef826b27f9277e0978183080600c43db817f13524aca4eac08b0f0204bc1c6818901161e040978183080600c41a7817e8f6f0e340c4c26b03110d46097818308060fcc1c685150f6e0d4480f8339065e401452c8a3f0aca4aca1a8c18308060e34018835101fa05ec91388d104a628fc0778a6484a70cbc12948d193aa03bc4ef47b788060fcc0c1851507260e341c880310eee0ae41a886ff01fa4a943fd817b197627ac0ad8a7286a32b5c0778a5885730e4c1c68391193e44ca138cd49025e2a741aa850915a2060c04584030726) (q (ReplayFast.packedGroup 6 0x1a61c790611efe57ec45f889f17e63a747128e191bea01a4715477b87260e44161876c8d8b0e4c1c6929a853f1ee437f872d0d8a0a7c04e82c312c23af413b429f8d8a0a7c3ea87a90f721c8c2fb86ff0e5a0a9c051838d071e1dec36486e90dce0f6c04480b300f6007c0188111103221ac5c7891d01d2014c8b2491da916331c4c9432f9122266c1978a3e91230ce4196899e90d7343c54e477b8fae1ee437f872d054e028c20183f3071a007c1c880310f06145412790348d8b0a7c3ea87230bee1bfc39682a701460e4c1c68391071e0cac3b6877306ae0f6c04486c5003e00c40888c0f148e25ec4d58ad105ea4b8a14fc7b90e5a100c1f9886b0dbe52841a3877b06ae0a7a435cd490f72028c161886b06a1223e5cf8a9890d71cb437f89611d7a0e4c1c68391071e0f6c06180bb0aee1fec13b47b98dfe028c20283f307260e3401683fb071e0b0c1368d1b27220af46a4835107b6030c2bb47b7871e0e341ed424f871a0e3c12747b1a0b23bea391d4cd01451c2620183fb0f22151a382ca0b1412149c4e8469b87260e4468d876d04ed13d62da87b689730b0c68d445b88060e441fd838f24f90e0636794ce82872a745438a89154a276c5c7814286f30e34192436b86a21f946a44301966a2ba429689f28597297450742a787260e4465d41fb871a0e4491741078806041a0bac6cb05fa477c384415f8d960bf475f8708820f1bb4a0240a382be2ab45428ab70f9e352408387e30fca1b7c55f83610c860fec1f9845b072600cc00f8391004e00c41618d1b0eda1b1c39087330ec229845988a45060e0b24a24821501ca05d455880a3065e28149d482f90c0e1cc4599837f05964b5c4bc417593ba2062083c15f155a2a1455b87cf1a92190c20283f3072600cc00f8391004e00c40ba8abd0fce0b0c15386410cb21b8450292a50d8e0be4530872106621f0444888eb0eae4b3c1c086d7154e138c27a8a4503f6041c9d442a782be2ab45428ab70f9e35240ba87e7157a0e4c1c68391054e1b842e19179140a4a942fb860f042a0be45308ab30f8208dc93a8892854f05d40af8aad150a2adc3e78d490fce2af41c98033003e0e445588a0505f2181c514835d06f6298495286e50e220de20bac2c3150a057c5568ab70f9e35243ea8abb0c860e4c1c883470eda1bac4de8a4502ea536c49e92c1124505d69938a6082bf2adc2a9838f140a05d455d82a7157a057c3d487d9150a2afc17c872306c20c043368a591566198c30082370972560c8e588cb12a6255445f884f123a227c12592630d250c060ba8abb054e2af40af8a850fb22afc1b08a05156e0be418094a3111e0cf64a6930314510c0655b8a05054e2af40ba8abb02be2a143ec8abf0e460d843888301148a1c5c2fb87a90aa61014019801f004e0fec018838f06560cf49568b37275208a404e8ab10c9219f4514866706d63d5c97791cc86030be40af87a9071a0e4436b833b29464d3c44984e310d6125c150847d154d0a9e0ba8abb156e1f6c6a48cbd157e1ee45424175940a2adc38281750c422ac41808abd054e35243e58a8486f3291418cc22d12cd0a9e55b87a90fae0a9c55f866d12622e84559430195622adc305840507e61d0439486490cb224f49608301150a1a6c3e38a4514c20d249934301956e2afc3368a591566198c90a417582ea2adc6a4815f0f622af455f86e705860d1a0baca850f5228141808ab70c160e4c1c882c302ea2af437387d7157e0d8418c893d25820de46968d1b0d8e1d844eec9dd14562912696cab7080a0fec38095cd0c3e36d43318ab293bb0cac373832d14c21954a5b43198e121b3c5e58aa682eb0c043828ab7072600cc00f8391004e00c43a087290bf61f7c499893d256a4b043e38a610e724a9446886ed148a2a9c19d83190e8e0d7c9d489dd069a05d268ec38d07221bb492e4d0f938a0ce452a49bd8bee1ad44de4cbd8dbe0d1c168c2d12c3d32ee14786eb0d8d0af639686df2839028e8b080a305792cc6196892322c2028e8b5888f0d06028a53fc36106b629fa1a8cb31151a2a743e48a98836706cc1a84c3d87260e443b68c3d0d8d314600f80311356042c4fe4c3d880600c4399876102fe0aca5e5c38d0722343a57bc6e9068d26f61c9839115ee337c380866d0dce4aa2336c393071e29642f646038c0626f459446038cce19b458a4251860208dc301941904a1139e2738876974323ec331892896ef0e341c886f1092d2d8656a8649159928ae1148a2a9583125c5604a4b9496272259bc40507e6539c32c4b01846e348257fcb2714a60cec54c47bf8f7e286a57bc2dd14222c543058b188bff17fc5b0421994ba0864529864914ad297650d86491429296620283fb0cf907d630a81f4949700cc00f802700624ee432489c094570e4c1c6925891a30e4c1c8828f21211d6e1ad875a8bff234473a45fb8dfa1bfc3ef45d38ba62c842e98b150bf62c1a2e9c5d30bf217fc5854a1f88060e441fd838f096612dc096854c86070c0c38549f78dae1b2c52a49ef89e247b20aac15502be2a824efc15f0f522aec5308a45066a31ca4dec665163926d63318a2e93531c4436348d186760cc451f42c785f2234444987c7058e29dc12892c50e511f1e17c87c6858f0be41638237294625fe1988a6e91df2a7454a83010e5208dc96a48d1926a) (ReplayFast.packedGroup 6 0x12c2d1807d0d52355c3fa88af29490a860988057149501a603485c9162a181c508424f807e3322098c2b7071a0e4409886ed093a093c1a180e50652015c59381550f520e341c780a30fce0c0c59081890be20f6c365898715c601ec49d424f82620adc02b815507f607ec12783030c2a4c52127c39302621bb41c88343254a0e3424e80e5056e17dc02b81550f520e3c051824f07b61854308807b0fce17c41a782d1058e285c50482a112d50b4602b81550f520b4454e434f80ae286c5748b1b131608dc9554343856e015c0aa83290fbd04c615b813106060ca630a80a28607015c0aa80a304ab11643f3413180ae05542fd82b707260e4405186150c221f9c3ef81890be22f7409886ef11a24a9439087910606095454e8a17164226245738a7716320be408d82890f8e0d6c11b928484ab28ac32082b700ae17dc0aa87a904aa280c4ff833102e909563658a2b0c8208a437780570146062415b85f702aa1ea400f803104aa24cc47587550eae138c19582bb02160c6e101857286072f7402b81550f522a8456a898b14362cb45748b1b14f60bf43678303023608dc14494ec847f28545808b148263015c0aa85fb056e028c30886150fce1f7c0c485f106160c6c013c37105221014019802707f600c433d823f0262508218dc03100ae028c0aa82b70c2a1f9c0c4801f021e18442c7840507f60e3c174831b065245841ac8183013a080ca358f2304ca3bec33d8f371dce2fdc756432985d2015c0aa82b7014618543f385530c22163c20283fb071e0ca41ac8183013a51ac132867b06863d5c7818f291872215c13f8eb686870e3c6bb8f051e5652ec931432980ae055415b86150fce154c3ef85fb0b1e45ac1a188bf113e0e641948049193635646bb90268687015c0aa838f12a211444658427292e457a194c39924c6012480a431b85d200c402b80a302aa0adc30a87e70312007c08785530fbe17ec2c78391071e1904689826d22c201e497287910f1e23cc22888bf113e0e64024804b20290ba602b85fe85a31b2c544893b12ed0ae64b8924911790ade051907f0e450a86365893a853f1924539936313d508064d580e912ca03b44cd41db930e19244c0418988b2093a0a1c08907bd02e605c8ad5139213cc57d40b9958a0d0c4d540698f16283a02bc0690172030402b8eeb019201a205cc069017204e622c80a2817302e4396813905a21ee209cc13906a2352209cc0b90dfe12e205cc1430ebe0dac16187b880d30a7c034814300d2190c05c86411aba346a05cc0a3071a0e3c1ec80a3053e01a41b581390172062400f86df0366027466287b90ec2076c0c1840508060e0c1fd8613143e19dc2a382011e823cf47968f430bba3cea100c5f701462ff43db41b387260e3430a85c2831304e447280b8827f0a4439987b8827301a4321877a817301a414f836b0586028c05c838d071e2de205cc7b90e661c841c886fd027e0e4c3b686df0f5204e405c829f187a1a6c4e689c11346267c10a8997132629fc59893a71336254c515884f1372181c23c413f80d20a7c0a1413980d20a7c09c813f028706cc6a4413f8dfa12e209cc069053e0daa05cc91d014501a60518403071a007c018838f049e01a43758bcb19aa0d4c09c87a9027e042c15b82bb05b2085411482a719be1ccc3b0817f02860f6c03d80b918a227f44e283811325050e018813f00d2028c1a986eb1796093c00f810b056e0b64153873302721d8416982d7053e050c05883788287100c018813f00d2028c66a83530dd62f2c127801f02160adc16c82a70e6605fc09c8761057608a466f828f042a30f462889c513261b3c82e897c827f04e4034828f0a1e513c04e813f05b20aa434d413f80d2335404e850f06a6080c0dc81390dd60a3c20194e719be04fc68d94b715fa15cc66f81e5295504fe5758cee827301a466a829f057104be287812e80d301a428780a3049e007c01889d5021e04be1ab895680d3028c127838d003e00c41c78143021201a439992991356266c4d189650dba2244178870d01da21bc3fc87b700f604e409f898f0d8626ba034c143069e154c051838d003e00c41c78109253203a40978d490fb61d8c3af876105d227f4058891d04ce02ec03483dc825f0e340518031003e042494c80e902861ccc39086af0d821adc14f81890f520e3494c80e9080a0fcc1c9802d07f60e3c15082010d1e1a24097861307b619dc82b80c3272215da0c4c7a9080a0e341fd838f040219f40978615208e184c1ed871d0c0601ec1778a2513f228b45108a1d031228ba174c7630ec2391481f42a181d200cc00f8b2914e6294c54c888f159a1b7417882a11a9e219c100887f025e185418d8293045a27ac0fe900082870b0c14f87b905720a7c52c832901460e341c7814305ce0ba417089610ed60f6c14f80a3006202cc48e8379926e116c2b94143871e028c1c683db07260e3c2fa87b9071a21ac37381430ee209942e541438062007c051808902121b9c4b0837905ca1c0c2c787a90f720ca42a9829f0caa4e84059879d02860cbc8b08d251aee45aa435c92301450ca61a7886b06523522491c38d071e18641ec491d871a0e3c06183da86530a441c9839106520c9c172876c90d70a443dc829f04010d3e201803102fe0d3ca6e479d83fa1dac2b1879d12c11ee637e86df12c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219407f87611a6e258207fcabb071a0e4c320927f0bee0e44376849d01ca01f4016808b0f522af407f8d1d134e28ac522833f18e503fe072802d0116100c1f9839307222af43ee94b5254a277a051c07d005a0e3405180ff19be350c05f40ff814601f430b8701017f00b40458ab1156e192455e86e90ec221944b040a380fa00b404584052866353203ec38d072227540fd849716ee1b8c1f984050cb200b41c68033003e08b45ca8621227246a410c8ab080af2c6c3328a36805b04e415b812501460f5c02b815500fa1c443f180ff017e0fcc20281310cb217ec201838f237e362473e8961005a01943c8878f0a2647e490191f1085a12f40a280b71fb505161c791bf014e221440b413980ae055409287e3014603fc05f82b700fa1c441f98405026219642fd8403071e1edc0598d3d12c21e440168513237e47c48fc8fdb23aa15546db402d8726015c0aa82b700fa1c441c881250fc64a9405f83f3080a04c432c85fb08060e3401683fb092e1274a5a850705d245aa092c0a3071e0fcc202813100ae196405f91bf0aa603fc22c87b7016647546db8fda81ff02fc15b805702aa01f438883f3080a04c432c85fb08060e4c1c68391005a0fec1c781bf01fe04943f192a5027212cc0a2814d143627fc3828a07066236b424b849d0a0e45aa0a2c1450272049405f805707e610140988659151a149c8fc414d85f2051409081390726015c0aa82b700fa1c441c881250fc64a940518613017e17ec3d482c312c21c840a6828902a20cc40ad87c10da60faa0adc35f0262015c0aa87a906fa2c0a0a8c35f00ae05543d4837d163505361af812107e6101409880570cb205543d48a6b14de149c6d5837c828b0adc02b815500fa0e441c7813909660e4c38881250fc64a940988ae315122ba45048adf14ce0d7c17c837a8273015c0aa81250fc606fc15b807d0e2217ec201839107f60e3c2a48791096e0b7c4b0412580ae055403e87d901fe06fc05f82b70e220fcc20281310cb2100c1c6839107f60494251855123f214b456b84970ade43b2092c553056e015c0aa807d0e220e341c8838f028a159c2b584b3158103fe07f81250aa604e40a2c38f07e6101409880570cb202fc8df80a30f6e02cc8ea8fdb19ee232a092c0ff08e6015c20183f30a2605543f180bf056e01f43888405026219642fd8391071e47c46c489610f2212cc57484f115b503fe0df80bf056e015c0aa807d0e220fcc20281310cb21ea4201839307220fec01884a30242361c07f80a30fc6152430992a523f20604382852721322a3457781c906f903fe07f84e3094606fc05f805702aa01f41f984050262196420183fb0fb215448fc852d06022afc27b84590636273207fc473017e015c1f984050262196407f8125040643b2092c0bf00ae0fcc20281310cb2100c28991f081ff11cc05f805707e6101409886590806146c8f840bf856e015c0aa807d0e2e1ea41c8838f03b6583c0a280bf01fe2d8405180890312054c0ff81f9017204943248ae313d64dcc579412580ae055415b807d0e2e17ec1c681db028a100c1f980ff0146062428980bf0112054c00f815103fe296c3f1871112c21e4c176822f0b460b442fb87a91542056c39840ff817e076c0a2838f056e015c0aa807d0722583c38887170bf604c4161896101fe028c0a6808913ce07e40a940ff81fe076a05fc1db028a0e3c15b805702aa01f41c8960f0e2217ec09887a905be04944b080bf161e2b7c4f38ac9029a06243ec825f157d05360988ac915be015c587815508060fcc57687090a26149c4f74145856e015c0aa807d0e22100c1f9838d0722125c24e81010a3203fe0c480a2817f0c0c2d1805702aa0adc03e87110bf60b7c0ed812505ce0b8c1c8813108060e4c019801f0062028c0c487b70fc64a940c080bf028a053415080ff045a42aa0a6c0310806060402b829f046902fe02b840307e6028c0c48513029a3b3c05f8ffd05410c0e0ed80890145076e1688057056e055403e87110bee17ec1c6839107f60e3c0ed84b3096e0b7c09689610e421e443f193510ace125c05187b700f618b405d8f3b0606167c2c885a316c2093423a884b18aa31643fe43038262015c0aa87a915224ac451642d18262015c16541db8262015c15b815500fa1c442fb87a903b62a8450d8b0f05f2168c168824b109e224c1bf815b87260e441b0835b02b62cd2168c057143608cc51b41db8262015c0ed82d114ba168c324830286530e4c1c8836106b62ca49528a7286072a6402b82b702aa17dc3d48a3104660d7439842d182622b7c37d811b145a015c0aa82b700fa1c442fd8131160e283c54882c312c21ea41fd893f05a21994581861301450b466c78aaa80fb0adc2fb813100ae01f45878b0b141e28b4365823305a24b1a03ec057056e17dc03e86d3060629742d1864914624ce45904303856e04c430c85cf00ae05543f3855306520d3c1a1806b0606028c1f984050262015c32c838d071e0f6c0598fda869f015c18183f3080a04c432c91d486871094465951907610ca602b83f3080a04c432c838f237d0b461c780a306060e3415f407d871e015c0aa87df056e04c430c85cf01461f9c2f881890bee0fcc20286590f520e0c5508a1b165a2c9c4c58ae9146e0be437a92870d9a046c1ae8233126225f4963929d10e6) (ReplayFast.packedGroup 6 0x196404e85b51d86304c0a1855308b253fc81540ed820e0b7405c8027005a022c20283f3025e19643f38d1d040601f40c4802d01161ea40768a5714aa25bc52389f70af224cc96f88eb028a0274016808b0f520db40db832b069a290c0ab875b147d03b6101809d005a022c3d480ed15a22b5436894db126623ac098836d036e0cac1a68a8702ae1d6c5324131805a022c3d484e30eba0cec54340ed80fa0624016808b0f521b74076898b1312536c49992df11d604c40a2c4e30eaa1a9423f4131840601f40c4809d005a022c3d4836d036e0cac1a6897702ae1d6c4b9412f817204bc05c8107005a022c3b887690ede02742018393072200c40de81bb03ee0dac9528180820f00b41c68027232d02e6013810705ba02e2083c07d005a0e3400f8031022204240c49197005a022c20183f3071a0e440af84970ede146205cc0270b9e00b4045840507e60e341c8813103b6327464f90331a36051432c81070b6240ac05c81f9093d02e61c7802d071a40a421283f3080a022c64e8c9f1a3619642da90170806146c81780b90aa607ec6fd80bb18264c5c76141fb871e00b41c69029084a100c64e808b193e346c1f9851b205e02e42a9803d262e09bc76141db871a009c01681db232d07e603e838d0722028c22c849d0dda248a0edc38d07220514074849d02bf10141f986e90dda1962074c0e904010516016808b00fa062404481450ebe1da4a61864312c1051603e8189028700b43f3808a826301f41c6838f0286009c1c6802d235235040458d431a3610141f98131020e1962098c38d071e0f6403e40278262190403e802d01161ea41c9838d004e2c845158a5305ee0b74a6d8933256a051436285cb164e1bb45668aff0e1e31cc3a3898701ca3b3c4e041458b9e19040988027164228ac16e8a53005a022c3d494db1272214410a823e804f04c432080270d8a085437382dd0b9e00b404587a9080a0e341fd867b14560994133815f028a27ec50189f929b60c5c332823b12620cb419c8f1f11f6526410685d882bf10142e783fb0cf600b41c68a9d14aa28cc332815122aa35144b0832d0e6629da0a2c237005a022c3d48d211096215447d893d17ce4dfc50e869d0cca1762013c07d005a022c12a802d01161f9c03e838d071e0afc03e818905ba04c432085cf005a022c3d48a2b0fbe17ec18585f1004e051450b8a1b0f7e280c0af89f8828b173c016808b0f5205145968a570da209420a2c2c711dd041e03e8459005a100c1f9838d003e00c428c8109020e02e48c841318262173c016808b028a1f9a098c38d026200b40ed8e8b1a82350c2e78b21028a28c41b58a150e5a2bdc1538acd0526234a0edc1db0d06198c33281310b9e00cc00f8a2d1476053430c89f90e5a0a9c18c8a1c83b704c42e7802d080a0e341fd8e8b0cf646aa0adc03912b10556016838d1a6505460168405071a0fec5b7414d80fa00b4045838d1a5e1164321414580fa11644914139805a3532098c5cf0ba50496016808b0ee20e346888d151a3503fe016838d2309028e20183f30a32028c5b140ef81663eba05fc6031462180c4da8a3a80fb01f455380ef15761b3c55b90c5017e04c4016808b0f520e4c1c683911a661c1c4b08931127a1c844a692c101fe049453092a5157e4e9c5144125957a00b404587a9150a0bf43e040ff817e04c4016838d01de34cc4b08ab7218a465404583930722346c3b68761229e2a144ee862081df02fc098807d154e00b420183f3071a03bc556886512c203fc3968abd0a2613c48c840ff955a00b4045838d157e287c55487090a4a464a077cab7005a022c3d4840507f61f643ed8a85157e2af41b080ef140a03fc55986770cc61804ac18955024a117207fc60f0cd903be016808b0fb62af43ec8abf156e10141f9838d07f619645588649145219f433391ae817f1ad435780bf0f721b840a240bf957602fc17b8a450dd61bbc0a240bf956e431455d86af0d9204c403e8aa7005a022c3d4838d0e1624c4499887f232a04e481680ff157a051446885b10b7229148cb911301de03b414d89a712f21d640ff84e30e8602fa0a2cabd156e00b420283f3071a19645588649232d04e6016808b0f522aec364870b071a2adc862919512664b7c03e8aa7003e0e44018838f01ca121422f8aa92c1e043c377862081ff1abc35a802d01160e4c1c8876b0eda0a9c52280ef01da269c90f8978817f487c04e834d150a06dc530835b2611028e016808b071a0e44374849f0ec2258203ec07d0dda1b8c051407d80fa04c4016808b080a0e3407f9433017e465a07fc07d07260e4409c92a514c200b4045813110ca25843b08abd071a127407287a908060fcc07f87d9150a52d452286d7246904e6098886512c22afc09c866d028a183c07f414580fa00b40458761157a1c840988ab709c61ea455880bf0da61d5419e8942827301f455f8131156e00b40458405071a0fec55986770cc604e4a1980bf235d04e655b8663005a022c03e813110ca25843b08abd0f5203fc5028601024a1a4c19e8918824b00b41c6864122f209941148a8522aa0cec52240ff826201f4432896101fe0492098cab7005a10141c683fb0e021bfcae68ab3157e198c6a3412595762adc271802d01161ea43908761157a1b2c3aa8949126a1ca450240ff8dda01f4016808b071a)) (q (ReplayFast.packedGroup 6 0x106c668943e827f18a4104930f10862164327936d044104e602f842b007a20ec66484532af2090412288bf117a4c3c42c8815014e045c1b48821041218a4ad2864d0c961c9c369859311ee0e2400a8463047904c602f842b117a230440a88030152029cae5948104fa09e408b93b0825f112c48490d6824b02cc70f8e2c820f007c06d8059006903be145828d0fd103b60778e5081d3154c20d876f0b5a190403c8edb0b7a4e7428c81830a26026440888470b661224a6280ed04da12442df858f103203a407f819d101622fc3f1878f020e4134ab79050820f202491d8811108e308483584c91f3103fe8058c21215503b676d8e6281d3163c3b7841b1afe464c2df85ad0b7a44dc9ce80430a26146423984910306412c136809522ce203414d813b104a32fa05fc76f0836306c9dd840728ed02e6a0093d08147071c21a818d292102760ea8e42811718dca2b869680fb1bb49c24069a11640f47e491d128c63cb202bc41b1ade1de465a4033803e53540cd92b28063007c9ba8d090f4500b602080c50135009e0f7806e803f007c364802700fa00b41c680310c8206cc04e803301da19b452c8057160e2c4c581866300d246aa02bc09d006600b40768a590cda00c400f838d0b2e02fc8d54033813a007c364807d004e00c432081b3005a022c3d480330596028c5878b3500ae16842cb830714722c6c550823706c21cc2051c01f0d9201f401380310c8206cc019809d0dfa00b42028403071a0fec36986d70ea22c1c5898a4f051e0c1c4b08a390e7e19dc58183490cc6455204ec01f0d9201f401380310c8206cc016808b08060fcc1c683910fb21f54019849d092e52d402b86d30dae293a019c01f00662c3c36c8ad48067007c36a803280af007c58786db14ad00ce3698ac88063009c016808b006600c43ea8a58806700b41c9838d071e00cc01880ed0bda03a2018c031006701f400f86c9004e07d413481b2806300b420283f3071a19648cb401f804e00b4045838d003e00c43ea80b9154a2a6454880ed0cda296454a86630bf246aa018c01f004e1bf403e802d011610141f9838d0062185438886130cb234cc8cb8961013a466402b8a98803f007c17782f905e200cc051802700fa00b420283f3071a185432c8a0f14ba465a051c027047227ea019c0270dbe03b438f401f804e00b4045838d01461f5405c80ed0cda007c0348d40803f028c1c880270dfa00b404583930eda346c07680b9027e0e34019801f0472453c11688e5065d03b6016808b004e1f5403e8405071a0fec3098677017e466205cc0270dbe01f432a81b2814702e414780270dfa1b944b0807d005a022c20283f3071a0e3c07686150c2619648bd8d311a6a465c04e919900ae028c8c98791017d028e1c8838f0a3e12cc07f40578146015a07fc28f004e1bf437289610e422c541948ae30bae175425284a6814719240518b0281db08e401340b9817200c2074c069232902e601386fd00fa00b4045840507e60e34019801f0c2a1c443098659045a34cc8cb911312c20a4c10c809d16064664051c66514590276016808b080a0fec6834031829201f2013c07d080a0fcc1c6838f0062028c013809d08b2196430883d8813b028c0a14027814600b404587e7004e2c6454a82fd01462c6c36580310c8200b404587a9080a0fcc32c85fb0fbe1c2c49988eb013a2344390873912fe1d5a04ec02d0116028c03e87df07e61014018865908b20e341c7809d07b1028e0188027024a028c54a80b9051e0a44528832d14dd02e601380a301722bbc018802d01161da4201838d07f6346c1a3870325f22c7457085251a7d02e601380a316322a5417e8031005a022c3b7864100fa0e341c78553031211645e587d7162a260c48f8acb163a346c3818d2b02a2053469d8ae1085e197c343811b25a223d4ad440a3806200b4045870102aa346a04ec0310c82009c03e802d01161ea41c983910bee16c430892a516322c6c5288a6f0e4e0cd490b40318062031c0188027018202dc016838d071e45ec7288f151f5e4d046d18366806301f41c6838f00620f6a044c9b11b464d02018c031013a00b41c68f150306009c04c8809115200b41c6838f22f60d9c0774031817203fc05d8031003e01f40448109005a0e348168031003e01f40448109005a0e340198391071e03a424e832509321ad437680a3045a154c609917b29fe3c5205cc02d071a461409c8a2b00fa0e341c7892307b61c04016838d071e45ec013802d01160e341fd842501720ec445688c108a225442a99199127e0a9c3f340b9805a0e3403580ee804f041c16e80ed017200b4045840507e60e4c1c886590dde04bc46887210fbe4a940988b27153229cc1988026826302e41f9840501da196409788d1005a022c3ef878f07261bbc1c892a500fa1f9c22c838d05ba0e3c1ed807b0262443a013c0ed004e00b404587a916422c9c0ba8a988263199407685cf13f2015c1638a24825f00b42fd808a81db02e414785cf005a022c1c6810705ba1dc468d82d91a860b242da86188173041c07680b9025e00b404581550c86346a097c07d003e00c45e58189021d02e605c810701da01f4016808b003e00c4097810f03121f9a097c3f3080a196468e814281db041c16e80b900fa00b4045840507e60e341c780ed193a40c464f90291a36) (q (ReplayFast.packedGroup 6 0x79483042a1803e106c0cd948d036a26fa12ad0c90542049c14f90ab04aa0a9e1ba8e2a84ab0afc1468127008a10946729571263233f4ae7880d0aa6228405f839914c62fe46808255028638a2150c28d024e0a847728e1d214e434485b90cb0166010c0cb8f7b195e202c45f844b2196109498b8c2d12e20c2486990cd041a4352150c127053e0a8409382bf054e38aa15fcbfd056f298c45388132ae10a9e21281270896386c7128197263236c42aa8c031bba389c22381248543386485290ad0166065c6d88f76853f0a3477542938d1a48c2097c629025d0a464b490aa851f2f44a1a425f8d1a097a146c0bb027d0a26a6c953112a1097e22988bf04534c3c8314219a5ee22f2106c635125d07fe40d93e2834b12f42aa84fc82eb00441f7413f824e388a097c8491841049e86b8175024e549c875812702ea00f486b8425025e04fc0d28eeb2ae2302498b880910161a3c40a88a9117e568c0ff8f7f21e253a411a852721d107fe87390f112e207e43ca90e8834b435c0ba8127027e196c01e8065084a0e1c04f81a52ae20224a2588111012203437c82410363091442e88a901de062640195a30102046c0c441a5825e3baa09fc1ff025f09ac6728219025e435c0ba8127016208340d8841d0cb600f40328425070e3dfc40c822904be0a2483081a509aa43a467190f119d2402c14d813f08a2154c28c851527320a2e3b094dd091200bc9b786c727824d8209fc209007a10941c388bf117a210c09f823d1152086c2d084c5098e23f44d842898c5231c454f900e83634ecc99486111b2e06c2114c6290451097e04684250a7608d431190f104531a3c3a5957b128d0836135820d0452097a11ac065099e226c2b182352819097e85b8b7324c508361068f78825f0864093817521ae02c4135812e828b00f40328387028904be7bf812f1031051645e80ef117a08bc45486f9136104be32d90e7025e25c40a290e8825f00f40328387117a03bc0974145888a0194212814508a2154c878892f0f2a101c2a68547046b06fc25180a725da568a114c969219108364b48f7a84031c046cb412f807a01942128387117e22f4460823d027e22a440184bf098216844d888fd0105049e86b8201024e0834093820102ea00f486b8425025e3bac1148635046a510c9a0931710122054454874529d2568c222852721f508d6a8a8f8484530a2491b8234825f049c100817521ae04bc12f82890452490a12fcef11dea503c92187ff0b9e4a22093d0ed0bee049c0ba803d21ae01942128ce504be18d413681430516035c86485b32a8a4ed4a19874126823024a2593171022211c445900b16ca43c440c8a1918410a2e1008eea828718d422492432b9a177c0a1425f840207fa093c20121ae049c12f820d841a3bca12fc07b0896032c145825f21ad0a2e0ba90d7051608d491b91032a2a3bd2145d0d7089604bc7738289aa2a440a093d0ed0bee08040ba90d7024e16cc0ff865b0c6a09b49da825f1efe0a24145828d268220240fc87450cea0af430c428d97523bb2093c5f7040205d486b81270cb618d412f825505120a2c14685551752035c866428d9dda035c865428b807a109498b95fb188a310c1178eec85131094222892f0e8a202445e934108a23bb42ad8ef684bf109492185cf136222ac456880b11824d042288eed1752156c2238ef6824f17dc100807b0896049c06542559d4a035c7bd4127840205d486b8065089604bc77390f721a620a441589470ab6049c349826d1236309c47f93b71012512c4548929136106c6135826f083a06c49d99329092216dc2d486110cf209549ce851b0e5a1f5c3be42558a2a48849e195df2739094601e88bf117a230444f880307320e5c0418217007508fe29395a2846b3e141f48f88845f00f40328425070e22fc45e88c1102a22a4401924129d226c4ad1808304760da40908245104621f441f89030bb215fc43d95b90986073a093c03d00ca10941cc8127113a229c45088a9100e23044d895a32aca020a10cc17521ae019410c807121dd08660588f7e840309bc8764175a1ae08040ba90eb0cfe22fc405934104323baa0bacf6502e908661338175a1ae080489c81752a2a3b820bac201227205d486b8425070e01ec225821901623ddc13790b10d1a19fca419311117e007c8588419011a08f425d852b215e1114206863b29ea4ffc1f0850c84330194ab690b2840305d403d844b03ea42ac10080cb04d2435c8768eeb043208a62e78088843316ec575826900f6339422593bd0c32186c33c83f704ca4c9c5cd927929421b8c9b78489091a0db4615944920462daa100c1f503ff01ec22580cb025e43ba0fcc8a923d626c20bad0d703ea07e40ba90cf2a2a3b920bac1f903ea05d486b842503fe0804316820daa2a4402100cef313a63bc20ffc26921ae07d40fc8ee12a2a44e20fcd0c903ea07e40fd406fa95e01ba0fdd0ed0c5a3baa0fcc2690bee07d40ba90d700ca339466d8ee10c5a035c858812f2166490c2e785df13620d0c0a188ab215a202c44f93b709e60e5a0fbc9d321d507d613390aa83b7073c25f883f11ae12a20d9c4cf2aad0626104862906c6330a0bac039007e3b920afca6d03a905561cc894111390546a928970829b065c9d241498d1e1d242ad934b08a9051634792568287007c31a8449011e) (ReplayFast.packedGroup 6 0xf5e6fb947520390eb671d9475228906c68358897203506261d580ff031233ec67f87e08313030c71c4185875603fc0b180b51f25058e0b183ab01fe127c0c2869882c706c40c483ad098a0eac07f8185008601ac0b18f1d28ea01c473f863504da4ed440c8741032e4f3c1eb41638086025c404881529d206fc408885d00d610941c380c3041218a43f495a510ee033418681630976060470844c5875603fc06181851ced13062ad868f0cad0eb60c4818505930eac1b18e50831306c41d584a70612010c21283ab1faa03fc0c48fdb012e4c5c16488090ab648ec45483ad1fbd0b260218425012e302440888091a463f720c4c06500861094ab882c90112512c4088809101a1be411b8c7d048a21744548188894f0eac18484a689730eac18444b7816639da253c3ab1bd20d8e06180fe861302d407f41b186c606c402184a7084a4c5c04b8809115257f440a94e90a4e202c61691ff061247da253c1b1093d12967f986891fe1127e05a8fd8893b1a3c9004499884a4c5c04b8809102a53a445495fd0a4e30244a09193061246620d8c1b10086109404b93171812030c0c288091282205445494e92bfa149c1eb8e7e86532054330418580d6010c2128387012e4c5c60488091282205445480ef29d20d9cafe86f90a4e31bc1ba81851ce106c60d880b50651125e2d98865163e50cc321953c8653106c0218425070e3ebcaa2826d0652019498b85531ec220640c88aa3019a033c7b784d5033a537428c41b1816a06c2142c05926b506c69928065008610941c38fdb190255c4142808928962044404880d046e06c222fc38708bd12161a98f4088ff1e1ca7e43ad8aa610947ea834f088a1e5423294231ede173c1d883ad0012128cadf81bf0a9511e6adc8b0c88c7148443b445f90ee22a432e445d8de2126a22dc3531e8511661a98f3c885f128c642441da62625c2206c62909ce4a7a202c78f2a75100e222806b102a22a4a7481bf0cf64f9c9d743fb8d1e156432b43f3861a033461843ed837e4faa1f5c19724990f7e8fb820d24010f669fd892e87af0c2473c43d586a63bf21ddc50927690e4e40a88a906e90e461178970871f4f1c2d585bb21260ea21c6c4cf088a4be460c4383807e21b21b6c06b06da1fc41f695f684470a6c610860704450e06032836c86ff011c1b6437d808e54e210cc21912e10de60358425070e216a1bad4e924820d9cafe8369047604840e79563107d0dc6212838724c653ac44e436d830e033c10483110fda20dc9bb436b902e22ac45f88d9128d0a3e035828e86cb18a454f4363875603fa1b0c3110636205a1afc48d05b10d6e92f914286b312ec165435387560d4605e80fe869f15547eb434d95a625c219ec44506790d2626c82ca868f2e444b84343813e032a19ec4d90c7a0b2a19cc2eb05ca07ac9974335846a0cbe3478f448657023c0cd4329a8ea37a2192cd711f250c6e41a8859001d0c6631a943082ab012c0aa842500962792185c26b10310c1e45f88bd10b22054ad294e9061a1662153c6f90df60eb214fc0db051b213416d42558f2a24bc203940d0a9a128c0df95a325da53a20d6d3c1035a3c349f0413f80ca00fc09f41a781763cea09fc8bf117a227c454839926e20ec2095d4d91d11049e0048a6c824b177c4c2411d8b1200d207fd0d701fe09542128387051a339409f80b3023a3bac875812b04d2069c0928415278e049c346867f29064c4445f880b02c208f415393f12a1241842958c95201e060ca6f80e105b1049e7b2811c824b10941c390ed0d1a19fc45f930f024e04920d3c425070e3e1c346867f117e30249f881610082060c8308cf11eb104ae8758f7f1b2243ba093c23d253e13bc9f8412590160a9ca84900c823b04fc059828d01fe3bac8758f7f00d642ac079c043084a0824079809681ff049412a813f07aa187ca3a829f01fe16ec83891632b6218841f883f708e61b8c876811d084a439c80589950082064c87482c7061504762d58ce504ca123436390e7217618a499d868f127e43c207fc255027e0a7c14680b328ea43b41ea861f00a210941c38ce5024e04ac04b88111012211c08e841524320e8c2c78489278242ac7bf806b01fe402c63f820920c21fa40d3831f019a552a07fc0ff217504760958097101622fc40488151022217421283871efe01aca7490e72156402c13b819318fe0824314832b060e2a8cad28877023a1cac1b24127884a0e1c9c190ab008655c44048f7f00d6439c10486290fd221dc25d8126861724bc8784309888a109404b93171012154c6b34307a79e23d432295c0858f1a3c1844127819a0e1c40a926d10ee53a413084c3037e0c34185412584aa0c1c093844b024a0a7c1638f7f062f2074877430b83024182184c55b16110c1e093844b024a0a3406543038e021bf430e412b80860104800401f803e04aa091c01f02450c0600f923885f3007c1dd42f7803e3a0a178c01f29190bb600f85348337007c0cd4227803e089a174c01f1655040e00f810285bf007c39742dd803e55ca16dc01f1a3d0b6600f949a85a3007c92a42cb803e103201ac01f00690b263128683008655c499e8809101632dc68142c7a8ea43b2161c6871811095612a829f0c5a4322153c16105b6418212ac127053e095415390d084ab09b48648255024e0a7c13482a6857f)))) (q (q (ReplayFast.packedGroup 6 0x107c0408971046e0bfc08d824b109623ec94e84a90d4e12fc22f85d886f302d46f44371ab9e13cc98c436b8d560a921b2d19f032e454a1a9c69127e10d2674281931da10c660cb809885db124ca5842d9899e105404882d918322ce212ac491180235ba11ac491273a5134ac74185888a133c0d985630ee61c0c04341218dee1becabe411f86a608d41768641098e04840c2894704aa047c1974255863211620c2c121098e0c6411a83ab01fe0d4c45e8815115253a4afe81bf09464ebc79e4121898e0c640c282ed0c8208d41a984250242251c22884590aa60cbc222825482430d4c79d823505da131c18c865b02410d1e0ef81b3113633ac38b8af10bca48aa090c629084a0e1c45f88bd2a1620544548393248253a4afe868d04fa048218cc2ed06a610941c384b91d5e04fc11e80ed81da57ec45e8815115253a429595fc81db148c29080ec85db00541a9828984d23d02129c41b063108ee9e3805b2c0e3ea4a9d41db8aaa13e2090c1210c5208f4a85847903b508d622d822f187212141a982891d5d08be13480148433006cb00420789ca21ea073c6390691005600a80e707a9005611a8015040e503c3ff822f084a200c46080e706a611442a98219066a3cf211ac015040e503c3ff822f084a200c460823f08a108be10c8015040e503c21287ff11523cd42e7952701ce0d4c7a092431d5d086600a820707d2039c22d420781ce06161a981651b9d049e20d876f063215bc093416587560d8a093c5bd0b5a0e74788411f913606cc0df84a301db321ca7440e7802a54540738127023e0614076818d043244da076c18502ca03b431a811f024e039c1d5913720d625c409f88bd01fe202c40a874527be53a41fe83ed203506160b280ed0c6a047c09380e7002a11141068745117a51b489f40ed802a047c6c880ec82cb059408f812701ce10941c384bd027e08f489d4127823e049c0c280151b22039c89a913d226e106c31a844503360834178826d0cfa44fc8358819244e1a440fcc31114e106160938165823e039c00a8425226e44ec346867f18124fc445f800503060584183906a824f005408f80e7075644d407f8127227609b440c813f101657b4a8480992226406c0c585c120d504fe2128817115622fc95b4127884a0e1c346867f290618a49888d73117d047e073832481db44f4073c0152a2a0054073801501da047a079d1671eb6225c7b440ed97aa1094a5683ab008603fc09f8185012e4c5c404880d2476228453180ed082e09b440c80b502aa049c07941559ede0bc41a7413f80860b0a08fc015023e039c25b8fd4823f047c0aa8015084a04fc07381648313105c1ca818882cb105c1ca804318124c5c3488165031303a418c413f81ce04fc34381859cfe02cc7ee41659fbe02cc7404163891253143c787e282ab0054073801517aa52b208fc043002a0514021811e828b1fbc531413f884a37b208fc49901d904562de85ad18d1039e03580f281071a3c09c401583120d4c0b18efd030a01ec1d5816301fe0d4c212844b028a047c1ca8165002a020c22d83db041a04fc46592bd1e75020e0b183ab01fe06140a2811f02ca0054262839500f6109422583db027e232c4a3807b08960eac1ca83db06a610947a1823503363d143e78a80802b0e5401e806500f60d4c212844b070e0eac262815503f2163c4db8083048a090410b83db027e186c4a385cf12823cd444e88ab115e45dc00a881f0fea0454073924129d23164957416586a6081c26281651e81081e1a98a231e81047e0a28185007a01941d5816301fe0d4c27384ef023e08ec11785b3082e116c10684450c6a0bc43a2867d276a09b43ff879b0102504409983a927ba00640dd8da705da150c103422f86a610946278c4d1e2e3c7c117820d08a2156c790423b80f60d4c78a89d70b662b7420d8f43013a3b1c0ef819b05e20a6c1298067147a3b6208fc4ef09ce05140c2816306a608ec08f8347065f0cbc7a0434782c60eac07f84ef028a15a443283531e8611143ca892f0fca101c38b8799125a503433c85e515e10cd62228d6684770d4c2128f4118aa31647a18335027107e63ff880312823a520a2c35302c60614273814503f23cf20b2c1f9007a498c44e8815115253a41ba837102ca0de20fcc03d00ca10941c392cb073207e440a88a901de08fc92094e91e6a568c46581cd03961be411d852b117e230443d88030cd2020c493824510e907e601e92cb073245dc36c8065070e1ffc45e89b70106232c4b88245042e0dac00a811501ce11849af414589ce058c1a981f91e7a06140b1834706a6315462c83911e75047e01e806506a60e1c08f89470df222f40a280ef02723d220fcc16306a63cf427784e7030a0eac0b180ff03f20d92278c4d529ba142400d83a886fb15bc24b41f9883601941a98425070e3c547a195450b663b1c18c8f450ab2114445f88bd06fa20540fc80cf29d24acc9988ed886cb13bc27381850756058c07f806510ca0d4c1c38f151e863d0462a8c5918b604e43478f450ade4e6414583651db10a2e2b78415033a13544748519055a0a2a11fc815115208fca7444ef89ce06140328070868f0d4c1c383471e75139e0b184c7875603fc262c353093f02d4757418986a6058c79f41858756058c07f83530186373a0b1c3ab01fe284c0b181890309) (ReplayFast.packedGroup 6 0x2e8cade88210daa1c9447b434d802a39b4a07912a863300548219019288637f2183c0c302350af673890608237005486e40ad802a02b405e8f2c810300ec04f80150102046c15e82d90c6a005418c834d1c9e00e41b3940f060d0d9e00a88010ffe202c1a1830f20ed0d3600a826d22c2065c6f8946b0b3a09a471b4343902a1d14a7483fd07d90c660498342857b046c00a831905790d2684780a323c50c6608d80c3063200548634319802a09b48b0819728d6167413490a88237005408d803b002a019418c80bd1e2600546e6803f10da09a477d43358622071c0ff431980ca00ec1378342846f030c77440818076027c00a8081046e0b6606b918a846f08dc040803b002a09b48b0819705b2393c1058247060f09a488842d9802a14746f88dfc857b2ff48c542378102030c00a90c7002a1474804408180760054032808102373ccc05e90e2810300540568081017a3c4a040c01504d202f404080491b9a21b43d840ad802a02561378ee8810340641c18dfc80cb005405d8f2c807718d400a83870756020408d841710ca02b47e7826901660c04143913904da39bc25d88c30cb2010c032834920861d0404a820910122034407880311c600ec27f40ad8236219420b8081075609a411b82bd050e230c05642bd802a3e44a218de6815b08dc08d8269010200541369161032e219420b80930c6a0eac224830129fa12ec04c8811101a203c423880311c60a1c32c8741057a13fc23993d5002e02d405681bd06e6150c09f93750ed20aec854940f16fe37f43038c20850f112431a95cd082e490c047906f02ca013495c82e705aa02d4013411b823600547e780b521c5046e040865b002a0eac1369161032e09a415384490166490c1ee94fd0b9e4c9c1438099101a2284401880911520054050804528d6298c67c8e3700ca4e8c9f689b7076609241218b9d1766046c86c42a7802a3eb44c68f90850f4444a218e4e846f005405980c31ef908be00a8fc882cb0244a6382ca82bb00541d58dcd1e663bec123940f007a2004421923d2a363c4c2c78fba827f2d1c5a28605169104de17887a303c648940118178823f00547964089816a3ba2040c081002a3abc06080bd1ef9020600a80b5016e02c4774404d85c24ae433d4015823e01340ae80890102059400a844b07563e9c16c412b90723f52044c11f009a00e41538089025608bc34183ab267e03fa044c01501020c1c0448137025616ec117868f00b6581c08f804d007210941c383ab0c52025c98b88091fbe22a443b82872b4614847eb4137811e11241c7408982560c64044822f0d1a1a0c8ff4089809a0194095811f027e00e400a8215084a0e1c32d822f0d1a1a3c9a0944b01124c5c7ba8809046e04dc454824b2b46212c42988fb11e217642ae862708c50c6608f804d2a2a4132183c11f009a00e416c82a7854e025a16cc3ab01fe04fc05a8fd4845f047ca88804c82bb0a9c9a0413f8256013408f8391070e109401c8629012e4c5c27488088257013409582a707d104ae1d580ff002a09a45c540ed903a3a5a026c08102ca005422583ab009a3e9c23080ed02ca04ac23080ed094e047c0b288bf10162074a848e08809b0e1c212811f02ca129c0268307009a03b40b2812b92a239fa026c11f094e01346168165027e0052026c11f084a0574228812b01da129c04f804d02ca3a241ea8e9a82bb047c0b28015117e04fe13483191d0d04ae07684a702ca047c0958947045e121402093df012a3a1c13684cc825703b42538165023e22fc45e880b102a04fc9ef812a827f129c076816529b23822076c11f0102059400a844b07560d34076950908b103b608f842501da11442a98461128e1a3c33f8081002a0d349e384a7013e013402d81651012202c4548335027e0d9c6178e931d1a173c2dd85ab0cf21014b0340ed810200541a6811f02ca112c1d588bf101654247d384a7117a22a4afe84a3117e202c0408015069a4f1c230809f023e01340b28425070e301c0ae823d1be603b416c8e02869b118432d84a702ca047c2128387069a19fc22f9509045e05742498817115604fc1ba449382ba02640c18cf11c21117e212834d08a2154c25381651012202c19a845e869b1184253811f02ca10941c38307917e22f4405881529d206fca8483071016057411e80990976060c9e98e10860f22fc4058461094e059408f8e01083e18a404b8df301320d340028183060e380a230c01504d21182242c809128239fa230c1651cf90f560408165002a112c1d5855b07a9117e09f8e7888b737e40cb8e00871f1054432805b0b762bac1c744599f4e08ba18cc80b04ca0c648b5441f9016063404c43d5882e21142df88c3091a12546128e811cfe16ac27a86c6859338440c68e12845f05946ff408188b2047c164822f0072019400a8215084a0e1c404880d101622a440188bf2b463cd420f808112a219fc22882ff046e046c125884b11f64a742ec86a70c4e118c25442a7823e00e40328015042a10941c38809101a202c45480ef100622fc1538f35083e114c300850a845f0f54117919688b30b241f4d341023d0f56164811f07560f5440088ab117e342c50980fe87ab047c1c9c80b2bd90b26164822f02ca4d9c08f4391823e00e40328015042a109454593b7129e2024406880b1152200c45f95a31e6a)) (q (ReplayFast.packedGroup 6 0x54013819100d22024023406980d600541c3881529d206fc4e195b302e240640668cd2804f005401388090136088c2e08170808f011c2e0903c808f57b400a95712221009e03584d5033a1714048863508360b2c2118815115253a40df92dd006650f433c40038102046c0238027007618d432d80b50006047c222851f0c6a02d400a9161031601a47e58f91098655c40218311020a2044404880f10ba48ec45488e3125e19ec9c3800f14da3f4c2e783690012034c3a683b503a213f427f883f11ae0ac2034c445007618d403485b3276a01649ea8495041a498433e4069802a03bc4048222800700548b080031e623cbc1248eac8007039400a91610006062c00a83871f9a3f2c7c88c7518f210b420f957100860c44082880110222024407884710ba222c91d888d11c6003c53686310c6649341b481c30012035412180c3053a0a646f388b724f61fe4120813d00fd000e0c580150006476c89582c52ae2203c47180690b664ed402c891327a901a604f85f7028d011e013801522c20e1c0348efb1d8a07e479780470166130c1c08dcc80d3009c01d89fd022a057422281bb0bee00548b086410cb60134408880910ba064ca7e922700d1064e00a838700d642a415e900882bb111401d801522c218d432080b503f20134404923b0e8a3f2c4f18f5e822b009c4fe81bb0076005432d825903261124a7e80b5244e3ba42fb801522c21904026881110122174034d23b06224bd40078b5f06d21a5448c8b4110c208cc1414027802a009c034824d022a08dc0ae41158c6a106c16e808f088a00548b0818b022a3f243a288090136010c854411593ae0452126c0690c6a106c01382dd002a4584aa2824d06223ba41d580c303be0f6c9468a5e849b55142fb863508360b74047801522c2062c111880901de0a3a111d5ed0136010c88841158756030c0d583db134901a631a841b004e0b7404784cf088a00548b0811503f2062c03481b503fe2664a7e89a110e20cb44ce406983be4a3403441f9870e3bec7628ead008e033c188820906d901a616e8019011e00548b0818b02e2026c4088809101a211c03488251ebe3e447e780cf054e088c0fc41718086010480c41158c6a106c01382dd011e133c00a91610c82196c2fb811520be06d415081ff0d2a032c4cc891b00f6213c4c8824d0536402208ac6350836009c16e808f002a458443281df0aca4a341a381151df63b147568f39030e0a6c188806914e229a444387cf0681045631a841b05ba023c00a91610c82062c02688111012217491d80691ebe3e440678311041203dc0b840698862100a026d5ed01364edc609804300820f5a013c01522c201a482f83071dd20eac432841b002a18d41438f7d0892490c059830104ea5734a7e9227022a141432c804d25720b9c16a8026860f00548b0806920be21940a18ee9002a3df4143c0150006438213ac44929fa106c180808f0c6a0a1c12986590062140c1b993d5002e489208ad16107ba0c445ad4069802a01a405a908b10ca00548b083ab032609d47568c7b1f9e062c153811529c909d600a8f2d002a45840c5800323a1064e00a91610326096600a9161070e01ac13a806b002a45841c3818b000644ac738904080d3219400a85f7028601a4aa2828f04b2422a147cead01ae3eb212cc1430bee00548b0811f028f00540c5825900070a3c97b8003284d01a600a908b10ca050c00a91610c6a01a400a9475276a1d047e48015070e01ac13a8015028e39b4895904100720b32034c865028600548b08387032601ac13a818b1256026c404923b00d1064e7568fcd1ebe13240c942759df63cc476284c906fd096606b91888493063c0358431066907fe20d82bb0de21dd428d4147802a422c54b903c822b01440a381ab0b2a12449d984b30229064e1888a9281df18d421040ad91720192040c0152115019622481bf08fe14ca01dc03b002a473a01dc015075600ec035808110ca02b403283071fee03bc068819300860d24021806b002a07fc05194431c1d07fe73682492119064e71b9069225600e405140ef87563fdc0778635002a0d0c4049571268238da077c3ab1fee005485490e3002a510c7104095861e4182032c0ad0102219401d806b086200541d580651fee025406880ef1e66423c8f18275017a071c8b08ced032503be218801501de02f476b8dcd1df64c3479840ef802a03bc8548431002a3884986906083270c440ff40ef802a4382068c417118616b402c8635088a573433e879b2aaa0f84a1b409587563fdc00a809504de3cca04ac635002a025405e8dcd1df6503c1a187fe815b00ec0358015070e02b4134830701de09640c980d1227239c484740d1815a005401d8269060e03bc12c93df10120c6422280d0863318d43a24259a08640646fe8ffb0493091c9cd40ef860e020401d80ad04d2105c0358431002a0e1c17883190082064c9ef94911022202440788471116205407788e3248203446b1913923c6072c12488f481a34f7c40488152482203c471880d100601ac020838701de204444588470862064ca488015069a072c47a80d1281e307c124c26d22c20a6c9268243841209649c7821a81a34f7c40980d1101223d4020843100d6064ca4881cb097a20549208369101a200c1c380ef002a38dc67c92511b5e08fc12482430ba2) (q (ReplayFast.packedGroup 6 0x1fcc4038197043e18340c0912e815b3cec0c984bd0aaa109c056806b028e01cc2208971117a22e479f85e302e2508a032c065268d064e0358147015a003c04784410c6a2b9433e93471e9a150c2a2945728c105c621783c4815b051c035800f028a023c2208635015a4d1c33e81710bee0f8cb0885451e7905c6a2b85431e79051e0358145028e3c540b8863510663cfa0b8c03d10da3aba0a3c14500d6051c0b88ca91e7d05c675787f70d223d141068f3c828f01ac6548145028e25c446088031de200f412395cb1d5d051e25e8555084e01ac6548417028a00f422086352b9a190403c800312e222fc45e88c111c2205445c880302e23ad462f8c61028e57e4ae581cb039a3b741228241059e059433e88db0cb21e1c3a0852f0956076a0b8c9711182200c45f8843106a00f41238127225e572c0058009026609b40b8418185ea4aea0b8cea904360a6c750805914da3a8c10d829724b5051e21588b914f105160078dce80d70c2403540ad897a1554213812700ba25c491280ad117901ae00191b9001e000c7928171028e05140c08fbd0086190432d842b00be01ac602818d1012202c1059491247622fc1228241038207144f495fb2baa156c349891b1aa6208a035c63500d642120c0c6351cc201ae136806a82e305c400194071f7905f602f944a82e3000c72e4145884e000c02181451cbe3efc841805f038e52440c5826d22b5058e2aa815d884e4c5a0acc2472b95051e0ac81470006057400180d70086504c45088c128da03fc0b18fa51f8211947e341639cc2119473341478006051c0aece5f24de3efa0a3c043028e035a0acc159000645ec20b82f1237505660018145237105462aa9316828b15542139624827b017c92f413b838e1554a964137870a00f402f855512e254b445f88c104a2072c0e6889f100645dc1cc95cb08ea091412082172a45049e0a8925e8237000c792400f8166030c86e80bb0236030c093800f026e04ecac894c1008a3ddc7c290612826229c4098cb104da3de209dceaf001f046c0939591018604dc007813b21d651fc022842b056e42d43488c088277003c09b811b024e5304ac880c320c243ac13682b7215e42940c583132b39003e09b811b024e5304ac880c3001e066c1ca90611dc23bc42ce80f515ea09b41938ee3062229c4348820d1ded003e09b811b024e5304ac880c303da0e548308ee11de23bbc025859d04e2504c452889d114209b4423885d247623047718b971dee094c3b78af5064e08241888b8904420cfc0074137824e04dc20d811b018642ac86489bb297e09b4104858f201604ec85d413781863baa093d3ef0856046cac880c3026e049c09e8145215a43cc025859d282627944508691118243e422887710f2a154c3f14145a15610ac0a28eea827b04f485690f3056e3bb209ed0ab027a42ea093c26d026e030c08d8eeb2192190403c84410c6a105c02883cb12ea4a4c2f98ca3024d051606a90ea826f09b4061864100f2046c2208635026e336c8568ee1215e42942aa8197028a429c20e959c828b12f420b882d023e11cc83088df09f504de215811b018604dc0a28ee322ce4e5485e4145809656440ac90f3028a3bb20acd5910279051e5639412827b3bac8758197131904de3208079023611040618635026e0acc623811f219642dc0cb8ee4826f046c06190c9088201b402883cb26864d942c482f9024f0f2c3208079088218d4ae6811f0372269208fc41702ca26ea08dc00306c646ca08ad1dd23d24f6c8f141059d6a3a9c7558eb31d76012c07bc59d02b22e5a077d0a301de062c8b740efa1464bdc90940d58b3a4112069c9712325026612981270ade1dbc0b194368103155425e937d2b8101fe00191b280af015c04b406b9e4a01ac1f3842b21723e3c7b5957104120c4412b406ba23e010c98b855b125e470a02bc80b117e25c48dd404d8996094a016c02d102221747b982090075011e3b88c2280770c4407b8a92800709bc13480028067027c06b400384da000a013d5712151000e08f80270076000c0488865002a18d4019804d008e105c2d993b51f9211249218301040253f416f85df09ba4c9c36387690dd204dc9cb81bc808f009c00a9161009a3284019803b0bee000c14792430166011c2e78223101222a48e8842d1e6a39a2023c1e5008d01360198015016a3f22019c0270066000a023c44509b653f4993878c806700548b08033008e065c8e74047813200ec31a93b50e82105c1789475002a202440788e323a210c400a8e69239e12f411f84fc806700ec00a809f28724612013c0151e5a000c0488635083613541658423060200548b08027006601340238fc8809b13540c1822b06de329c42680570646124457a4047802a011c026880901364edc021817117f638da026c06b002a205445494e921c606fc4e181712012026c408884721520a6c1048c21043617f41d84047802a088c40688a1218e438c53190a88067106c00184d5060200547e4802700060054019822b2a8a270c86381bf25d257b2019c06b0006024431a841b09aa0b2c2118641008e55142d993b5009a094c4048815115253a40df83b10b9e19e4019817d0302144400d93d480d313541d283a100361444a6e40478bee009c20d800309aa0c0400a80d7218d009e20d800309aa0c0400a9161045e) (ReplayFast.packedGroup 6 0x394c2158c09262e1a440c48e9280770adc06b402d805a046ca29803a80c3017c757403b815a034401d8047005a003c030406384a616f42d68099273a00649324061888218d4ae6826d084e530401e864100f2196c067824701e604840928b97117e230441a884310b2200cae5925f187e30ec7548ea300160024030806309920c440b981c90436096c14c927a824b3aec6de8ede8243094c2de85ad273a499400c8099019503ce7558dbd1da9033e01e8edd1d6a3c6c78781c72bf20c446cd881713da0c6c09980cd019e060c1428ecc81a300b401e80d11e7d02b6023864100f2003c032403b807600b4023800f01e6190403c826d024202b41238125007a572c40088430052459c104821b19560a6c2c793b31d9504960148eb28243190403c8eab1e363c6412381470412163c65540f3805a011c007803d015a03461238a4d114a211c42040ad8c8201e40148f4c807700b4023808f03363cf2016c0470c8201e4016803b028602b400185f701ae00f421393170aa6156407f917b092e470a056c003008e00b401d80ad0c8201e40a1864100f218d48dd84450336573400c802b01a24ed42d987750eca581c092953a81a318d420d82d12682204442e826d007a349c694914d1f56048483a40ad8c8201e40a19438807700b402380030076109c01e9341262e20342ac880301fe02d48de824701e6572c2c782531f8d00ee056802d007a011c20d864100f2003c001863504da4d04408880d10ba200c0aa815905a20344123925f01e6572c005858f1f563e7c7b588c300763d72068c0032302457484380d1041200ec81c4159807a3f040ac91c482ab023c0cd827522fd02b6016804700064d0440688a1149a471419580d6805b011c3208079001e019401694532982196c056824702fa091c213803d181203cc348858f04a63f7a056c427007a19049a08c09262e20244068559102a200c34989191fb22904afc95cb29020a546658ccf048a0904a04402d801e190403c8065005a514c0a3858f005a514c13680ad048e03cea23944a8053051c0cd80210052133c22086352b9a106ca7e867b0f3617a407987750b7a1bb41f185130a6e4d920a3c19b0056008401484410c6a573420d86590eea1d9466680f3899e1b1c256936508e212241f140ad899e11040cd94c1083618d49a088091016205445f8fd90856017caea95fb014e154c0df854d041a19ec2a4932725e60ee455c8a5f0f923b02016c0ad04da459cab8880d1006204442394c1007a03cc123925f2b96002c7d8802d043a33cc7b140f3aae2204442e803d01e6514c84f8da91b4a0486104803b18dd03ce7d88ca91fd502b64b180d680cb110431a95cd2982106c047924315ca01bc18080b50bd24d1ca7e84d105d250fc1b985bd03de04b4a304047801e011c71c8047226a011c0328efc80d722f4194883a80cb011c001911f0072058c0238065015a44e4079820d00d618d401c8f930856444c89f84170ab61a441688b09031a41aa079c047226d02b6654911280d711049a394fd037e1e1c0358555097a03ca035c0b5007201ac9db93df012a42bc6dd900080d72b9489c880b117e51b489b844700de105c88e40658a3a028401c804700d602b489b84270aaa12f44b888bf117a230444f88151172200c1cc80651f26017c05795cb27da048433040ad808e01ac28e80a10072003c0568f93041a032c0a38c050361051e4058355117e51b4686412b80be00e423d93e5289502b60358447016a4d1c0f28095101622fca3690b480d702b489c4047801e011c0358e7680df110403740ad95ca035a035c0ad00d6091c0be8047025503ce213894b08a101ae056804700d603cc06b8ae5016a43ca079d1ef1952464206ad209245a4672037c301268e150ca7e4047828e011c056800f00de03cc73c815f085618d402180d5082e0b44708818d09862c245d186910e823a046118e2281ab035402186570d2205520afc55b041a3a020aac20d1cb5035621580d480df011c037800f1bd103ce2aa8192808f02b40218163028e091c056817d028e02b4037804303763dfc0798faf082e011c1878154808f105c2ad8809101a48ec401925f00120d3c0aa8fdf008e057a079cf7f1f5e010c04b8417048e2034407880b1006238c45f925f08a2002c1f280430c6a48cc2c7865904da1d0464b8ba31916065c07941bb828e258c0564147828e01bc056806b088206ec2ad80d707be32a42f1942323261e548cd41bb80d601bc05694531fb2064e021842b262d05c600780ca80df01bc0a3c555084e5894056406f828e01ac0568ae5016a01bc2ad90fb088e4412037c44129fa4d1c1b992430bd602d45728c93011e010c32080790c6a47dc03785430a7a0794177945727e6025440588bf08a20f945d190cf08ae51ac136932703722d345b38b5d06ba0dea0a3c0ad00d6003c0a380b51c4e4d1c22094fd016a023c0218635088e150c0f29457012a203440588a1117e298ca368e5a828f01ac05681710ab6051a0c0c18d09861c520a3c08f088218d492180b529fa4d1c2e7814721d2111c2a1945721a905c6056806b048e023c02184410c6a53f49a38171082e515c25d854304da459c0cb8ba328961d0400594b90cb105c605a82470bee003c1f192471725051e1238043149a16749e588a5114e51ac0058061108e))))) (q (q (q (ReplayFast.packedGroup 6 0x113c45f8859113e0e5c1cc84730b1e18bc6b58c372a5e3a8c18684bb033a0dbc47492dd03fe146c75080fd028904de344844f117e21649f4411b80ca09a477e4065839250e406181d10392046c0328e6d1f9a3e948f14065823607240e880651bce258c7e7406582360744105806508661e2434281368417000c8eb41d184d2046c89341c9a30a046e0e49439000609a4105800304d2030c08d414585362eba08dc5592b764664344811b02890726061800304d207440e4821704324a2c7488fed0fee484210cce3b228e3e543389138842f109c606420b9f62469c88b8201aae2204442e93e883a3030c0e881c91ca63ec48d287f7222d07462138559039258942ac81459f1a38cc01c8656826f18bc13f93e9122e19ca042d2e117c500f60618085070a00f4134800304da45840a281371e5e3ab479b8f31097a10dc10489f0826f55c440788e3026e39ac9ed8e6c826f000c09b81d1246e3f320e8c3eb03a104de09b91e083a348dc7e541cba8ce5142042c03d04d2000c10b403d810a17dc1348003007a072c0e880d71b9e23e445f88bd0402216492493e91d6107466c781d083970e140e586890852035c6e28f011dfe312c624803f08f231dc31589e484033acc0fcc05f00e1074606b8eb91bb231947a580271ea1072e06b8f04807b0054134800303a256ec136803d0d12115445f88c5117a238446488151172086c08d8f091e2e37247558c4f1e3231343a684bd00be1e2414a81db0fa21f4caf5852f039a072c25582fd0502237208dc455117e202cab8403da34e45548d18e591e3e446c3a68197007a4f3a082c05f04fe57aa042c7a904da09a4001810522c2021408d814500960e1410c8e6b1cda39cc59d8dcc828b38dc8958efb225200fc473411ba30e3c4c08d91890e9a12f40fc8144820b1ea41348201000607241368105043a012c10f8ba708aa22fc44f94130416375210fc04b1622035a10ec457117e22f440595ed1e0a3c049248efe820b1ea410095bb08aa22fc40588e1043655c40828f1b0fee372210dd10b222e44541f58ef8843308642ce8247193108668988efb0ce23e4210bce4f22223eb491b918c841744e406b81051e9a3d1c6308c5f004d080635181d10ab2156c7f0914107064822031ca7500c608043e687bb17d908060318a7517921ecc5e241f9807201147274049809231da0e8c55b0ab246720e4c6910d123d4c06b91aa826f4f6c8f2407f80fe04da014c029251a024416541c58f4a1e7c16986af0e35070e1f88c8e8377324c96941b1a0b62a3a0c4c093059105f6266845a819f1f14067407d8e0601f203ac43f00e9026e31e809a820f02440834173807231ba0b8c41b1105057e649896c82b30b842c34025879200920aac3cb0609051e8b3886922c105160cb8ba2828700ac116413f8d621af43bf413b843203ec22e4137978e2da419b8bb0824b3c9c06b918082433b640c38ec6809300fc02480451b7d046e8c38557231104565f18be10f5e2ef2079cb6916be0cb45aa40d18d7203445f287cb178103463e287c30f7a2efa067c7ad0f862f0a056cb59169e2d5c1988b50813713646bc40998e062dd2044d60d021d02167998115231501fe9cf8bad065a2ee2037c3730cf9019616c8f3280c729d49418bdf0f6a2ef2023c13f008e182c95140479706181c5c0400384d2000a018cf5501ae46b2016c7ab179e2fac30487bd179900a639e8322804f04ec09b4009a1d21554873400384de000c8938009000601fa004d4530011003e3d48570801300b413680310006458400494c1001e219401480270086011c1238de71c1e39b40c58bf0809b17a433b4027801e000c00494c122c200c40138063009a383a031d1610086062c04d8811108e4584104951b0436163c14d93b3207901360218f6d009a211c40295ca809b0824a8d821b0b1e0a6c9d98ffa808f39bc7e7908f23c6062c0e383612bf1009e43280090062000c8b094c1004e003c83b8fad0316088c40492f700524622018c009001e2194032402d80063cb2004c0031e5a000c00780091cd1002e02f80a28013009c00191d3005a46140188043012e203440188092476204442382472b96497c0428fcb00160024099821b052e09b48b08a6d05363db47af805924b500c6001802723a605c4016c00300621104a7e934706e606fc92185e9016a023c1238181005a461c20b806e80631104a7e934706e6490c2f480b5011e00c4016c2470086025c406880324be002c919858f005900c69a3806f03ca105c83b402d84da18d4ae6886522c23284863841728ae00c432c87690faa2c5c0dc813e804f000c00780271b9a3ccc025808910da3ab2013c027001e000c15b8e6e804f258c00180d7016a474c52688a71026009a001c003005a447c0168efd28a600b40078e39005a011c22086352b9a003c320807900ca44e401c93411012202c40a88bf009a00a4031855f2bf61a440c4913e80c744e432080791f2a2e5c7bb80631f350136026800f0c8201e403294c11f1a419cafc8029222d0136007864100f20194136913929824d04095880d10163d9c7c588a1117e062c2d2804d0b1e3e6c0a38b971f2900b60078003005a397404c802d02890266a2980ad0086011c016864100f2003c01d8029013209b4a608097101238446f492f70316206204ccdeb1d1a) (ReplayFast.packedGroup 6 0x96609792fa849b112c124c0031e8108de1e482368487316c79f8cb91e8908de2f185bb0c3504be05e8237025e3dfc215826b02ea0272097c12f046f43bc0edc44b000643b20d2cf8700063e220a4cfdd0896000c7ed412fa0c204bc2158f7e825f2194185814901fe04bc3a986290832097c87583c90c3e488c286858f0b6e11cc327890d11c6076c874900b06be43ba097c0ff0ea6097c85590eb025e0f24a79414984be03fc20c848121d50046261862f1ad62174008887881a7034c09ec0bd2191034e78a824d04b2034c7208e33032e32bc408885d027a396412493e91bc504f60cb8caf101e238c40893230086112c0018e570ea6069472982491bc6130400a8e5b1c9a18a4149934d1ca9034e12c824d01a6091409e82432ae104f67c6910b032e2b0a069c24d0896091411b9113027a46648cb80152ae2202c45f917b0292034a09ec25b027a4e4cab8425baae22044991825b04eb4dac8ca42599ca209341228259222648dc7d74259802a45ec122824d04da096212dc3e708560a4c7d9425984b2465c9a0880b117e05248cc80d3a336178c91580d284b34d0440588bf101a200c12c825b027b3ed409e91a884b723b48ca4259a23244e48298f8c84af1d0c152838b07121aaa126c2651e2a093472842538c4a1a0c99d424d848a09348a7819704864eda126c245049a09a400a919922f6178c8a791972682202c45f8256849b112c12c8003268220444059323117e094c2718365032e09348b54259a2aa065c12941d580721a0c9d681d484af05248cd922b01f2464a129d3b7101622fc01c844b04a646ac7d990cf22a6000c215805f235252440a480f9037e00c41ec91a484a74edc40588bf10224c8c1349197049b414c34690631f39092605a8e1c848b02d4864424390122054a0d8fae848310ac9b5423fa83654c4ab7423780064662117c1af099e4c742b2844525f21fea068c3cb00da4d0c0bb944501a108b640f91708457109c8fd4205884e0812111d0552142518c9084221aade3f7210fc42b084e3aca10ec0151f79086e2f089a884330b84a0f4217882a44b4b034211802a46e2105c0152381038e20b805128ea0f2c41689bb00da16f424d846701c610041df420588564e2a101d5b72add07fe9f6864e800f18a4003809683fb1c041e141d1880216049a140f9897a155406740858ade28d4042900724e61c5c07c41c996a620249ab41c5807e20ea0a6c271014d05168408b5322b104fe00a91be826f155487a41158d5a1aea003c00708f103f600a8f2481d7315c4e140e380da11ac2338681006903461f8882c819f065c933814c810b15bc3b987e680f34dbc9294065882a4fd415686430049018e3b993c700b61054156856f09a613449ce87e708ee084411c822c80bb00946ba84431869003e2138559007a1ea4001826d001e01740e8857500c62f8c3c4811500ca5514137877504d20aec0e440638f5200f4007805d0aea000c0e8826d0ab2018c34484270ab2019413780fc80cb1d042ac826904de0192031c0030f5200f40e88575019d017600785590f52000c02e80630f1215d4042406380ba003c13687a900060344970857500f2018c3ba87a90e3101e62ac864100f21ea4031813f0d661bf495f86df0d8e2eac5de8733176a0cb486140d18006003c02e85590f5215d4068405d801e000c3448691220500b62de8658801f09b42ac864100f200f420b87a9000604dc3c4868900ba51d42d981d117c600b400795450eea143c2848b8509e221146ba83a125220aec93c8bbb06662eba016c0030f5200f40e882690ae200b49da8bef0b6651d420b86fd255a54f45d78d7507422f2419d927880bb04dc3c4826d0ab2017203fc5bf15f10176344803d072a1ea4001808500ba4b84101820503fa2e1459e8b8d17920bec08b800f09c614245ed80eb119a0b0202ec0030d12021401e84170f5205140e2802d0f4a5084934879f1fde0b8c17082d30cb22c8c35f86af0e6e09a496e8585283e0ad405a820300fe146c248839f073a038c01a856d00ba44e40388fa2838b257c979820323410516001800f010b1ea404280d0826f09a409b80bd084e15640018f4308aa22fc40580972682010c0618e3e81a31ea408a81c501a104de348803d017a09b421385590c8201e420b87a9000600541348137028a51d42d9954503a203f40ff87410a1e14242788d752112457c81d91231e564dec16641ffa76a00b420384170dfa54f4101851a81fb09a406780fd0393018c3b2947b05a60c8c7a1954528ea005408c8e4b1cca38246ba81910a220a8a09bc69104da00f43d48003026e07442b881c883a349a497093b483931a4409b82690ab2033c3a080bd0ab201967a194750392392c7448e3f097a065c03241c9884e0462067c0cf17d22f020a2c00323fd04de05e855922ea3d4c905874d018612f40cb8ba300723a5a032c043174500f601e90e9007a43741378145026e00f43d480031dea1e242ba85590f5201920a2c03d026e000c344826f1de904de09b81c9026e05120e4c559007a109c22a88bf101655c413490a6828b1a2401e800321a504de2ac84272631046e1f28ba280cb2f8c970959b01a100f605a80bd00ca00f479640fda55a29d201ec065007a046c78a8f3d000609a47a187890d1215640258385174e09b420d81371d52)) (q (ReplayFast.packedGroup 6 0x2dec0a3408b9366078c0f284290cb612ec26f87a716fa199c335952e80530c8c39d802880ab02d40398c93011e138c02c805503720acc04583c90962242cb0885e7012a12b49a3832108da14e42a294af019a00d407982770b7604ea079c3a3074e0fdc30793c10e7e1f943c040cd80b20f2401785890b760aa40848a270c41025622580090ae62db2045c4e3016a015415981b900b201cc047865b012a4d1c0df8321011600d406680f31de60ddc83040f3811e01cc02c803509c60acc0dc8443192636e407d809d01e602b634390ea81170c8402c844300e6324c04784e3005e1734a4283c508da022c8b5810707360b2c2c5955505be02b401781e7295e054c1079464815b0b5410982a90159041e08591f51a962412045c41701ce36e40459554812b138c15981b900b2110c039808f0852196c22580090ae606b44d98035141a11441e288bf10164edc9a380d9169a0b841b985ef21822df427094570cce19ac23c8f4e80ab016405a865b09c601540c18095096203c47794095a692036c039810700b2110c2e69485078a400c1cd848d096a0b8c0f082f702f10156039810700aa0f2448596110bce16242a7848d165e12d416b81ba80ab02540398107085202d406d84e30012114445f880b276e082c03981070cb6110c21484e3016a002410781bb020e17341e280db05ae0b4c25a82690d7e1374aa880548417196c221842909c6002422888bf11c201cc649808f03aa3bcc20b810f08e6125424684fb28ce0d62087c059272e161403f8d4b021d075616b82d5195906b6271800900b2110c03985cd078a114480188bf08e6202c43493b71ddd01562e683c508a2128c45f88bd101622e49db85311e9d00460088055033f02f47bf412f9f063e14343808080ab00440358865025e09ac02a80bd0792143491185b70b1e190427181d5087e4a4c0cf9061035a171c3c1820a835b488c2d4850d083202340d682df2446163c830820b8d06138c65990231649067e1e492230b52143432084190cb6067ca64897483ab138c0048d76833f0f24911858f0832067c06d8d770c3e002444c843f051904be097801080ab02f4097805521d9070603890b0835b12340d6412f817a08fc87540118896032c097801103aa3abc3418149045202720a4c8170209049e24684d6802301ac00881491d5e0f2402f8f41022601c477e4011825e01ac4328011030202740cb93b7101622fcab78fd8822b48dc11f9138802306041e484e31fb635d46cc811308e604547c984292682202c45f8a7d1fbe3e847b08011132a3dbc7eb81d9024d060601c8429261505463438f3e825f01ac1d5812f02a205d675781638d0650a20a8c42926d61a0c31284290072025c99e878510222024405874f0e864c8c48a885d117e4c7c45184552b821034009838b0712097450088b5116609ec4a989010462176c33741499e7e08fc757412f84ca09b47ed811da46e44ea035c30900d5046e40e8fbc80d701ac07f8015017a3c92035d341002a202440a941b1f79015e02b806b0e2502560f2934680d7034c02b80b501f204bc03580b11dd501ae01c9347037e01cc91684e30292054404a906110122034261818d121e256c91d88032b7e0334874806b21d61a3494f8265204501ae01c818d0236023c08e806b21550476808910500b20474915415183ca43a20a4c03902c504be184805681f302d40ed40af848e44ea035c24724be38bc0c0405781a604bc12c814900ae363c7a1806b015e03e412091fe81f300e443285bb04160f241818265098203e40a881d9024e481a0a8c42b22da05d484d40f9a3f603e48b640af807201ac00a805f08562194120913d23fe47046ca95711012130440a920726aa029c0df80af024e426c0e080152382365490381272136130c89e957110120f246c9823729d5049e2b4843f0792136cad7854d095a1e449e086210436186a057d571101622fc4b891fa80d73d0c0358269240501ae901806b280e44f2035c4e3041647fc03584b11aea36642d983c9087e005c1df808397ea1882035d1fb23fe35d46cc8473132a4142007c44b22de003c8b3405784b2112c43280030106054402b813f050e02bc035828f2276017c09391f8815f112c00191fc80af05440418039002a017c215825910ca090405782812682202440a80a7037e0f6402b40af80be10ac1439139015e55c4404880b102a22fc05381bf07b225c48fb423795062aaca2541518106112c001801504b2090c0a891fd046e46fa0a8c44b000601ac2258003051e00e4215815123f10a3e225800308ca426401c805f08560634a48825f837e0f62035cd871b1601ac902424384b2020c01c805f0482097c11b82810486005413291bb01f20272140c039002a13048e1425f8072017c057824323ee155425e80cf04ca45a2121c42b012e202440a949507b102be01c84c1240101ae01c842b0ab61a44a3680af1af601aa041c12f049a0054432825f0502020c3d482431e49020e4328083050e03f2041cc5f18c244e40418f54850f11041e49293119d0a06a378efc84bf097c14042859e7a57e476c4281802a3cfc11b8f2484bf10ac12f82651e150526069812f02923f7400a88651d5e0a04141cfd91f7a320c467428197aa1a349b583e71f264cec1328fa084b74c8c94b8c228237156c3a4811b058d) (q (ReplayFast.packedGroup 6 0x1cc9a380590922400c54d80650789020e649844300e6023c02c8491276619442de85ad05d2037401a8083021d029e20a8c930886023c28f84cf2b1e007403880e70c6e54f49a38db90d3e06fc0f480a70f422e1c2a9811907ca10a4828895b1865029e26784ad0a720ba43ba851280bb023c649805d00e302d48764069803a02d47ff90ee80cb4ecc10c80d8804b10545eb82df0a25007605a8eea801f003c10e8015003a470400a802504d246fa012c015246e447a00ec01500e2005402f8f2b0d065092007c00f002221940348025003a3f547ee8065007210a47ed8c09262e03a40824065899e10fc1e49293027e3f6a00ec011001e0094034843f10ca019426780a7003a480c42281411b2a30d200ec05f087e133c06680ef085600e49a0855f262e20340748803003a497c8ff40efa42a4fdc8a440cd87924a4c09f9202814f133c21f80a7022a09a411f91fc814f0f248729293027e0472032c025019a47cc2158065047e47ba032c05b09620582012c06900ca01a443280250896032c215881d014e4dac8ff40a7899e10fc2b292f9082a017c215864107924d044048815014e06fc9a98549095a05041658735278218fc1d285e12ae9009601280699d5e01a40778eae827f10542588d75003254f4165413b83b24b72077c2891e8600be0fc8efc801f0044432800f01fa00bc10e801500e320748e0402f802a3ef4038802f01fd01c600a91c7239209a491b9120805f03f400a8211005e470410880ef027e09a4344805f022a00541be8071224903be10282ab08a900be2ac91bf01d2470a007c01110ca003c077802f00cb3ffc7ee402f81de00bc032881d23f5019618b8205103a04eca01868f0d1a47fc032920682770814a01868f240e15bc01c881903924d04090909a80cb15bc032410b9b06425a077ceaf00d301a43418f4280d350a47a1402f9e763f54012c81d23e5003e017800f004a01a2069c70303f9009613680251732480a012c26d082a1dcc2fd80ef004a0ab4876406984da47c2007c02f01a61054102800f00d245ac0778481275604647ed810b21da154c01c80fb033a041a085d3b72ae2064480e40efa3fa1a1c901406982a609a41028069020a00e400e9571101220344059317100622fc2a9810b022203bc090c19d01f5042e08a8bd2820b129434386911fe903be91d805f24be03bc47c822280d300e40749316803b2d2c89c400f9e82105408283c91b3212c46ba85b30902042c00e848f0912142428887650ede01a415d800f2522048409d81ca82430484151410582a23d0a069c20502c2105c0698481019b3f5406691f281a7041420b80d32682017c404880d102a200c520826902f21a1c1ad417984fe482a082cfe70d0e3f8a07dc80d1006202440a805f265a5202069c0d309023d2c3438f46805f00bc136820508a622f440a9203020a3f6a017c02f01f63d020b0d20f1e923f9401c930a81d3154c3b780e928663b6ca9e89f482a70f240a3cd750b66042c24784890eca2bac9e4861a822312440d593b32502006c9e185bd0b5a4e740118098805f00bc07dc2052805033691b9134805f3cec017844b0196033413480fb096235d42d9837d02160074247848902761d940e540fb840a03ec7a88eb303f23c02085c5b31aea0f249da81c3252654f2017d2fb1e76135420b819d0b8a037c066855311d2209c244876529ba12d4011802f021601a4088813b98ba156463341118912123c26a80912a7a1b1cac783b71309042ea62839d03f904261388294820f42647ed904f1b0647e207dced91e7e3bf49868eae81a73ac47a581f91dfd033622b88bd102a3abc0828f4280c301848a540799e820644827405597ae11dc24a80792aa900460088055011502763a78256812b0054732408b802a397202ac0d30022015405a8e2281073664221807304d2075202ac0810896032c43280550106025443280550116020c6e78e7f1bd239f404e80cd04ca38e2079c1611c210336ab880cd04b62042066c04309823a0204ece7d1cf2001eae088bf1016001a045c0830116025673f82871cfa1a3473d408b8106390c6e794171cf9020e22580031cfd015602a8081817a388a02acdcf00aa09b473e881d1bd1015e343805680ff38f4035c62f285d015e22a800d917a205413f800d10c5015602a80571b9e10a46ff93df1012384455a8e4280af01546e780571cfa105c03589750c4610a46ff804126f237a2035c41709c605f4214806b0d0e01fc7018e8d27be120440883ad10ba4fa46f5407f89c605f42aa84bd00fe38142438d7480ff26546488e7a80d739e42aa80812ba62c242398043108a37da02ac44b00aa032a02bc2531c85015602a8dcf04a620746f0405580aa39f46e78d9909c606242148e7b0d0e4fc202ace7d0332036c44b8d99003611cc6e78e7b1c8639e434381970101006e02c939723ea01fc088401181a6015c00880b101a6015c008806b10ca006c00880b5206e004405a826d21d9006e00d80b5013a094c775401b816a138c02a801b268e022c04a90ed0792020cb08408b837e138c0ca84290c5e022a04ad56f21d5022e45e93d920c1020e1e48d750b66020a00dc0b509c606540de844b268e07940f180090ae62d3404590ed0886324c04784e3082e00a40bf94570036038431c9467298a0ea423986f1124a) (ReplayFast.packedGroup 6 0x546e58de500d638d2007c00f00120202007c0090022112c4328e770036000c007809f004a52b414380b5268e373c01b8e7b0d1a06fc6fa8041012e302440483e5084e48ec97e82bf1c4d00de02d93c7192601cc0478441082a12449d9815f0b5e4e7411a94e3095e11bc09381ef044e0222012c44b1b9e027c00194ad10ca027c1438e7b17aa0c92007ce77004a373c6f482870896000c2158e7d001e010490e8e7a801f112c0018dff00d239f4215800f1cf500966f48e771b9e112c00180251bfe39f41438e7b0d1a01042af4025850e112c0018025006e01548298e7c80ab275c2e088bf117a015470b8e8f04ca2d4c8b540558b82018a01bc9d70b823a3470a82650392391a012c44b000639ec71c8bd51cf9006e004801b06f2388a00dc8650012004473b80251cfe373c00d80370856015403082692a12204442e93e91c7101860208e490abd01561e490e5028e01fa01bc42b1c0e18bc13f80371c0a1a1c9e64037896200dc90d40258012373c40e8e7e8037006c012805500c238aca4380831bb90186248843f1c5637a40478c931b71009600d93ab00aa370c714868d004a4ecc2c793ab1bd201940c18bd927e2109c7484025824e133c21f86412766163c9d5849100c2023c649958f0c463294012864b0aa649aa030cbd91bdd01561bc801b9c4601549d585c113ae006c030826d290e275c2e0842b0222154c98b8451008622f47188e0b16a638ea030ce9b1c2e3a3c72481c704fe02aa00dc9d703564ecc2488bff1bae09b42de85ad00364e745068c1c80ab10ac9d580611b9e0154034c1a301d5018e21580f280c310ac9d585c11b9e0156076800fa0a603cc45f400980120d44004800f00aa04f202ec9110151015602a80bd03b501564328055017a07d202ac0bd050e02c402a946f21d501564768f84801f00240588009001e067c02f80bd04de099c0e09106804702f4873400f817a43bc0b18f7e80130174122805d016a03fc007805d016a076c007805d268e324c916807310ca004401180b50892023c02a800900c2109c8fb868d17aa109c89b93c700c611b4524939c80c348b49b590ea80130024030868d1052115a030c0090072057406a4055992611240478055099e0184346936b00c700e404b934b10161d0445f8ad9010d01860478c9318324d1c0f281bf245a00e403083e520c2256c04b9011102220241a2885d247635f485f40618a76188c26784150072025c604931710221a3c2a993232402085c28a8059030a06d202ad34703ca06fc649922d011e00e403083e523de1a345ea9061215a256c04b900d1016049c45f81dd067a0152030d36b23dd0176030805d2191018602e801522f601747d78011001e008c02e91910896000c432919700c210ac13a406180c210ac01c9341101220549c0919307f6071c8cd90790ade0482030c03900c2018ca34881680c716ac2f184cf0aca110497c81df00ea10ac9c081bf106601dc9d7863d095a1bca030c42b0896000c9a08809102a4e040df8f7110664ebc31d84ad045e09da02ec023001e004402e80ff0022003c011805d002a00e42258003042201841f080631f863f145ea868d1f1e3e5c2c786292a25018e2258015000646fc215801526d646f2030c011001e008c02e80151f7a003c008802300ba084400a844b000621948df842b2682202440a9381037e00546aa80390abe4c5c34785532386226c9cc80fb23760a2c0d7814480bb112c065844b10ca0a1c001806100d23f6c2258003050e01748fe80710896000c6c68d8b1b0e4f1c21591fd082a00e49a0855f02e6202434880e5102a4814083938100c606fc053405d850e112c00191fd1fb6275c2258003085601c402e809922d6481403c835281334f1c26784410aca4be420a81af13b24c742448c190ece1fec9b7847700564caa038c05f0896000c057944a80d32194143806100d201c4120936b084e3f5a038c865050e0054038828300be10ac01c8d851b0218a4b15921b289605cc13e827905fe04d4922407190ca0054141842b2ae2202440a9381037e204442e8865050e18a410489cf2b4a0c3496e8d8502e6042c8fb4069882a110401c84cf0aca077c97c80690d1a01c49e38629012e4cf4408874126464c7441380870a26192c0d7928d081612242c7809b1b3e08ea038c68d17aa3e4c01c855e80d30a1c034805d1fb200e424e855e80d344e47ec9571101220540d4868f00d24802030c44b000601848f840698856097c9c04061807247bc346855f1fa9008e008800f1e2a007407e8eeb10ca3cec22580031e82008c034821f050e3cfc34684531182200c13280608047112c0018f4100d2087c1438441082a3cfc3468453117a230440a880300c24f1c038809109aa067405381d705b6008c070809929c5029e26a809108824b74ad9802901c20b94a714071850a3aba034c441082a133c4eb856525f201a40d7931d13b21ddc2448c19045e4dbc010802b0bd229242c6910d078101a612680690856127a034c2871e7e1a3422988bf11824c3c401806100ba3d146608f0a80bb4f1c02d84cf0aca110497c8287184606cc3b08ceb095a11dc11c81431ad9003e0078245001e466478a81811f5d003e0078309001e0044432883900d20174053801d00e202d4056822b023203a45e940ad885202b4a0140658886)))) (q (q (ReplayFast.packedGroup 6 0x3c0038ce501a643b40aa8da1082e038c6ce811f01ce41840c6934502022692010c0090176003c775401185aa048a007c0c30011001e00390f7000e002405d80111dda20747c040078012004400780210046338401291030d1a001a011cd8f040a00241e5806d004a3e2487f8cf52166155425e9571019e20241e793450046163cab8881110ba4c8c4048629041250acad294eb0c9e09f404e4025801202ec77a402180220084007800900da0f2c05d93451752008c2c78d76804701b41e58cdc801f43bc0078011004320747bf400f8012003c775401181660022003c00721fd003e1e5806d087e0efc2569343011a488c28686ed09364d141128102801b0034ae04009801e388c05e8011001e00241368022803b13540d1829e8037133c22283390ac606cc3ca84ad21be1f8a008c011001e388a008c00f0012006c008801d017a008c05a8269089613540ce85c5004a000c0108e39009603dc2ce831d1d3d00961ca80d7004d00866e9803b1c75007605e8011001e0024225801d1c1a459c01284270992000c725862f1176207c05a8de104fe51ca00ec00f0012373c24180b500a609a4225805301ae000c4c6801d1c7d004600d84cf0aca2064008819d03b204ec61480df01c24c9c1fa854d0a960ffc9734011817a0024008800f014a373a008c0bd0036003c00488650022375c05a8052802309a42258003016a008405a8011005e373c4c680d68023106c2b284cf016a06ac0b7948f263a1d94134844b00060044010cdc51bbe436c71f40118896000c0108c1700220252010c48b0836133c1ca843f25f20bb4363802b0596169c2c08021160900ae21f92f905961b1c01580f51aa21674682402f82d637040c38dbe803702f400d4025a13a371a00dc009001e006c011c0b500a6373a00dc0bd0012003c00d80b50896000c01180251ba2376415c8dd2804f00f46ed40258896000c10280d7004a009c74481971c95009e02282c2804b567400e880b1d1249dc7484023912e373c0be80228037003c004801b1c21008e4e3801d2635006e2258003003639fc05a8dcf003b080c06b401b9c2606340c78dc6801f006c058801b001e00240118025003a112c1ca803d089a112c00180b5004e10a421390fe804f02fc2a99318804b112c00180b504d23baca3f90ab2ae2202c45f90f111f243ba011c01b001202d40fd401b803609bc00d800904d6099c05e90ed052242ea00dc00f0012112c00d80230196112c0298003040a035c2fb924b004e041460640239d5e3bac011844b00063d0c134802e8047002401b801b043e008c07e85f7001e002401f8f411e8600c479e8c5918aa3d141978025089d00c62f1803f070a15bc3cb8031037e4e0440b8f3d113e08f41cb8399099211cc2c78ed911d218640ce8fb711aa145a018c5e30f2e15bc02f83851e7a18a454f8ed909aa06740bd92dd010a4efa011c1631e81006e00780090896006c02980d7004e032c20d844b0006133c2b289cb117e088200dceaf0036008c22582491e85008e00d8289005d006e22580cb0012006c316849e8037005400d80090c5a003c01f839510ca10ac4e98023042a01247a98c6118be318c09284450262114c34780310f2a308c0d9876b0ec212b4363936f009901260118009001e006c316864110ca01247a18347065d012610a8009007e10ac4e9805f002a006c316851f070a114c0e2824f118e55e445f88bd04660bfc40a824b2702212c08b8369107a5224a0481cf18a631940ab823d087e178c13281b102ce2eda011c009007e10ac4e9801b0c5a003c1ca80231ea6318462f89e1227204e41cc868f113a00c440a94d11135008e215862d0c822194011868f0092168c9318b71113a04cc40a9381037e05b40d7827680933c141a38f06804700fc21589d308a63f4446385a3189604c200dc0090c5a05d2007c00f0162006c0cf800e8037112c00d8003001e008c05e90ec80470024011801b001e0184133804900aa42ac215803f0b46279407f868f0bc648ac8784061817a003a02ac42b007e07da024c42b007e274c02a90af19b2335c0244055807e168c56790e8809304c44b840238046003a00dc00f033e003c05e90ef001e099c00780bd03f242aa007c0090896003c001801b0c5a03e4029401b803a3bac007800900363cec2258003070a3d0479e8eaf097a25c431488b1117900de7a0803f1e7e36cc757401b9e76003c004844b00063d0401b8eaf02ae119444b842b00360cbc23e8048806f0e147578ed90856130c1f794eb1e16227493182651df9009609c8130801f003c004802510721c4c214837108520e14ace89c71012202c45f845109ca516a012ceeb016a003e004800f004a3f74013c12b01ad00967a1800f8852002401f8385001e035cab78687117e31dc405959d004a13b4a2c402581ae08fc7ea400f801e002479d8eeb051210a47578efd029218bc01f889f072e315462c80271e7a017c1c28025040e57ea012c385117e0944a85801a801f0024007862d0039003e004862d1e860024316943b007e274c00782150c4a1a0c4a888c5122a4c7c01f8eaf18aa04c200dcec7112e3b62007c009001e18b47a18a23016a3b82007c0090c5a50ec7a1803f070a288c312868312a23bfc63b88bf261e21ec275864c8013003c0048e50801f0024007808a8023) (q (ReplayFast.packedGroup 6 0x1bc06b8819055e263413490aa808b00840228089011601b4047809521da18d40508ce71c4643a4873805f01464184048805100f643ac7d293212156065c13990ba812b008404780890116001404f801b1c4643a402f8094811f0224047402181120084045408f818e022a027caaf009d022e00180488113022c00a406d80da0324044408b8c82014a036c08b011e43b403690d6812b01a41c9881680db01b4864401b812210f400d841109aa18d4165408f8116190402990c8811300340018049007a0214052800880db000c21e863528f90016002808901024322002c08900060324805808900da000c04780c900c603140018635000a15ea036c06d0112000c064900a80db0224047806d010215ea036c06d011e017c0448003082610f431a801d018a567440488152476032404f81d300d24d6484a408f81120204045c0891dd60304001406d811202040364005812605c44e381b5000901b6711806d011302240458089219102360ff929e8117032401e40898116032404490ec81170124044c62d0029021605e800c810703247754053813e014a040c0c90005005e2f1801680ff257c938907280fb18a43a4868b2679018620a809111d2007431d806080b3016402a4073887a1e542b3807280f710f42f183cd077a19dc980853e80f300e43a981ff267501de5a99426803b024426a82ca8037006c00e40718372000c209863506ae1962037c413181501b60638002805b11a40164055800610f431a83d10b6622549da86210fb60152026c003087a18d402683bb112900b6492802d09350076208843d0039006e21e84d5241a006c038856125f1006e208843d012213540d180db1386329c42682db03e60c7c13182eb271201b40868cb50ad60d2a008c4450366226c09681eb00de004420583f7003501c62b08411087a024403840758b363b4a039c92f25fe101c457822d0a9901c619e806d89aa02449c48c6c80d71e542b387e280bb103c12a405980b22202002c4730a81000621b827f266e0014000805c80d310d40a640658316463a00bc3c7002d013e027942280a301449e2406380a20bc2030c48f2125015e20b816480ab01349da85c704da5042028c4130005013e21e8002802f10e41e08c8d002e2e92026c3d10b663462003c0072115012e0038d608093001c8ea403f800e474201ec007230900ee003903c806f001c8eb4035800e4762018c0071ab500be0038d5e8057001c8e94029800e46ca013c007224d00960038e688047001c7e44015802a007e00f802181823baa00fc0c9002b001c86e80bd0011003e00391ce801b001c86e40099e5a001e00480070166003c7bf4007801a09a4010800f000e112c006800321b643ba003c00f004210ac225800d0006001c869806b214d003600a80090166014c00480bb001a3d0200ac00d000e465a006c0210c5a003c006401182b21e5a006d0c9000f001c00781db001a009400480b3000e0044ac88e9880230024059821d001b008c132800d0042005401280090896001c001805100f600441e5806d2b2211049b291392686010c2f48589098202e41fc8035003e11bc32383cb2b22160c036802726c900360118265001e0094004844b000e000c00895910019009e49784b4804b008c13280210012030c34686292b1642aa011c023001200440618009000e564487540238d1a008c01094171031008e01180070022002403683cb2b2222240618027009e00948f740278012112c0038003002256440618023001b003487940238012004403683cb000e030c011804f1112439c012c06d07964d940948441268617a40698415297e102490c93c7105a053c03e9093251e0b4c983863d0f3600a42a685090e7d008e0108009000e56442258003001a1a34a0590ac800f001c00790ee800f0054012800700230d8c00440078012001c20a94bf137616b44169475018631041e5805100460044250812905aa17bc068401180da05dc1df941f08020042012c025237e009400480bb1e4a0024059811a804b00240598429000e1054a5f89bb0176163c0618025001a09940138f871de6251480940279dd62d948da4025801202cc2149471004a3e1c858806b1de50096004841528e226ec2c780b3004a46dc40e8f76804b1a0c312800928e210544dd858f01663a944838ee080475214a828680801b10544dd8c6b03a23042003c00f01fe00240598023040a003c003800d004a43d47c090f7285a00ba012c027001b008c00480b3001e001c2258031001a069488390ff285a1554015400d806200240598023040a003c0129475285a00ec01b800c807700246d0847328ea33941e5806d01a63e0c0978995031a194c7ac803d20c10036004942d001a00ea01ec1a110bd00ee03590ae804b00c400480b30046081400780071f0e43f409b802500ae4402012c00901663e1c6708024806f1a1c03591388063002405d8f430046002405d800f175202cc10280071de63bbc752947500ae3bc2015c1932165008e007802300120f2c036843f077e12b467280d30056105c0718d9d0282039a015c00f000e480c011c0090166003c2148023004e00ac7c0802f80d642b2015c023004e10a400480b3001e001ca168fe504ca18bc13f80f12b85009e0d380088047008c010402580d642c2011c009079601b421f83bf095a) (ReplayFast.packedGroup 5 0x12e0248003009648dc855404b8bee00fc0018921013e035c86440498006010c71140458006435a021c0c7007f000c0064031901a200c92f40038062000c064803580020122018c0c9005b00dc00ec0130115000e0648003006e00740648269246e009a015c413012210f400286350596015c0168d18805310f431a815a804310f431a82730e8a20249db81911031007e0098e7e803b030c0648024802b007c00a801301160014063840f087a027c010863504da007440c81d3055e00a49db88111012217440a923b0212019484a40299c7239e4708804300ed008600990ec803f004c00f808a802b004c04582690af9004e01480c900260054017802b1022211c01080311c45008600a8013005e00ac404881110ba001443282871c4600d486b86290412098401c805f102a0e1c21894e90fd253ac0df81690042418201ac013215500aeab89334805300bc00288650026005401380250c52010c9a0820900be2044404884710ba205403a826100560a1c0148387086253a43f494eb037e05a40108006806342ac03a90ea805f031c061800c8027004c064804e802700540098053009e0094007805f00724d04408880d10164c8c401804b007e00bc015804500fa1d046118034805f00c4017800510ca08542fb82870a1600a2025d341101a200c408885d2646202401c805f006200bc314800510ca23d401482870056011403c87430e9e0142009c053000a2194027805b002a032402580250c52017c9a0881110124c8c42e88152476004c01f84450aca275c2678061042e00ec00380c509120e349ac8067037e4bc43cd847703e1004e4548815004a017c0258005278e105421a82952bf206fc00392dd01221354ad9830d01c20984a718013005221dc29583ae80a7030c027c00d002a013c00280c7124218a46718ce721d6388c873805f00724d0403e881110122034878932310ba200c02280790e821d0c3a7805100d643a2028c8150072017c68b80a3052a004c1c58389039a0dac130404f802a003400280c710ca248421e862919d243ac711805f00724d044088809101a4c8c40a8803008a1d04027806921d2158421d84cf22e6021c1ce8528809f33a4432840f087a024402e84d5010e402c2b5850121e226b434582f31031011e002840f1d02305403983d2808b18a40464021841253ac3f483f32b49006e31a95cd00ad0016002803d01920014864400b9cf647dc84b800b23dd0016044808b01920224045806d0042024c0228005003618d42098063041a257402792f321d651ac2c78071008d013e20985e3009d006e0298020800b011401080890116001404f801b00a6))) (q (ReplayFast.packedGroup 4 0x27c031801703361584026801100324ccc00d8831008d006e00a800504d200bc005802d002e09b440c806301920abc21d83c7009a017c9db8809101a1fac40191bd24be447a00bc015005a001402c801704d200bc01680c91c46501c8554017829600b200ac0150059002e005882f0049002e18a800a802b0324877400b802e002c87780c9006d002e00580c90039002e00990ed0c6a0074002840f087a002c04882cb0976005402c805f000609a413688652156206400d86590e82007c406880f1006238c873819709fe11cc9cb925f2099007e64490e68017027c00e8005002a016401c800b03a607b413490ab048e09b44ae809303722cfa00bce23003e39f40408e7e800700a400b8003004200140728051000a004c8fe8d89050d005e001801321da0014010803f081e0f1c00b8c150bee01fc04980030066039403180c5036e2d0a00bc003007e010c0108005078e00cc21c929300260104072801721da044c8558e2310ca017c136802b1032002c01894ca806710ec00a4029800600a4855820121dd00a600190ef04d2000600090ec8043000c02290ef0006435c0248033007e004c8768021288200a2019c04500060394019804b009e004c8768051a1d6013402a404f80060114877404b800a434a022c003009643ac02486a10089) (q (ReplayFast.packedGroup 2 0x30400140018002020c001c085001200060178011004a00e4001803b0002001404f800b000e48dca0d8027102e202c187800f290e00f433880d680170044017800b000600ec44b800c8023004418a8004802300bc4174001800a00d40648001000b00b400a8013019243b40178015001600b400280c910ca) (ReplayFast.packedGroup 0 0x1800d016e0004001c0b50192000a000c0011efd000e01180018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37050 : (runProg 6 (evenMask 217) (s37050,get4 s37050 0) p37050).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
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
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h36 h38 h44 h72 h85 h86 h88 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u87 := (R u88 (R u86 (R u72 Z1230 72) 86) 88)
  have u84 := (R u88 (R u86 (R u72 Z1239 72) 86) 88)
  have u96 := (R u88 (R u86 (R u72 Z1241 72) 86) 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37050 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R Z7188 u16 16),(R u1 Z3 1)⟩,⟨Z816,(R (R Z4270 u84 84) u96 96),(R (R Z7829 u44 44) u108 108),Z816⟩,⟨(R u101 Z1897 101),Z5958,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2654,Z6758,Z2654,Z2654⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3591,(R (R Z7363 u44 44) u108 108),(R (R Z163 u8 8) u36 36)⟩,⟨Z1167,(R (R Z4514 u36 36) u96 96),Z1167,Z1167⟩,⟨(R Z2139 u44 44),(R (R Z6143 u44 44) u108 108),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2861,(R (R Z6868 u44 44) u108 108),Z2861,Z2861⟩⟩,⟨⟨Z498,Z3789,(R Z7483 u16 16),Z498⟩,⟨(R u27 Z1403 27),Z4674,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2356,Z6378,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6954,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z670,Z4100,Z7737,Z670⟩,⟨(R (R Z1632 u16 16) u24 24),Z5180,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u121 Z2516 121),(R (R Z6637 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3208,(R Z7076 u16 16),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3401,(R (R Z7241 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R Z908 u22 22),(R Z4376 u87 87),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1957,(R (R Z6001 u44 44) u108 108),Z1957,Z1957⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z6785 u16 16),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨Z317,Z3635,Z7393,Z317⟩,⟨Z1330,(R Z4548 u96 96),Z1330,Z1330⟩,⟨(R Z2169 u108 108),Z6201,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z2918 57),Z6884,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u27 Z531 27),Z3832,Z7534,(R u27 Z531 27)⟩,⟨(R Z1494 u85 85),(R Z4712 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2383,Z6521,Z2383,Z2383⟩,⟨Z3105,Z7000,Z3105,Z3105⟩⟩,⟨⟨Z703,(R Z4146 u96 96),Z7756,Z703⟩,⟨Z1759,(R (R Z5598 u36 36) u96 96),Z1759,Z1759⟩,⟨Z2559,Z6658,Z2559,Z2559⟩,⟨Z3259,(R (R Z7121 u44 44) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,Z7267,(R u1 Z40 1)⟩,⟨Z992,(R Z4426 u96 96),Z992,Z992⟩,⟨(R u101 Z1996 101),Z6038,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2753,Z6829,Z2753,Z2753⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3691,(R Z7441 u16 16),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u27 Z1365 27),Z4592,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2284 37),Z6261,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2941 121),Z6906,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3868,Z7552,(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1521 u22 22),(R Z5076 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2421,Z6554,Z2421,Z2421⟩,⟨Z3158,(R (R Z7019 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z735,(R Z4176 u120 120),(R (R Z7780 u44 44) u108 108),Z735⟩,⟨Z1814,(R Z5736 u96 96),Z1814,Z1814⟩,⟨Z2587,Z6715,Z2587,Z2587⟩,⟨Z3277,Z7140,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R (R (R Z7300 u16 16) u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z4476 u36 36),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u57 Z2074 57),Z6087,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2810,Z6851,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z450 65),Z3743,(R Z7463 u16 16),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z4632,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,(R Z6317 u16 16),Z2325,Z2325⟩,⟨(R u121 Z2974 121),(R Z6932 u16 16),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z628,Z3951,(R (R Z7705 u44 44) u108 108),Z628⟩,⟨(R u27 Z1560 27),Z5136,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2463,(R (R Z6604 u44 44) u108 108),Z2463,Z2463⟩,⟨Z3187,(R (R Z7046 u44 44) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z761,Z4222,Z7806,Z761⟩,⟨(R Z1869 u108 108),(R Z5848 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2623,Z6737,Z2623,Z2623⟩,⟨(R Z3313 u96 96),Z7158,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3372,(R Z7194 u16 16),(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4284 u84 84),Z7833,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1902 101),Z5965,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2662,Z6762,Z2662,Z2662⟩⟩,⟨⟨(R u72 Z185 72),Z3602,Z7368,(R u72 Z185 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4524 u96 96),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2148,Z6154,Z2148,Z2148⟩,⟨Z2867,Z6872,Z2867,Z2867⟩⟩,⟨⟨Z506,Z3811,(R Z7488 u16 16),Z506⟩,⟨(R u91 Z1430 91),Z4682,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2367,Z6394,Z2367,Z2367⟩,⟨Z3074,Z6982,Z3074,Z3074⟩⟩,⟨⟨Z678,Z4112,Z7743,Z678⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5256,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2529 121),(R (R Z6642 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3219,(R Z7080 u16 16),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3432,Z7248,(R u65 Z28 65)⟩,⟨(R u86 Z927 86),(R (R Z4384 u36 36) u87 87),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u37 Z1961 37),Z6006,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6789 u16 16),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3642,(R Z7403 u16 16),(R (R Z323 u5 5) u8 8)⟩,⟨Z1347,(R Z4560 u36 36),Z1347,Z1347⟩,⟨(R Z2193 u44 44),Z6210,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2928 57),Z6890,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u91 Z548 91),Z3839,Z7540,(R u91 Z548 91)⟩,⟨(R Z1499 u85 85),(R Z4720 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2392,Z6535,Z2392,Z2392⟩,⟨(R u57 Z3118 57),Z7006,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z709,Z4154,Z7763,Z709⟩,⟨Z1763,(R Z5615 u36 36),Z1763,Z1763⟩,⟨Z2570,Z6675,Z2570,Z2570⟩,⟨Z3264,Z7127,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,(R (R Z7272 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1009,Z4442,Z1009,Z1009⟩,⟨(R u101 Z2000 101),Z6045,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2764,Z6836,Z2764,Z2764⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z3706,(R (R (R Z7446 u16 16) u44 44) u108 108),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u27 Z1372 27),Z4600,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2291 37),Z6270,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2946,Z6911,Z2946,Z2946⟩⟩,⟨⟨Z603,Z3876,Z7564,Z603⟩,⟨(R u86 Z1531 86),(R Z5085 u84 84),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2430,Z6565,Z2430,Z2430⟩,⟨Z3172,Z7024,Z3172,Z3172⟩⟩,⟨⟨Z740,Z4184,Z7789,Z740⟩,⟨Z1847,(R (R Z5749 u96 96) u120 120),Z1847,Z1847⟩,⟨Z2591,Z6721,Z2591,Z2591⟩,⟨Z3281,(R (R Z7145 u44 44) u108 108),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,Z7312,(R u1 Z100 1)⟩,⟨(R u88 (R u86 Z1134 86) 88),Z4486,(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨(R u121 Z2096 121),Z6102,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2819,(R (R Z6856 u44 44) u108 108),Z2819,Z2819⟩⟩,⟨⟨Z471,Z3750,(R (R (R Z7469 u16 16) u44 44) u108 108),Z471⟩,⟨(R u91 Z1391 91),Z4644,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2333,(R (R (R Z6324 u16 16) u44 44) u108 108),Z2333,Z2333⟩,⟨(R u121 Z2978 121),(R Z6938 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z637,(R Z4058 u84 84),(R (R Z7714 u44 44) u108 108),Z637⟩,⟨(R u27 Z1570 27),(R (R Z5144 u96 96) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2471,Z6619,Z2471,Z2471⟩,⟨Z3195,Z7057,Z3195,Z3195⟩⟩,⟨⟨Z770,(R Z4238 u120 120),Z7814,Z770⟩,⟨(R u37 Z1882 37),Z5852,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2632,(R (R Z6741 u44 44) u108 108),Z2632,Z2632⟩,⟨Z3317,Z7162,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R Z7198 u16 16),(R u1 Z16 1)⟩,⟨(R u65 Z866 65),(R Z4296 u84 84),Z7844,(R u65 Z866 65)⟩,⟨(R u101 Z1933 101),Z5974,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2676,(R (R Z6772 u44 44) u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3615,Z7374,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4532 u96 96),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2161,Z6170,Z2161,Z2161⟩,⟨Z2876,Z6876,Z2876,Z2876⟩⟩,⟨⟨Z510,Z3817,Z7523,Z510⟩,⟨(R u21 Z1455 21),Z4690,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2374,Z6494,Z2374,Z2374⟩,⟨Z3089,Z6989,Z3089,Z3089⟩⟩,⟨⟨Z688,(R Z4126 u84 84),(R (R Z7748 u44 44) u108 108),Z688⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z5363 u36 36) u84 84) u96 96),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2547,(R (R Z6646 u44 44) u108 108),Z2547,Z2547⟩,⟨Z3240,Z7087,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,Z7253,(R u65 Z32 65)⟩,⟨(R u27 Z938 27),(R (R Z4408 u87 87) u120 120),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1971 37),Z6014,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6795,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3661,(R Z7408 u16 16),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1353,(R Z4568 u36 36),Z1353,Z1353⟩,⟨Z2214,Z6223,Z2214,Z2214⟩,⟨(R u121 Z2932 121),Z6895,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z560,Z3858,Z7544,Z560⟩,⟨Z1504,Z4728,Z1504,Z1504⟩,⟨Z2404,(R (R Z6541 u44 44) u108 108),Z2404,Z2404⟩,⟨(R u121 Z3137 121),Z7011,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z715,Z4162,Z7768,Z715⟩,⟨(R Z1788 u36 36),(R (R Z5659 u96 96) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2578,Z6694,Z2578,Z2578⟩,⟨Z3269,Z7132,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R (R Z7276 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R Z1014 u24 24),Z4452,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6064,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2784,(R (R Z6841 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u1 Z415 1),Z3713,(R Z7450 u16 16),(R u1 Z415 1)⟩,⟨(R u91 Z1378 91),Z4612,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),Z6282,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2950 57),(R Z6917 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z615 u108 108),Z3882,Z7691,(R Z615 u108 108)⟩,⟨(R u86 Z1543 86),(R Z5116 u96 96),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2434,(R (R Z6574 u44 44) u108 108),Z2434,Z2434⟩,⟨Z3176,Z7029,Z3176,Z3176⟩⟩,⟨⟨(R Z749 u16 16),(R Z4192 u84 84),(R (R Z7798 u44 44) u108 108),(R Z749 u16 16)⟩,⟨Z1856,(R (R Z5775 u36 36) u120 120),Z1856,Z1856⟩,⟨Z2597,Z6725,Z2597,Z2597⟩,⟨Z3285,Z7149,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3570,Z7347,(R u65 Z126 65)⟩,⟨(R u86 Z1138 86),(R Z4498 u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2112,Z6130,Z2112,Z2112⟩,⟨Z2829,Z6860,Z2829,Z2829⟩⟩,⟨⟨Z480,Z3762,(R (R (R Z7473 u16 16) u44 44) u108 108),Z480⟩,⟨(R u27 Z1395 27),(R Z4658 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2341,(R Z6337 u16 16),Z2341,Z2341⟩,⟨(R u121 Z2982 121),(R Z6942 u16 16),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4074,Z7719,(R Z643 u5 5)⟩,⟨(R u91 Z1592 91),(R Z5154 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2482 u108 108),(R (R Z6629 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3199,Z7062,Z3199,Z3199⟩⟩,⟨⟨Z774,Z4246,(R (R Z7820 u44 44) u108 108),Z774⟩,⟨(R u101 Z1889 101),Z5872,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2644,Z6747,Z2644,Z2644⟩,⟨Z3325,Z7168,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,Z7207,(R u65 Z20 65)⟩,⟨Z898,(R Z4306 u84 84),Z898,Z898⟩,⟨(R u101 Z1938 101),Z5994,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6779 u16 16),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3619,(R (R Z7380 u44 44) u108 108),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1318,(R (R Z4540 u96 96) u120 120),Z1318,Z1318⟩,⟨(R Z2165 u108 108),Z6189,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u57 Z2914 57),Z6880,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u27 Z520 27),Z3826,Z7528,(R u27 Z520 27)⟩,⟨(R u21 Z1467 21),Z4700,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2379,(R (R Z6506 u44 44) u108 108),Z2379,Z2379⟩,⟨(R Z3099 u108 108),Z6996,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z698,Z4138,(R (R Z7752 u44 44) u108 108),Z698⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5378 u36 36) u84 84) u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2553,(R (R Z6650 u44 44) u108 108),Z2553,Z2553⟩,⟨Z3247,Z7092,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3446,Z7261,(R u1 Z36 1)⟩,⟨(R u27 Z947 27),(R Z4418 u87 87),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1985 101),Z6022,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u101 Z2734 101),(R (R Z6799 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z390 72),Z3668,(R Z7435 u16 16),(R u72 Z390 72)⟩,⟨Z1357,(R Z4578 u36 36),Z1357,Z1357⟩,⟨(R Z2221 u108 108),Z6250,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2936 121),Z6899,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z586 u16 16),Z3862,(R (R Z7548 u44 44) u108 108),(R Z586 u16 16)⟩,⟨Z1512,(R Z4980 u96 96),Z1512,Z1512⟩,⟨Z2415,Z6546,Z2415,Z2415⟩,⟨(R u121 Z3144 121),Z7015,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z721,Z4168,(R (R Z7776 u44 44) u108 108),Z721⟩,⟨Z1799,(R Z5703 u120 120),Z1799,Z1799⟩,⟨Z2582,Z6698,Z2582,Z2582⟩,⟨Z3273,Z7136,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,Z7292,(R u65 Z70 65)⟩,⟨(R u21 Z1057 21),Z4468,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u72 Z2055 72),(R (R Z6075 u44 44) u108 108),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R Z2800 u120 120),Z6846,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3721,(R Z7455 u16 16),(R u65 Z434 65)⟩,⟨(R u91 Z1382 91),Z4622,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),(R Z6295 u16 16),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2954 57),(R (R Z6925 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z619,Z3886,(R (R Z7698 u44 44) u108 108),Z619⟩,⟨(R Z1549 u96 96),(R Z5127 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨Z2443,Z6590,Z2443,Z2443⟩,⟨Z3181,(R Z7038 u16 16),Z3181,Z3181⟩⟩,⟨⟨Z754,(R Z4210 u96 96),(R (R Z7802 u44 44) u108 108),Z754⟩,⟨(R Z1865 u108 108),(R (R Z5783 u36 36) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2616,Z6729,Z2616,Z2616⟩,⟨Z3296,(R (R Z7154 u44 44) u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z139,Z3577,(R (R Z7355 u44 44) u108 108),Z139⟩,⟨(R u21 Z1160 21),Z4506,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2126,Z6139,Z2126,Z2126⟩,⟨(R (R Z2854 u87 87) u120 120),(R (R Z6864 u44 44) u108 108),(R (R Z2854 u87 87) u120 120),(R (R Z2854 u87 87) u120 120)⟩⟩,⟨⟨Z489,Z3780,(R Z7478 u16 16),Z489⟩,⟨(R u27 Z1399 27),Z4666,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2350 u38 38),Z6371,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6949,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z665,(R Z4084 u36 36),Z7733,Z665⟩,⟨(R Z1628 u24 24),Z5175,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u57 Z2490 57),(R (R Z6633 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3204,(R Z7071 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u72 Z808 72),(R (R Z4260 u84 84) u87 87),(R (R Z7824 u44 44) u108 108),(R u72 Z808 72)⟩,⟨(R u101 Z1893 101),(R (R Z5926 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2648,Z6753,Z2648,Z2648⟩,⟨Z3337,Z7178,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,(R Z7191 u16 16),(R u1 Z5 1)⟩,⟨(R u72 Z818 72),(R (R Z4272 u84 84) u96 96),(R (R Z7830 u44 44) u108 108),(R u72 Z818 72)⟩,⟨(R u101 Z1898 101),Z5961,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2656,Z6759,Z2656,Z2656⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3595,Z7364,(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1173 u24 24),(R (R Z4515 u36 36) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2140 u44 44),(R (R Z6144 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2862,Z6869,Z2862,Z2862⟩⟩,⟨⟨Z500,Z3792,(R Z7484 u16 16),Z500⟩,⟨(R u27 Z1404 27),Z4676,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2361,Z6382,Z2361,Z2361⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6956,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z671,Z4104,Z7740,Z671⟩,⟨Z1659,(R Z5187 u120 120),Z1659,Z1659⟩,⟨(R u121 Z2519 121),(R (R Z6638 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3209,(R Z7077 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3403,Z7242,(R u65 Z25 65)⟩,⟨(R Z909 u22 22),(R (R Z4378 u87 87) u96 96),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1958,(R (R Z6002 u44 44) u108 108),Z1958,Z1958⟩,⟨Z2700,(R (R (R Z6786 u16 16) u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z320,Z3637,Z7394,Z320⟩,⟨Z1331,(R Z4550 u96 96),Z1331,Z1331⟩,⟨Z2170,(R (R Z6205 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u57 Z2921 57),Z6885,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u91 Z541 91),Z3833,Z7537,(R u91 Z541 91)⟩,⟨(R Z1495 u85 85),(R Z4714 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2386,Z6523,Z2386,Z2386⟩,⟨(R u57 Z3106 57),Z7001,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z704,(R Z4148 u96 96),Z7757,Z704⟩,⟨Z1760,(R Z5599 u96 96),Z1760,Z1760⟩,⟨Z2560,Z6659,Z2560,Z2560⟩,⟨Z3260,Z7124,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,Z7268,(R u1 Z41 1)⟩,⟨Z999,(R Z4428 u96 96),Z999,Z999⟩,⟨(R u101 Z1997 101),(R Z6041 u16 16),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2754,(R (R Z6832 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z3692,(R Z7442 u16 16),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u27 Z1367 27),Z4594,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u37 Z2285 37),(R (R Z6265 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2942 121),Z6907,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3873,Z7555,(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1524 u22 22),(R (R Z5078 u36 36) u84 84),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2424,Z6556,Z2424,Z2424⟩,⟨Z3166,(R (R Z7020 u44 44) u108 108),Z3166,Z3166⟩⟩,⟨⟨Z737,Z4178,(R (R Z7781 u44 44) u108 108),Z737⟩,⟨Z1815,(R Z5737 u96 96),Z1815,Z1815⟩,⟨Z2588,(R Z6716 u16 16),Z2588,Z2588⟩,⟨Z3278,Z7141,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3539,(R Z7301 u16 16),(R u1 Z91 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4478,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u57 Z2083 57),Z6088,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2811,Z6853,Z2811,Z2811⟩⟩,⟨⟨Z455,Z3746,(R Z7464 u16 16),Z455⟩,⟨(R u91 Z1388 91),(R Z4636 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,(R (R (R Z6321 u16 16) u44 44) u108 108),Z2329,Z2329⟩,⟨(R u121 Z2975 121),(R Z6935 u16 16),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z630,Z4050,Z7709,Z630⟩,⟨(R u27 Z1564 27),(R (R Z5138 u36 36) u96 96),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2464,Z6615,Z2464,Z2464⟩,⟨Z3188,Z7048,Z3188,Z3188⟩⟩,⟨⟨Z764,Z4226,Z7808,Z764⟩,⟨(R Z1870 u108 108),(R Z5849 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2626,Z6738,Z2626,Z2626⟩,⟨(R (R Z3314 u96 96) u120 120),Z7159,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3373,(R (R (R Z7195 u16 16) u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4288 u84 84),Z7838,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1903 101),Z5966,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2665,Z6765,Z2665,Z2665⟩⟩,⟨⟨(R Z191 u84 84),Z3603,(R (R Z7370 u44 44) u108 108),(R Z191 u84 84)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4526 u96 96),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2150,Z6158,Z2150,Z2150⟩,⟨Z2870,Z6873,Z2870,Z2870⟩⟩,⟨⟨Z507,Z3813,Z7512,Z507⟩,⟨(R (R Z1446 u84 84) u96 96),Z4684,(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2368,Z6398,Z2368,Z2368⟩,⟨(R Z3075 u44 44),(R (R Z6985 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z679,Z4116,Z7744,Z679⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5261 u96 96),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2532 121),(R (R Z6643 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3233,Z7084,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3433,Z7249,(R u65 Z29 65)⟩,⟨Z929,(R Z4398 u87 87),Z929,Z929⟩,⟨(R u37 Z1962 37),Z6009,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u37 Z2712 37),(R Z6790 u16 16),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3644,(R (R (R Z7404 u16 16) u44 44) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨Z1350,(R Z4562 u36 36),Z1350,Z1350⟩,⟨(R Z2194 u44 44),Z6218,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2929 57),Z6891,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z554 91),Z3840,Z7541,(R u91 Z554 91)⟩,⟨Z1500,Z4722,Z1500,Z1500⟩,⟨Z2395,Z6536,Z2395,Z2395⟩,⟨(R u57 Z3124 57),Z7007,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z710,Z4156,Z7764,Z710⟩,⟨Z1765,(R Z5634 u120 120),Z1765,Z1765⟩,⟨Z2571,Z6677,Z2571,Z2571⟩,⟨Z3265,Z7128,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3508,(R (R Z7273 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R Z1011 u24 24),Z4444,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z2011,Z6047,Z2011,Z2011⟩,⟨(R (R Z2776 u22 22) u38 38),Z6837,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z401 72),Z3707,(R Z7447 u16 16),(R u72 Z401 72)⟩,⟨(R u27 Z1374 27),Z4604,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2294 37),Z6277,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2947 57),Z6912,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z605,Z3879,Z7566,Z605⟩,⟨Z1533,(R (R Z5105 u36 36) u87 87),Z1533,Z1533⟩,⟨Z2431,Z6566,Z2431,Z2431⟩,⟨Z3173,Z7025,Z3173,Z3173⟩⟩,⟨⟨Z742,Z4186,Z7792,Z742⟩,⟨Z1848,(R Z5750 u96 96),Z1848,Z1848⟩,⟨Z2592,Z6722,Z2592,Z2592⟩,⟨Z3282,Z7146,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,(R (R Z7313 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R u88 (R u86 Z1135 86) 88),Z4488,(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨(R u121 Z2100 121),Z6106,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2821,Z6857,Z2821,Z2821⟩⟩,⟨⟨Z472,Z3756,(R (R (R Z7470 u16 16) u44 44) u108 108),Z472⟩,⟨(R u91 Z1392 91),Z4650,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2335,(R Z6325 u16 16),Z2335,Z2335⟩,⟨(R u121 Z2979 121),(R (R (R Z6939 u16 16) u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4060 u84 84),(R (R Z7715 u44 44) u108 108),(R Z639 u5 5)⟩,⟨(R u27 Z1571 27),(R Z5146 u96 96),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2475,Z6622,Z2475,Z2475⟩,⟨Z3196,Z7059,Z3196,Z3196⟩⟩,⟨⟨Z771,(R Z4240 u120 120),Z7817,Z771⟩,⟨(R u37 Z1883 37),(R Z5869 u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2639,Z6743,Z2639,Z2639⟩,⟨Z3319,Z7163,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R Z7199 u16 16),(R u1 Z17 1)⟩,⟨(R Z878 u85 85),(R (R Z4298 u84 84) u120 120),Z7845,(R Z878 u85 85)⟩,⟨(R u101 Z1934 101),Z5985,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2681,Z6773,Z2681,Z2681⟩⟩,⟨⟨Z247,Z3616,(R (R Z7377 u44 44) u108 108),Z247⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4534 u96 96),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2162,(R Z6173 u16 16),Z2162,Z2162⟩,⟨(R Z2881 u24 24),Z6877,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z511,Z3823,(R (R Z7524 u44 44) u108 108),Z511⟩,⟨(R u21 Z1456 21),Z4692,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2376,Z6495,Z2376,Z2376⟩,⟨Z3091,Z6993,Z3091,Z3091⟩⟩,⟨⟨Z689,(R Z4128 u84 84),(R (R Z7749 u44 44) u108 108),Z689⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5375 u36 36) u84 84),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2548,(R (R Z6647 u44 44) u108 108),Z2548,Z2548⟩,⟨Z3241,(R (R Z7088 u44 44) u108 108),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3441,Z7254,(R u65 Z33 65)⟩,⟨(R u27 Z941 27),(R Z4412 u87 87),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1972 37),Z6016,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6796,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3663,(R Z7409 u16 16),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1354,(R Z4572 u36 36),Z1354,Z1354⟩,⟨(R Z2217 u108 108),Z6224,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2933 121),Z6896,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z565,Z3859,Z7545,Z565⟩,⟨Z1506,Z4730,Z1506,Z1506⟩,⟨Z2406,(R (R Z6542 u44 44) u108 108),Z2406,Z2406⟩,⟨(R u121 Z3138 121),Z7012,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z716,Z4163,(R (R Z7769 u44 44) u108 108),Z716⟩,⟨(R Z1789 u36 36),(R (R Z5668 u36 36) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2579,Z6695,Z2579,Z2579⟩,⟨Z3270,Z7133,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3514,Z7279,(R u65 Z66 65)⟩,⟨(R Z1015 u24 24),(R Z4456 u120 120),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6067,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨(R u86 Z2788 86),Z6843,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z417 1),Z3715,(R Z7451 u16 16),(R u1 Z417 1)⟩,⟨(R u91 Z1379 91),Z4614,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),Z6286,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2951 57),Z6921,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z616 u108 108),Z3883,Z7693,(R Z616 u108 108)⟩,⟨(R u86 Z1544 86),Z5120,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2435,(R (R Z6575 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3178,Z7032,Z3178,Z3178⟩⟩,⟨⟨Z751,(R Z4198 u87 87),(R (R Z7799 u44 44) u108 108),Z751⟩,⟨Z1857,(R Z5776 u36 36),Z1857,Z1857⟩,⟨Z2600,Z6726,Z2600,Z2600⟩,⟨Z3288,Z7151,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3572,Z7350,(R u65 Z127 65)⟩,⟨(R u86 Z1139 86),(R Z4500 u120 120),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2117,Z6134,Z2117,Z2117⟩,⟨Z2830,Z6861,Z2830,Z2830⟩⟩,⟨⟨Z484,Z3763,(R Z7475 u16 16),Z484⟩,⟨(R u27 Z1396 27),(R Z4660 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2342,(R Z6339 u16 16),Z2342,Z2342⟩,⟨Z2998,(R Z6943 u16 16),Z2998,Z2998⟩⟩,⟨⟨(R Z644 u5 5),Z4076,Z7724,(R Z644 u5 5)⟩,⟨(R u91 Z1598 91),Z5158,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2483 u108 108),(R (R Z6630 u44 44) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3200,Z7063,Z3200,Z3200⟩⟩,⟨⟨Z775,Z4248,(R (R Z7821 u44 44) u108 108),Z775⟩,⟨(R u101 Z1890 101),Z5874,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2645,Z6748,Z2645,Z2645⟩,⟨Z3326,Z7169,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R (R Z7208 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R Z904 u22 22),(R Z4308 u84 84),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1939 101),Z5997,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z6782 u16 16),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3620,(R (R Z7381 u44 44) u108 108),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1324,(R Z4542 u96 96),Z1324,Z1324⟩,⟨(R Z2166 u108 108),Z6190,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2915 57),Z6881,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z522 27),Z3828,Z7529,(R u27 Z522 27)⟩,⟨Z1470,Z4704,Z1470,Z1470⟩,⟨Z2380,(R (R Z6507 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3100,Z6997,Z3100,Z3100⟩⟩,⟨⟨Z700,Z4140,(R (R Z7753 u44 44) u108 108),Z700⟩,⟨Z1749,(R (R Z5379 u36 36) u84 84),Z1749,Z1749⟩,⟨Z2554,(R (R Z6651 u44 44) u108 108),Z2554,Z2554⟩,⟨Z3251,Z7094,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3447,Z7263,(R u1 Z37 1)⟩,⟨(R u27 Z954 27),(R Z4420 u87 87),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1986 101),Z6029,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u101 Z2738 101),Z6801,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3670,(R (R (R Z7437 u16 16) u44 44) u108 108),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1358,(R Z4580 u36 36),Z1358,Z1358⟩,⟨Z2276,Z6254,Z2276,Z2276⟩,⟨(R u121 Z2937 121),Z6900,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3863,(R (R Z7549 u44 44) u108 108),(R (R Z587 u16 16) u44 44)⟩,⟨Z1513,(R Z5003 u96 96),Z1513,Z1513⟩,⟨Z2416,Z6548,Z2416,Z2416⟩,⟨(R u121 Z3149 121),(R (R Z7016 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z722,Z4170,(R (R Z7777 u44 44) u108 108),Z722⟩,⟨Z1811,(R Z5704 u120 120),Z1811,Z1811⟩,⟨Z2583,Z6699,Z2583,Z2583⟩,⟨Z3274,Z7137,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R Z7296 u16 16),(R u65 Z71 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4470 u96 96),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R Z2058 u120 120),(R (R Z6076 u44 44) u108 108),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨Z2806,Z6847,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3722,(R Z7458 u16 16),(R u65 Z437 65)⟩,⟨(R u91 Z1383 91),Z4624,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),(R Z6296 u16 16),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2955 57),Z6926,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z621,Z3891,Z7699,Z621⟩,⟨(R u27 Z1554 27),(R Z5128 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2449,(R (R Z6601 u44 44) u108 108),Z2449,Z2449⟩,⟨Z3182,Z7042,Z3182,Z3182⟩⟩,⟨⟨Z757,(R Z4212 u96 96),Z7803,Z757⟩,⟨(R Z1866 u108 108),(R Z5813 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2618,Z6730,Z2618,Z2618⟩,⟨Z3302,(R (R Z7155 u44 44) u108 108),Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z141,Z3578,Z7356,Z141⟩,⟨(R u21 Z1161 21),Z4508,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2134,Z6140,Z2134,Z2134⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R Z6865 u44 44) u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z495,Z3784,(R Z7479 u16 16),Z495⟩,⟨(R u27 Z1400 27),Z4668,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2351 u38 38),(R (R Z6373 u44 44) u108 108),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6951,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z666,Z4088,(R (R Z7734 u44 44) u108 108),Z666⟩,⟨(R Z1629 u16 16),Z5176,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u57 Z2493 57),(R (R Z6634 u44 44) u108 108),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3205,(R Z7072 u16 16),Z3205,Z3205⟩⟩,⟨⟨Z810,(R Z4264 u84 84),(R (R Z7825 u44 44) u108 108),Z810⟩,⟨(R u101 Z1894 101),(R (R Z5927 u44 44) u108 108),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2649,Z6754,Z2649,Z2649⟩,⟨Z3339,Z7180,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,(R Z7192 u16 16),(R u1 Z6 1)⟩,⟨(R u72 Z821 72),(R (R Z4276 u36 36) u84 84),(R (R Z7831 u44 44) u108 108),(R u72 Z821 72)⟩,⟨(R u101 Z1899 101),Z5962,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2658,Z6760,Z2658,Z2658⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3596,Z7365,(R (R Z166 u8 8) u36 36)⟩,⟨Z1254,(R (R Z4516 u36 36) u96 96),Z1254,Z1254⟩,⟨(R Z2141 u44 44),Z6146,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2864,Z6870,Z2864,Z2864⟩⟩,⟨⟨Z501,Z3799,(R Z7485 u16 16),Z501⟩,⟨(R u91 Z1423 91),(R Z4678 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2365,Z6386,Z2365,Z2365⟩,⟨Z3052,Z6957,Z3052,Z3052⟩⟩,⟨⟨Z676,(R Z4106 u120 120),(R (R Z7741 u44 44) u108 108),Z676⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5189 u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2523 121),(R (R Z6639 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3210,(R Z7078 u16 16),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3415,Z7244,(R u65 Z26 65)⟩,⟨(R u86 Z916 86),(R (R Z4380 u87 87) u96 96),(R u86 Z916 86),(R u86 Z916 86)⟩,⟨(R u37 Z1959 37),(R (R Z6004 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2703 37),(R Z6787 u16 16),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3639,(R Z7400 u16 16),(R (R Z321 u5 5) u8 8)⟩,⟨Z1344,(R Z4552 u96 96),Z1344,Z1344⟩,⟨Z2181,(R (R Z6206 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u57 Z2924 57),(R Z6886 u16 16),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z544 91),Z3835,Z7538,(R u91 Z544 91)⟩,⟨Z1496,(R Z4715 u120 120),Z1496,Z1496⟩,⟨Z2388,Z6528,Z2388,Z2388⟩,⟨(R u57 Z3110 57),(R (R Z7002 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z706,(R Z4150 u36 36),Z7759,Z706⟩,⟨Z1761,(R Z5605 u96 96),Z1761,Z1761⟩,⟨Z2563,Z6673,Z2563,Z2563⟩,⟨Z3262,Z7125,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,Z7269,(R u1 Z42 1)⟩,⟨Z1003,(R Z4432 u36 36),Z1003,Z1003⟩,⟨(R u101 Z1998 101),(R Z6043 u16 16),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2755,Z6833,Z2755,Z2755⟩⟩,⟨⟨(R u72 Z397 72),Z3694,(R Z7444 u16 16),(R u72 Z397 72)⟩,⟨(R u27 Z1368 27),Z4596,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2287 37),(R (R Z6267 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2944 121),Z6909,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z592,Z3874,Z7558,Z592⟩,⟨(R Z1525 u22 22),(R Z5082 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2427,Z6562,Z2427,Z2427⟩,⟨Z3167,(R (R Z7021 u44 44) u108 108),Z3167,Z3167⟩⟩,⟨⟨Z738,Z4180,Z7787,Z738⟩,⟨Z1817,(R (R Z5747 u96 96) u120 120),Z1817,Z1817⟩,⟨Z2589,Z6717,Z2589,Z2589⟩,⟨Z3279,Z7142,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R Z7303 u16 16),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1132 86) 88),Z4480,(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨Z2086,Z6095,Z2086,Z2086⟩,⟨Z2813,Z6854,Z2813,Z2813⟩⟩,⟨⟨Z459,Z3747,(R Z7465 u16 16),Z459⟩,⟨(R u91 Z1389 91),Z4638,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2330,(R (R (R Z6322 u16 16) u44 44) u108 108),Z2330,Z2330⟩,⟨(R u121 Z2976 121),(R Z6936 u16 16),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z631,Z4052,(R (R Z7712 u44 44) u108 108),Z631⟩,⟨(R u27 Z1565 27),(R Z5139 u96 96),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2465,Z6617,Z2465,Z2465⟩,⟨Z3192,Z7049,Z3192,Z3192⟩⟩,⟨⟨Z765,Z4230,Z7810,Z765⟩,⟨(R u37 Z1879 37),Z5850,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2627,Z6739,Z2627,Z2627⟩,⟨(R (R Z3315 u96 96) u120 120),Z7160,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R Z7196 u16 16),(R u1 Z11 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4290 u84 84),Z7839,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1904 101),(R Z5969 u16 16),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2671 u36 36),Z6768,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3613,Z7372,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4528 u96 96),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2152,Z6162,Z2152,Z2152⟩,⟨Z2871,Z6874,Z2871,Z2871⟩⟩,⟨⟨Z508,Z3814,(R (R Z7515 u44 44) u108 108),Z508⟩,⟨Z1447,Z4686,Z1447,Z1447⟩,⟨Z2369,Z6399,Z2369,Z2369⟩,⟨(R Z3076 u44 44),Z6986,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z680,Z4122,Z7746,Z680⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5309 u120 120),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2537,(R (R Z6644 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3234,Z7085,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,(R (R Z7250 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R Z933 u84 84),(R Z4400 u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u37 Z1969 37),Z6010,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u37 Z2714 37),(R Z6791 u16 16),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z352 u87 87),Z3645,(R Z7405 u16 16),(R Z352 u87 87)⟩,⟨Z1351,(R Z4564 u36 36),Z1351,Z1351⟩,⟨Z2207,Z6221,Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z6893,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3841,Z7542,(R u91 Z557 91)⟩,⟨Z1501,Z4724,Z1501,Z1501⟩,⟨Z2401,Z6538,Z2401,Z2401⟩,⟨(R u121 Z3132 121),(R (R Z7009 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z712,Z4158,Z7765,Z712⟩,⟨(R Z1786 u36 36),(R Z5648 u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2573,Z6678,Z2573,Z2573⟩,⟨Z3266,Z7129,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3509,(R (R Z7274 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R Z1012 u24 24),Z4446,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨Z2019,Z6061,Z2019,Z2019⟩,⟨(R (R Z2777 u22 22) u38 38),Z6839,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z406,Z3708,(R Z7448 u16 16),Z406⟩,⟨(R u27 Z1376 27),(R Z4608 u120 120),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u37 Z2296 37),Z6278,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2948 57),Z6913,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z613 u108 108),Z3880,Z7688,(R Z613 u108 108)⟩,⟨(R u86 Z1534 86),(R Z5108 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2432,Z6567,Z2432,Z2432⟩,⟨Z3174,Z7027,Z3174,Z3174⟩⟩,⟨⟨Z744,Z4188,Z7794,Z744⟩,⟨Z1850,(R Z5751 u96 96),Z1850,Z1850⟩,⟨Z2593,Z6723,Z2593,Z2593⟩,⟨Z3283,Z7147,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3568,Z7343,(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1136 86) 88),Z4490,(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨(R u121 Z2102 121),Z6114,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2824,Z6858,Z2824,Z2824⟩⟩,⟨⟨Z475,Z3757,(R (R (R Z7471 u16 16) u44 44) u108 108),Z475⟩,⟨(R u91 Z1393 91),Z4652,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,(R Z6328 u16 16),Z2336,Z2336⟩,⟨(R u121 Z2980 121),(R Z6940 u16 16),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4066 u87 87),(R (R Z7716 u44 44) u108 108),(R Z640 u5 5)⟩,⟨(R u27 Z1572 27),(R Z5150 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2476,Z6625,Z2476,Z2476⟩,⟨Z3197,Z7060,Z3197,Z3197⟩⟩,⟨⟨Z772,Z4242,(R (R Z7818 u44 44) u108 108),Z772⟩,⟨(R u37 Z1885 37),(R Z5870 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2641,Z6745,Z2641,Z2641⟩,⟨Z3321,Z7165,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,Z7204,(R (R u1 Z18 1) u5 5)⟩,⟨Z883,(R (R Z4300 u84 84) u120 120),Z7849,Z883⟩,⟨(R u101 Z1936 101),Z5986,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2687,Z6775,Z2687,Z2687⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3617,(R (R Z7378 u44 44) u108 108),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4536 u96 96),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2163,(R Z6176 u16 16),Z2163,Z2163⟩,⟨(R Z2882 u24 24),Z6878,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u27 Z515 27),Z3824,Z7525,(R u27 Z515 27)⟩,⟨Z1457,(R Z4696 u120 120),Z1457,Z1457⟩,⟨Z2377,Z6496,Z2377,Z2377⟩,⟨Z3093,(R (R Z6994 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z690,(R Z4134 u87 87),(R (R Z7750 u44 44) u108 108),Z690⟩,⟨Z1712,(R (R Z5376 u36 36) u84 84),Z1712,Z1712⟩,⟨Z2551,(R (R Z6648 u44 44) u108 108),Z2551,Z2551⟩,⟨Z3245,Z7090,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3443,Z7255,(R u65 Z34 65)⟩,⟨(R u27 Z944 27),(R Z4414 u87 87),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u37 Z1973 37),Z6018,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u101 Z2729 101),Z6797,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z3665,(R Z7410 u16 16),(R u88 (R u72 Z387 72) 88)⟩,⟨Z1355,(R (R Z4574 u36 36) u120 120),Z1355,Z1355⟩,⟨(R Z2219 u108 108),(R Z6233 u16 16),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2934 121),Z6897,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z567,Z3860,(R (R Z7546 u44 44) u108 108),Z567⟩,⟨Z1507,Z4732,Z1507,Z1507⟩,⟨Z2411,(R (R Z6543 u44 44) u108 108),Z2411,Z2411⟩,⟨(R u121 Z3142 121),Z7013,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z718,Z4164,Z7771,Z718⟩,⟨Z1791,(R Z5689 u120 120),Z1791,Z1791⟩,⟨Z2580,Z6696,Z2580,Z2580⟩,⟨Z3271,Z7134,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3515,Z7288,(R u65 Z68 65)⟩,⟨(R u21 Z1053 21),Z4460,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6073 u44 44) u108 108),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u86 Z2797 86),Z6844,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u1 Z424 1),Z3716,(R Z7452 u16 16),(R u1 Z424 1)⟩,⟨(R u91 Z1380 91),Z4616,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),Z6288,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2952 57),Z6922,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z617 u108 108),Z3884,Z7695,(R Z617 u108 108)⟩,⟨Z1545,(R Z5123 u120 120),Z1545,Z1545⟩,⟨Z2437,(R (R Z6576 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3179,Z7033,Z3179,Z3179⟩⟩,⟨⟨Z752,Z4204,(R (R Z7800 u44 44) u108 108),Z752⟩,⟨Z1860,(R (R Z5779 u36 36) u120 120),Z1860,Z1860⟩,⟨Z2606,Z6727,Z2606,Z2606⟩,⟨Z3291,(R (R Z7152 u44 44) u108 108),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3574,Z7353,(R u65 Z129 65)⟩,⟨(R u86 Z1141 86),Z4502,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2122,Z6137,Z2122,Z2122⟩,⟨Z2849,Z6862,Z2849,Z2849⟩⟩,⟨⟨Z485,Z3764,(R Z7476 u16 16),Z485⟩,⟨(R u27 Z1397 27),Z4662,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2345,(R Z6343 u16 16),Z2345,Z2345⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6944 u16 16),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z647,(R Z4078 u96 96),Z7728,Z647⟩,⟨Z1610,Z5165,Z1610,Z1610⟩,⟨(R Z2486 u108 108),(R (R Z6631 u44 44) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3201,Z7067,Z3201,Z3201⟩⟩,⟨⟨Z776,Z4250,(R (R Z7822 u44 44) u108 108),Z776⟩,⟨(R u101 Z1891 101),Z5875,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2646,(R Z6749 u16 16),Z2646,Z2646⟩,⟨Z3327,Z7172,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,Z7212,(R u65 Z22 65)⟩,⟨(R Z906 u22 22),(R Z4372 u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1940 101),Z5998,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2697 u84 84),(R Z6783 u16 16),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z3632,(R (R Z7382 u44 44) u108 108),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1325,(R Z4544 u96 96),Z1325,Z1325⟩,⟨(R Z2167 u108 108),Z6194,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u57 Z2916 57),Z6882,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z524 27),Z3829,Z7530,(R u27 Z524 27)⟩,⟨Z1476,Z4708,Z1476,Z1476⟩,⟨Z2381,(R (R Z6508 u44 44) u108 108),Z2381,Z2381⟩,⟨(R Z3101 u108 108),Z6998,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z701,Z4142,Z7754,Z701⟩,⟨Z1752,(R (R (R Z5547 u36 36) u87 87) u120 120),Z1752,Z1752⟩,⟨Z2557,Z6654,Z2557,Z2557⟩,⟨Z3257,Z7118,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R (R Z7265 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R u91 Z977 91),Z4422,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1987 101),Z6030,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u101 Z2740 101),Z6803,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z3689,(R Z7438 u16 16),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u27 Z1363 27),(R Z4584 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2278 37),Z6256,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2939 121),Z6901,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3864,(R (R Z7550 u44 44) u108 108),(R (R Z588 u16 16) u44 44)⟩,⟨Z1516,(R Z5053 u120 120),Z1516,Z1516⟩,⟨Z2418,Z6550,Z2418,Z2418⟩,⟨(R u121 Z3150 121),(R (R Z7017 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z723,Z4172,(R (R Z7778 u44 44) u108 108),Z723⟩,⟨Z1812,(R (R Z5734 u96 96) u120 120),Z1812,Z1812⟩,⟨Z2584,Z6702,Z2584,Z2584⟩,⟨Z3275,(R (R Z7138 u44 44) u108 108),Z3275,Z3275⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R Z7297 u16 16),Z88⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4472 u96 96),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2064,Z6084,Z2064,Z2064⟩,⟨Z2807,(R (R Z6849 u44 44) u108 108),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z441 65),Z3724,(R (R (R Z7461 u16 16) u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u91 Z1384 91),Z4626,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),(R Z6305 u16 16),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2956 57),Z6928,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z622,Z3903,Z7701,Z622⟩,⟨(R u27 Z1558 27),Z5131,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6602 u44 44) u108 108),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3184,Z7044,Z3184,Z3184⟩⟩,⟨⟨Z759,(R Z4216 u36 36),Z7804,Z759⟩,⟨Z1867,Z5829,Z1867,Z1867⟩,⟨Z2619,(R Z6733 u16 16),Z2619,Z2619⟩,⟨(R Z3311 u120 120),(R (R Z7156 u44 44) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨Z149,Z3579,Z7357,Z149⟩,⟨(R u21 Z1162 21),Z4510,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2135,(R (R Z6141 u44 44) u108 108),Z2135,Z2135⟩,⟨(R (R Z2856 u87 87) u120 120),(R (R Z6866 u44 44) u108 108),(R (R Z2856 u87 87) u120 120),(R (R Z2856 u87 87) u120 120)⟩⟩,⟨⟨Z496,Z3786,(R Z7480 u16 16),Z496⟩,⟨(R u27 Z1401 27),Z4670,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),(R (R Z6374 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6952 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z668,Z4094,Z7735,Z668⟩,⟨(R (R Z1630 u16 16) u24 24),Z5177,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u57 Z2497 57),(R (R Z6635 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3206,(R Z7074 u16 16),Z3206,Z3206⟩⟩,⟨⟨(R u72 Z812 72),(R Z4266 u84 84),(R (R Z7827 u44 44) u108 108),(R u72 Z812 72)⟩,⟨(R u101 Z1895 101),Z5954,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2651,Z6756,Z2651,Z2651⟩,⟨Z3341,(R (R Z7181 u44 44) u108 108),Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,(R Z7193 u16 16),(R u1 Z7 1)⟩,⟨(R Z826 u96 96),(R Z4280 u84 84),(R (R Z7832 u44 44) u108 108),(R Z826 u96 96)⟩,⟨(R u101 Z1901 101),Z5964,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2660,Z6761,Z2660,Z2660⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3598,Z7366,(R (R Z167 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4520 u96 96),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2143 u44 44),Z6150,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2865,Z6871,Z2865,Z2865⟩⟩,⟨⟨Z504,Z3810,(R Z7486 u16 16),Z504⟩,⟨(R u91 Z1424 91),(R Z4680 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2366,Z6390,Z2366,Z2366⟩,⟨(R Z3073 u44 44),Z6958,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z677,(R Z4108 u120 120),Z7742,Z677⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5240,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2525 121),(R (R Z6641 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3211,(R Z7079 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,Z7246,(R u65 Z27 65)⟩,⟨Z918,(R (R Z4382 u36 36) u87 87),Z918,Z918⟩,⟨(R u37 Z1960 37),Z6005,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u37 Z2706 37),(R Z6788 u16 16),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3641,(R Z7401 u16 16),(R (R Z322 u5 5) u8 8)⟩,⟨Z1345,(R Z4556 u36 36),Z1345,Z1345⟩,⟨Z2188,(R (R Z6207 u44 44) u108 108),Z2188,Z2188⟩,⟨(R u57 Z2926 57),Z6887,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z546 91),Z3837,(R (R Z7539 u44 44) u108 108),(R u91 Z546 91)⟩,⟨(R Z1498 u85 85),(R Z4716 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2389,Z6533,Z2389,Z2389⟩,⟨(R u57 Z3112 57),Z7005,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z707,(R Z4152 u36 36),Z7761,Z707⟩,⟨Z1762,(R (R Z5613 u36 36) u120 120),Z1762,Z1762⟩,⟨Z2568,Z6674,Z2568,Z2568⟩,⟨Z3263,Z7126,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z7270,(R u1 Z43 1)⟩,⟨Z1005,Z4436,Z1005,Z1005⟩,⟨(R u101 Z1999 101),(R Z6044 u16 16),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2758,Z6835,Z2758,Z2758⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3696,(R Z7445 u16 16),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u27 Z1371 27),Z4598,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2290 37),(R (R Z6268 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2945 121),(R (R Z6910 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z602,Z3875,Z7559,Z602⟩,⟨(R Z1526 u22 22),(R (R Z5084 u84 84) u120 120),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2429,Z6564,Z2429,Z2429⟩,⟨Z3170,Z7023,Z3170,Z3170⟩⟩,⟨⟨Z739,Z4182,Z7788,Z739⟩,⟨Z1845,(R (R Z5748 u96 96) u120 120),Z1845,Z1845⟩,⟨Z2590,Z6720,Z2590,Z2590⟩,⟨Z3280,Z7144,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,Z7310,(R u1 Z99 1)⟩,⟨(R u88 (R u86 Z1133 86) 88),Z4484,(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨(R u121 Z2093 121),Z6100,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2815,Z6855,Z2815,Z2815⟩⟩,⟨⟨Z463,Z3749,(R (R (R Z7468 u16 16) u44 44) u108 108),Z463⟩,⟨(R u91 Z1390 91),Z4640,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2332,(R (R (R Z6323 u16 16) u44 44) u108 108),Z2332,Z2332⟩,⟨(R u121 Z2977 121),(R Z6937 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z634,Z4054,(R (R Z7713 u44 44) u108 108),Z634⟩,⟨(R u27 Z1566 27),(R Z5141 u96 96),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2469,Z6618,Z2469,Z2469⟩,⟨Z3194,Z7054,Z3194,Z3194⟩⟩,⟨⟨Z768,Z4232,Z7813,Z768⟩,⟨(R u37 Z1880 37),Z5851,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2630,Z6740,Z2630,Z2630⟩,⟨(R (R Z3316 u96 96) u120 120),Z7161,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R Z7197 u16 16),(R u1 Z15 1)⟩,⟨(R u65 Z859 65),(R Z4292 u84 84),Z7840,(R u65 Z859 65)⟩,⟨(R u101 Z1932 101),Z5973,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2675,Z6771,Z2675,Z2675⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3614,Z7373,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4530 u96 96),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2160,Z6166,Z2160,Z2160⟩,⟨Z2873,Z6875,Z2873,Z2873⟩⟩,⟨⟨Z509,Z3816,Z7522,Z509⟩,⟨(R u21 Z1449 21),Z4688,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2371,Z6493,Z2371,Z2371⟩,⟨(R Z3077 u44 44),Z6988,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z681,Z4124,Z7747,Z681⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5341 u84 84) u96 96),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2541,(R (R Z6645 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3239,Z7086,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3436,Z7251,(R u65 Z31 65)⟩,⟨Z936,(R Z4404 u87 87),Z936,Z936⟩,⟨(R u37 Z1970 37),Z6012,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6792 u16 16),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u72 Z381 72),Z3651,(R Z7406 u16 16),(R u72 Z381 72)⟩,⟨Z1352,(R Z4566 u36 36),Z1352,Z1352⟩,⟨Z2211,Z6222,Z2211,Z2211⟩,⟨(R u121 Z2931 121),(R (R Z6894 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z558 91),Z3854,Z7543,(R u91 Z558 91)⟩,⟨Z1503,Z4726,Z1503,Z1503⟩,⟨Z2403,Z6540,Z2403,Z2403⟩,⟨(R u121 Z3136 121),Z7010,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z713,Z4160,Z7766,Z713⟩,⟨(R Z1787 u36 36),(R Z5649 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2577,Z6690,Z2577,Z2577⟩,⟨Z3268,(R (R Z7130 u44 44) u108 108),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,(R (R Z7275 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1013,Z4448,Z1013,Z1013⟩,⟨(R (R Z2032 u36 36) u38 38),Z6063,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6840,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3710,(R Z7449 u16 16),(R u1 Z411 1)⟩,⟨(R u27 Z1377 27),Z4610,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),Z6279,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2949 57),Z6914,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z614 u108 108),Z3881,(R (R Z7690 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R u86 Z1535 86),Z5115,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2433,(R (R Z6573 u44 44) u108 108),Z2433,Z2433⟩,⟨Z3175,Z7028,Z3175,Z3175⟩⟩,⟨⟨(R Z747 u16 16),(R Z4190 u84 84),(R (R Z7797 u44 44) u108 108),(R Z747 u16 16)⟩,⟨Z1854,(R Z5752 u96 96),Z1854,Z1854⟩,⟨Z2594,(R (R Z6724 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3284,Z7148,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3569,(R (R Z7346 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u88 (R u86 Z1137 86) 88),Z4496,(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨(R u121 Z2106 121),Z6126,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2827,Z6859,Z2827,Z2827⟩⟩,⟨⟨Z478,Z3760,(R (R (R Z7472 u16 16) u44 44) u108 108),Z478⟩,⟨Z1394,Z4656,Z1394,Z1394⟩,⟨Z2339,(R Z6336 u16 16),Z2339,Z2339⟩,⟨(R u121 Z2981 121),(R Z6941 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4072,(R (R Z7717 u44 44) u108 108),(R Z642 u5 5)⟩,⟨(R u91 Z1591 91),(R (R Z5153 u36 36) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2477,Z6627,Z2477,Z2477⟩,⟨Z3198,(R (R Z7061 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z773,Z4244,(R (R Z7819 u44 44) u108 108),Z773⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5871 u120 120),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2642,Z6746,Z2642,Z2642⟩,⟨Z3322,Z7167,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3384,Z7205,(R u65 Z19 65)⟩,⟨Z887,(R Z4304 u84 84),Z7851,Z887⟩,⟨(R u101 Z1937 101),Z5993,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2694 u120 120),Z6776,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3618,(R (R Z7379 u44 44) u108 108),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1307,(R (R Z4538 u96 96) u120 120),Z1307,Z1307⟩,⟨(R Z2164 u108 108),Z6177,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2884 u24 24),Z6879,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u27 Z518 27),Z3825,Z7526,(R u27 Z518 27)⟩,⟨(R u21 Z1461 21),Z4698,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2378,(R (R Z6505 u44 44) u108 108),Z2378,Z2378⟩,⟨Z3096,Z6995,Z3096,Z3096⟩⟩,⟨⟨Z691,(R Z4136 u87 87),(R (R Z7751 u44 44) u108 108),Z691⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5377 u36 36) u84 84),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2552,(R (R Z6649 u44 44) u108 108),Z2552,Z2552⟩,⟨Z3246,Z7091,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z35,Z3445,(R (R Z7258 u44 44) u108 108),Z35⟩,⟨(R u27 Z945 27),(R Z4416 u87 87),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1974 37),Z6020,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u101 Z2732 101),Z6798,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3666,(R Z7434 u16 16),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1356,(R (R Z4576 u36 36) u120 120),Z1356,Z1356⟩,⟨(R Z2220 u108 108),Z6238,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2935 121),Z6898,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z579,Z3861,(R (R Z7547 u44 44) u108 108),Z579⟩,⟨Z1510,(R Z4910 u96 96),Z1510,Z1510⟩,⟨Z2414,(R (R Z6544 u44 44) u108 108),Z2414,Z2414⟩,⟨(R u121 Z3143 121),Z7014,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z719,Z4166,Z7774,Z719⟩,⟨Z1797,(R Z5698 u120 120),Z1797,Z1797⟩,⟨Z2581,Z6697,Z2581,Z2581⟩,⟨Z3272,Z7135,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,Z7290,(R u65 Z69 65)⟩,⟨(R u21 Z1055 21),Z4464,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z6074 u44 44) u108 108),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R u86 Z2799 86),Z6845,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z429,Z3719,(R (R (R Z7454 u16 16) u44 44) u108 108),Z429⟩,⟨(R u91 Z1381 91),Z4620,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),(R Z6293 u16 16),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2953 57),Z6924,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z618,Z3885,Z7696,Z618⟩,⟨(R u86 Z1546 86),Z5125,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2438,Z6589,Z2438,Z2438⟩,⟨Z3180,Z7034,Z3180,Z3180⟩⟩,⟨⟨Z753,Z4206,(R (R Z7801 u44 44) u108 108),Z753⟩,⟨Z1863,(R Z5780 u36 36),Z1863,Z1863⟩,⟨Z2613,Z6728,Z2613,Z2613⟩,⟨Z3293,(R (R Z7153 u44 44) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z7354,(R u65 Z130 65)⟩,⟨(R u86 (R Z1146 u85 85) 86),Z4504,(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨Z2124,Z6138,Z2124,Z2124⟩,⟨(R Z2853 u120 120),(R (R Z6863 u44 44) u108 108),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z486,Z3776,(R Z7477 u16 16),Z486⟩,⟨(R u27 Z1398 27),Z4664,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2348,Z6365,Z2348,Z2348⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6945 u16 16),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z660,(R Z4080 u96 96),Z7730,Z660⟩,⟨(R (R Z1627 u16 16) u24 24),Z5172,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R Z2487 u108 108),(R (R Z6632 u44 44) u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3203,(R Z7068 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R u72 Z805 72),Z4252,(R (R Z7823 u44 44) u108 108),(R u72 Z805 72)⟩,⟨(R u101 Z1892 101),Z5887,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2647,Z6750,Z2647,Z2647⟩,⟨Z3331,Z7177,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,Z7238,(R u65 Z23 65)⟩,⟨Z907,(R Z4374 u87 87),Z907,Z907⟩,⟨(R u101 Z1941 101),Z5999,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z6784 u16 16),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨Z300,Z3633,Z7388,Z300⟩,⟨Z1329,(R Z4546 u96 96),Z1329,Z1329⟩,⟨Z2168,Z6196,Z2168,Z2168⟩,⟨(R u57 Z2917 57),Z6883,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z528 27),Z3830,(R (R Z7532 u44 44) u108 108),(R u27 Z528 27)⟩,⟨Z1483,(R Z4710 u120 120),Z1483,Z1483⟩,⟨Z2382,Z6518,Z2382,Z2382⟩,⟨(R Z3102 u108 108),Z6999,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z702,Z4144,Z7755,Z702⟩,⟨Z1758,(R Z5594 u120 120),Z1758,Z1758⟩,⟨Z2558,Z6657,Z2558,Z2558⟩,⟨Z3258,Z7119,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z7266,(R u1 Z39 1)⟩,⟨(R (R Z985 u84 84) u87 87),Z4424,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u101 Z1995 101),Z6031,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2748 u85 85),Z6804,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u72 Z394 72),Z3690,(R Z7440 u16 16),(R u72 Z394 72)⟩,⟨(R u27 Z1364 27),(R Z4588 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2281 37),Z6257,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2940 121),(R Z6902 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z589 u44 44),Z3866,(R (R Z7551 u44 44) u108 108),(R Z589 u44 44)⟩,⟨Z1519,(R Z5057 u84 84),Z1519,Z1519⟩,⟨Z2420,Z6552,Z2420,Z2420⟩,⟨Z3155,(R (R Z7018 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z724,(R Z4174 u120 120),(R (R Z7779 u44 44) u108 108),Z724⟩,⟨Z1813,(R Z5735 u96 96),Z1813,Z1813⟩,⟨Z2586,Z6714,Z2586,Z2586⟩,⟨Z3276,Z7139,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R Z7299 u16 16),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4474 u36 36),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u57 Z2067 57),Z6085,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2808,Z6850,Z2808,Z2808⟩⟩,⟨⟨(R u65 Z443 65),Z3742,(R Z7462 u16 16),(R u65 Z443 65)⟩,⟨(R u91 Z1385 91),Z4628,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),(R Z6308 u16 16),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2973 121),Z6931,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z624,(R Z3931 u96 96),Z7703,Z624⟩,⟨(R u27 Z1559 27),(R Z5134 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6603 u44 44) u108 108),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3186,Z7045,Z3186,Z3186⟩⟩,⟨⟨Z760,Z4220,Z7805,Z760⟩,⟨(R Z1868 u108 108),(R Z5847 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2621,Z6734,Z2621,Z2621⟩,⟨(R (R Z3312 u96 96) u120 120),(R (R Z7157 u44 44) u108 108),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3589,Z7358,(R Z162 u8 8)⟩,⟨(R u21 Z1164 21),Z4512,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2138 u44 44),(R (R Z6142 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z2857 u87 87) u120 120),(R (R Z6867 u44 44) u108 108),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨Z497,Z3787,(R Z7481 u16 16),Z497⟩,⟨(R u27 Z1402 27),Z4672,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2354 u38 38),(R (R Z6375 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6953,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z669,Z4098,Z7736,Z669⟩,⟨(R (R Z1631 u16 16) u24 24),(R Z5179 u120 120),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u57 Z2499 57),(R (R Z6636 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3207,(R (R (R Z7075 u16 16) u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u72 Z814 72),(R Z4268 u84 84),(R (R Z7828 u44 44) u108 108),(R u72 Z814 72)⟩,⟨(R u101 Z1896 101),Z5956,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2652,(R (R Z6757 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3351,Z7182,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37050 ok37050)
