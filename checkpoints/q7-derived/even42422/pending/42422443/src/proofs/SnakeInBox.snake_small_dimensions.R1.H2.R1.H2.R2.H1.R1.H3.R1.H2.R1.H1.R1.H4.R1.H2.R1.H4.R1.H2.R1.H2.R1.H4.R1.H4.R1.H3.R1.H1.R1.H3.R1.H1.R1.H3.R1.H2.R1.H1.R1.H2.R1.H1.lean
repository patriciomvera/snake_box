import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s34686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457381) (lf 108862657576996) (lf 57349)) (node (lf 8412526040113757855906) (lf 139647305891952) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9298023808194401697964) (lf 9298194935630231552044) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 131407344877742) (lf 74772696612872) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11342651529) (lf 1116976279800709144) (lf 8781695110963702595632) (lf 11342651529)) (node (lf 59926403964941) (lf 9298113859841822457880) (lf 59926403964941) (lf 59926403964941)) (node (lf 15570878600) (lf 1035933474928508992) (lf 15570878600) (lf 15570878600)) (node (lf 2023639) (lf 9395585036) (lf 2023639) (lf 2023639))) (node (node (lf 6641530511650192507012) (lf 878300894658461736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 9297969746852769595420) (lf 106114751783085) (lf 106114751783085)) (node (lf 1126021967331868826) (lf 1112518859728715788) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445881521099733975230) (lf 78071231496206) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103914386137229) (lf 1144021519816441908) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416622745) (lf 1134993975838375966) (lf 12416622745) (lf 12416622745)) (node (lf 9076870067985174806694) (lf 16577511494) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375401) (lf 1153002877057957908) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1204363) (lf 3375473) (lf 8781713118765142343716) (lf 1204363)) (node (lf 15503581351) (lf 9297861658262689251352) (lf 15503581351) (lf 15503581351)) (node (lf 12953575599) (lf 7896071253637961613364) (lf 12953575599) (lf 12953575599)) (node (lf 1007733) (lf 9445624753240890982408) (lf 1007733) (lf 1007733))) (node (node (lf 94568470126730) (lf 837755301926486044) (lf 127556637229126) (lf 94568470126730)) (node (lf 130304007577741) (lf 1143997876692451352) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 9298276022413756923988) (lf 6375989319) (lf 6375989319)) (node (lf 8523849851) (lf 8560136003903971360780) (lf 8523849851) (lf 8523849851))) (node (node (lf 14429708439) (lf 783720902490964012) (lf 14429708439) (lf 14429708439)) (node (lf 93091568025198314593337380) (lf 9371900838335818137628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1144036915530088606) (lf 891811142442729492) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 17249067261) (lf 9445624756539425865742) (lf 17249067261) (lf 17249067261))) (node (node (lf 105014032031887) (lf 954870336271843392) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126004373065261234) (lf 8412553059507934543912) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 128108608659625) (lf 1062971569863491678) (lf 128108608659625) (lf 128108608659625)) (node (lf 3375413) (lf 9445471640749164757018) (lf 3375413) (lf 3375413)))) (node (node (node (lf 303109) (lf 3539321) (lf 13288128554) (lf 303109)) (node (lf 128104447402149) (lf 7822194189957278826520) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744829) (lf 9372080995515052818484) (lf 141300197744829) (lf 141300197744829)) (node (lf 1859763) (lf 639588118806249484) (lf 1859763) (lf 1859763))) (node (node (lf 401421) (lf 1135014318951071772) (lf 140753058660456) (lf 401421)) (node (lf 91277957943850287122169870) (lf 7822176177757792567324) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12544308436063486623764) (lf 806221308240166920) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 70926889558077) (lf 129751768203276) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 101165338640520) (lf 1116999921515298860) (lf 101165338640520) (lf 101165338640520)) (node (lf 466983) (lf 756691606333358110) (lf 466983) (lf 466983)) (node (lf 59930430971941) (lf 999897534573559844) (lf 59930430971941) (lf 59930430971941)) (node (lf 3547567) (lf 693635712381304852) (lf 3547567) (lf 3547567))) (node (node (lf 532509) (lf 1035944475614822484) (lf 532509) (lf 532509)) (node (lf 35738221977629) (lf 8486529186987256873000) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846266603) (lf 639585916695986184) (lf 16846266603) (lf 16846266603)) (node (lf 3440961) (lf 108861986488346) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355786375) (lf 711652313336627224) (lf 846773492874969136) (lf 13355786375)) (node (lf 8560118009301034107016) (lf 8412553050711841521688) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 178126521466884) (lf 9372080998813587701818) (lf 178126521466884) (lf 178126521466884)) (node (lf 16712114389) (lf 8559982881516640485388) (lf 16712114389) (lf 16712114389))) (node (node (lf 83417800140907063963435012) (lf 963877533244899358) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 9297933718055750565916) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526426882133) (lf 1112479277309526028) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089087) (lf 666610816082149390) (lf 2089087) (lf 2089087))) (node (node (lf 8043618171440365453450) (lf 107214061568046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023591) (lf 8412553054010376405022) (lf 2023591) (lf 2023591)) (node (lf 1099008066820260004) (lf 130853897093162) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277077) (lf 9932455956) (lf 3277077) (lf 3277077))) (node (node (lf 95119098552483) (lf 1117018065000661092) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399665309) (lf 7822284272944942678060) (lf 103916399665309) (lf 103916399665309)) (node (lf 138554371817700) (lf 693629112224530440) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195211) (lf 11006197796) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286727) (lf 3309929) (lf 11006574628) (lf 286727)) (node (lf 8412526040113757855876) (lf 1144052853146370172) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808193998979228) (lf 1144008871808729132) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 70926084202605) (lf 1062924286098227208) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 221195) (lf 1143997877564981272) (lf 1044938474623008828) (lf 221195)) (node (lf 33538393350157) (lf 963853890657894424) (lf 33538393350157) (lf 33538393350157)) (node (lf 647179) (lf 1135012667536048192) (lf 647179) (lf 647179)) (node (lf 113643749955258445950943288) (lf 1152998479011069964) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7822230220957683957892) (lf 954870334661230632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318457409704) (lf 837755300114546716) (lf 97318457409704) (lf 97318457409704)) (node (lf 12913288357382577635406) (lf 806225706689396750) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 70927023841401) (lf 792711605648752654) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 103364630364300) (lf 963877535123947578) (lf 103364630364300) (lf 103364630364300)) (node (lf 16711688377) (lf 8486276985408123666472) (lf 16711688377) (lf 16711688377)) (node (lf 57731273498665) (lf 2023512) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522857) (lf 130851816718356) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597587) (lf 3539313) (lf 96762929217578) (lf 1597587)) (node (lf 26940786647049) (lf 9297870665461944008728) (lf 26940786647049) (lf 26940786647049)) (node (lf 12819325087) (lf 9150539922645040398388) (lf 12819325087) (lf 12819325087)) (node (lf 2056437) (lf 122054918258696) (lf 2056437) (lf 2056437))) (node (node (lf 96217938911367) (lf 954848892238331932) (lf 15838576728) (lf 96217938911367)) (node (lf 130304812884109) (lf 6198817663272125448220) (lf 130304812884109) (lf 130304812884109)) (node (lf 6375989263) (lf 9150621006130030886998) (lf 6375989263) (lf 6375989263)) (node (lf 16980599019) (lf 8560181039900245147660) (lf 16980599019) (lf 16980599019))) (node (node (lf 48929945346057) (lf 837764098019508268) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916265447573) (lf 9371972895929856196636) (lf 103916265447573) (lf 103916265447573)) (node (lf 6913040483) (lf 16577101844) (lf 6913040483) (lf 6913040483)) (node (lf 17249067201) (lf 1062927584633487374) (lf 17249067201) (lf 17249067201))) (node (node (lf 855771350710796430) (lf 1026927930309902400) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1548349) (lf 9297996775047603634216) (lf 1548349) (lf 1548349)) (node (lf 16712016101) (lf 1112519965682810988) (lf 16712016101) (lf 16712016101)) (node (lf 3359031) (lf 10335109146) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 129749620555818) (lf 10000375941)) (node (lf 97318121808009) (lf 9371720692151699734552) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197728433) (lf 9150449853951027707962) (lf 141300197728433) (lf 141300197728433)) (node (lf 8389599349) (lf 9445372553860781031436) (lf 8389599349) (lf 8389599349))) (node (node (lf 1812127763) (lf 878294296917508126) (lf 8781713156148537688168) (lf 1812127763)) (node (lf 105015240155279) (lf 9150341751067296202780) (lf 105015240155279) (lf 105015240155279)) (node (lf 134154714497172) (lf 135798813179912) (lf 134154714497172) (lf 134154714497172)) (node (lf 141304224768237) (lf 8707863078881247084556) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 50031738707987) (lf 1144021519279570988) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515699) (lf 7084333437505344225310) (lf 1515699) (lf 1515699)) (node (lf 107598678076773038304280612) (lf 1112518861339328548) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178765) (lf 738671705568083988) (lf 3178765) (lf 3178765))) (node (node (lf 2885984291) (lf 1144030866671910996) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311901) (lf 1035920280788975656) (lf 68723839311901) (lf 68723839311901)) (node (lf 1941613) (lf 78074452492296) (lf 1941613) (lf 1941613)) (node (lf 3195205) (lf 1071941381092212762) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355901063) (lf 878297595049787416) (lf 8781541988576371720240) (lf 13355901063)) (node (lf 90068884532267570048622602) (lf 9297996766251510611992) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 16980549813) (lf 6493992581253686394892) (lf 16980549813) (lf 16980549813))) (node (node (lf 86321931657363) (lf 86870747643934) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688745) (lf 7895990175650529263644) (lf 62125695688745) (lf 62125695688745)) (node (lf 1549287205854937112) (lf 891811141905858572) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 115457138711704186634747998) (lf 693632413846421518) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1946378253) (lf 1144009972192886830) (lf 1946378253) (lf 1946378253)) (node (lf 4362543157) (lf 9371783745845017919518) (lf 4362543157) (lf 4362543157)) (node (lf 61029808365639) (lf 16577331248) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244315) (lf 1153002877057581076) (lf 3244315) (lf 3244315))) (node (node (lf 125905692565667) (lf 1144039659006836836) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100906021021) (lf 9150449846254446313516) (lf 139100906021021) (lf 139100906021021)) (node (lf 138554371768492) (lf 8781343808202534502408) (lf 138554371768492) (lf 138554371768492)) (node (lf 3391829) (lf 1153011673150603300) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3309933) (lf 1071946878650351652) (lf 1138821)) (node (lf 6912598055) (lf 6346382606463792283672) (lf 6912598055) (lf 6912598055)) (node (lf 4362592287) (lf 9150395804158429397038) (lf 4362592287) (lf 4362592287)) (node (lf 70926084202545) (lf 96766150443016) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1269899) (lf 756690508633669660) (lf 129754989428796) (lf 1269899)) (node (lf 59927477723173) (lf 1026904285441196056) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925315) (lf 9372081002112122585152) (lf 1925315) (lf 1925315)) (node (lf 136905641238713) (lf 8191147079233580695564) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838725143) (lf 1035920282600914984) (lf 5838725143) (lf 5838725143)) (node (lf 434227) (lf 864776897878818844) (lf 434227) (lf 434227)) (node (lf 14967070935) (lf 98415820865550) (lf 14967070935) (lf 14967070935)) (node (lf 70927023808577) (lf 8707655914397899292686) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2080595983) (lf 107214866874426) (lf 2080595983) (lf 2080595983)) (node (lf 9150449853405299277976) (lf 8412499016312405999656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 66528037642341) (lf 15570722920) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260715) (lf 8781713109969049321492) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3473779) (lf 891816085010481194) (lf 1409359877)) (node (lf 89462576903014139050622984) (lf 7895963151853741735960) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 17114325151) (lf 9298185932829023305780) (lf 17114325151) (lf 17114325151)) (node (lf 2056439) (lf 140746616209416) (lf 2056439) (lf 2056439))) (node (node (lf 783713206178758790) (lf 1026906486276390940) (lf 1071984262045827160) (lf 783713206178758790)) (node (lf 1062952877965025420) (lf 7895918118056491204636) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698586323) (lf 1117018059967430756) (lf 14698586323) (lf 14698586323)) (node (lf 17114816731) (lf 9395961868) (lf 17114816731) (lf 17114816731))) (node (node (lf 5972893705) (lf 954870334929666092) (lf 5972893705) (lf 5972893705)) (node (lf 134702859460757) (lf 1134992876326748188) (lf 134702859460757) (lf 134702859460757)) (node (lf 15369789603) (lf 1153019920830693396) (lf 15369789603) (lf 15369789603)) (node (lf 17249018049) (lf 127552879132686) (lf 17249018049) (lf 17249018049))) (node (node (lf 999903581552427150) (lf 1116998270033264704) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723839311931) (lf 8486367057400671240232) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117020816129425576) (lf 630578717441228808) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522871) (lf 792718202718519322) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3383707) (lf 15570108458) (lf 1105927)) (node (lf 101716705222793) (lf 8486313005409049673752) (lf 101716705222793) (lf 101716705222793)) (node (lf 1153027620231151800) (lf 1026922977138868282) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8389566565) (lf 8559955859918876213260) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161191059) (lf 878297595452440606) (lf 14161191059) (lf 14161191059)) (node (lf 131404458745999) (lf 6641602571436743295004) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232775721031) (lf 98415418212360) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304224719037) (lf 9445777877827245113356) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85232590957988797898440714) (lf 878307492130979886) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023609) (lf 9371729702649489375262) (lf 2023609) (lf 2023609)) (node (lf 134706081112293) (lf 16576610346) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293453) (lf 90169885884436) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 117660831318102) (lf 1351717) (lf 1351717)) (node (lf 68723570745373) (lf 1144006672785473576) (lf 68723570745373) (lf 68723570745373)) (node (lf 68726792429613) (lf 6051198663690790535176) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342661) (lf 130852219371546) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2751537157) (lf 864774700667502616) (lf 1071953475720118320) (lf 2751537157)) (node (lf 33538393350187) (lf 864774698855563288) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503909063) (lf 8486466149786613104704) (lf 15503909063) (lf 15503909063)) (node (lf 9298276040562678857908) (lf 8560027917512914272268) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 117110136283283) (lf 1134993976845107230) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 9150368772665060474908) (lf 62125695672361) (lf 62125695672361)) (node (lf 6376087635) (lf 9395658764) (lf 6376087635) (lf 6376087635)) (node (lf 141304358985967) (lf 6936714440123032567822) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 33537051025421) (lf 954870335466537012) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543145) (lf 9150449838557864919070) (lf 4362543145) (lf 4362543145)) (node (lf 128108608643239) (lf 12617932860) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178785) (lf 846758099712180244) (lf 3178785) (lf 3178785))) (node (node (lf 125905692598437) (lf 1117019160754192486) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557073053) (lf 9150539918246993887276) (lf 106115557073053) (lf 106115557073053)) (node (lf 69826572574767) (lf 7305649318299359805448) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277145) (lf 8707655926492527198244) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138823) (lf 3260783) (lf 130852890460196) (lf 1138823)) (node (lf 15503532199) (lf 7895909108658213191704) (lf 15503532199) (lf 15503532199)) (node (lf 8523341883) (lf 7084387492795500675124) (lf 8523341883) (lf 8523341883)) (node (lf 13577380161132323242088) (lf 103363220307976) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000834017453136196747268) (lf 783712106397941788) (lf 8781695117560772362300) (lf 81000834017453136196747268)) (node (lf 97318390243469) (lf 1035911484695953432) (lf 97318390243469) (lf 97318390243469)) (node (lf 128657491771530) (lf 9150611997831264501844) (lf 128657491771530) (lf 128657491771530)) (node (lf 1153058410315284664) (lf 9445525676248111906828) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429659287) (lf 1116985075893731368) (lf 14429659287) (lf 14429659287)) (node (lf 1466531) (lf 8486457122796149047324) (lf 1466531) (lf 1466531)) (node (lf 14967038111) (lf 1112516660839645198) (lf 14967038111) (lf 14967038111)) (node (lf 70926889525313) (lf 103363622961166) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 4228112399) (lf 1135014320964337722) (lf 4228112399) (lf 4228112399)) (node (lf 94905178124558541550665754) (lf 7084360464600666636328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196226605860044900) (lf 15838666860) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 90170288537626) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 1044938474622779434) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 9297915701458217795608) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8657575997) (lf 1135006070466281524) (lf 8657575997) (lf 8657575997)) (node (lf 2056419) (lf 5682236762817187397644) (lf 2056419) (lf 2056419))) (node (node (lf 122889) (lf 107212853608476) (lf 127558247841886) (lf 122889)) (node (lf 61026184060971) (lf 6346436651858344083484) (lf 61026184060971) (lf 61026184060971)) (node (lf 8043744303020015894674) (lf 1135043453861691504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372081034554964132026) (lf 1071933684510818316) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 828746454143238280) (lf 1035935128222482476) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9002857885867424759956) (lf 9372080982320913285148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8634112179769926238370) (lf 891811143516471332) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293443) (lf 8707908115977032499214) (lf 3293443) (lf 3293443))) (node (node (lf 253977) (lf 1144019867797536832) (lf 253977) (lf 253977)) (node (lf 33539064438813) (lf 8412670153098246389800) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449960491) (lf 8707493781512778776584) (lf 7449960491) (lf 7449960491)) (node (lf 3309885) (lf 8781442897289941483546) (lf 3309885) (lf 3309885)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 1062977062656868394) (lf 4764852231)) (node (lf 8560118009301034123428) (lf 9371756720948718764056) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630403) (lf 9298194943326812946490) (lf 1630403) (lf 1630403)) (node (lf 7852564533) (lf 6493947545257412608012) (lf 7852564533) (lf 7852564533))) (node (node (lf 29139004497941) (lf 878304192522305566) (lf 29139004497941) (lf 29139004497941)) (node (lf 1071961176731410574) (lf 8412490002516081475612) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1108007568553951382) (lf 16577003528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153060609606975676) (lf 6051198666989325418510) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120407194820755) (lf 1026927929101942830) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564839) (lf 9150395795362336374814) (lf 1564839) (lf 1564839)) (node (lf 1099008067021611234) (lf 127555362160682) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3440913) (lf 8781388850795878055956) (lf 3440913) (lf 3440913))) (node (node (lf 55528894341157) (lf 1035953271707844708) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557187757) (lf 9297969755648862617644) (lf 106115557187757) (lf 106115557187757)) (node (lf 139104127639781) (lf 81372987424776) (lf 139104127639781) (lf 139104127639781)) (node (lf 3260743) (lf 792723697592254500) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10268778631) (lf 1026904287253135384) (lf 130853695766576) (lf 10268778631)) (node (lf 24741897609229) (lf 8412670144302153367576) (lf 24741897609229) (lf 24741897609229)) (node (lf 1908935) (lf 8486529200181396406336) (lf 1908935) (lf 1908935)) (node (lf 974935) (lf 792710503452721164) (lf 974935) (lf 974935))) (node (node (lf 99516071190661) (lf 774711504212951080) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446953) (lf 7084360458003596869660) (lf 62126769446953) (lf 62126769446953)) (node (lf 16846151899) (lf 1112511163147206668) (lf 16846151899) (lf 16846151899)) (node (lf 141304358756543) (lf 8707601871202370748430) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 33537050976269) (lf 1035935128759353396) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639529) (lf 9150539910550412492830) (lf 8120639529) (lf 8120639529)) (node (lf 9076870068535266394310) (lf 1112518862949941308) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195173) (lf 108861583835156) (lf 3195173) (lf 3195173))) (node (node (lf 125906229502117) (lf 136348770959472) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971885) (lf 9371909854331165917228) (lf 139100905971885) (lf 139100905971885)) (node (lf 131407411994799) (lf 8707601867903835865096) (lf 131407411994799) (lf 131407411994799)) (node (lf 3277151) (lf 103365099356196) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 8560181053094384680996) (lf 155653)) (node (lf 8412490009117514285188) (lf 139651063988336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401697948) (lf 9371981911925203976236) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 139654017663150) (lf 9127149576) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 756688309476966532) (lf 1116999920173121560) (lf 8781713125362212110384) (lf 756688309476966532)) (node (lf 33538393350181) (lf 9371900836136794882072) (lf 33538393350181) (lf 33538393350181)) (node (lf 745549) (lf 9150620994035402981440) (lf 745549) (lf 745549)) (node (lf 2039929) (lf 1044912086343565324) (lf 2039929) (lf 2039929))) (node (node (lf 7822122132367603810436) (lf 837761898996252712) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 7084387479601361141788) (lf 106114751783081) (lf 106114751783081)) (node (lf 1826911) (lf 1071955127001006092) (lf 1826911) (lf 1826911)) (node (lf 9445881518900173848766) (lf 9529802766) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 846763051944411276) (lf 864793392365174842) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622837) (lf 9298275992726942973982) (lf 16711622837) (lf 16711622837)) (node (lf 1908841) (lf 999907980940656710) (lf 1908841) (lf 1908841)) (node (lf 3408169) (lf 122055723565076) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335435) (lf 3441009) (lf 9445795905419894161444) (lf 1335435)) (node (lf 15503515783) (lf 6346391613663047041048) (lf 15503515783) (lf 15503515783)) (node (lf 12953575583) (lf 8412580087702768582708) (lf 12953575583) (lf 12953575583)) (node (lf 958563) (lf 9127526408) (lf 958563) (lf 958563))) (node (node (lf 1171471) (lf 878304192388087836) (lf 129755660517446) (lf 1171471)) (node (lf 103915460010125) (lf 9298275989428408090648) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 9372081013107238862932) (lf 7449731143) (lf 7449731143)) (node (lf 8389615675) (lf 8781496932788888633356) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 878297596391964716) (lf 14429642887) (lf 14429642887)) (node (lf 93091568025198314593337364) (lf 1026906484464451612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2105567) (lf 98416223518740) (lf 2105567) (lf 2105567)) (node (lf 141304359002305) (lf 9530179598) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 122606218076303) (lf 963875882702389312) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150620029082) (lf 8486340035802906968104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16712016103) (lf 1062977067421630568) (lf 16712016103) (lf 16712016103)) (node (lf 3391797) (lf 846761396367867930) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 720938) (lf 9463472261)) (node (lf 97318121824393) (lf 7895981166252251250712) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744817) (lf 7822284280641524072506) (lf 141300197744817) (lf 141300197744817)) (node (lf 1728691) (lf 78074720927756) (lf 1728691) (lf 1728691))) (node (node (lf 401417) (lf 1144000076588236828) (lf 130857722298476) (lf 401417)) (node (lf 91277957943850287122137102) (lf 8412471988117571960860) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16376307922) (lf 806225706286743560) (lf 16376307922) (lf 16376307922)) (node (lf 70926889492541) (lf 130851279847436) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 101165338624136) (lf 1135001673426501676) (lf 101165338624136) (lf 101165338624136)) (node (lf 516135) (lf 9297915704756752678942) (lf 516135) (lf 516135)) (node (lf 7047258149) (lf 1044933530847346724) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 84672327663636) (lf 3383707) (lf 3383707))) (node (node (lf 532505) (lf 116561319690324) (lf 532505) (lf 532505)) (node (lf 68723839311925) (lf 1026913081534218280) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040943843) (lf 6493893499862860808200) (lf 16040943843) (lf 16040943843)) (node (lf 3522881) (lf 10335485978) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 878288798956634136) (lf 103365904662576) (lf 10134610055)) (node (lf 32438747504683) (lf 8486340027006813945880) (lf 32438747504683) (lf 32438747504683)) (node (lf 178127595208708) (lf 7896161332227578953792) (lf 178127595208708) (lf 178127595208708)) (node (lf 16712114357) (lf 8707556834106585333772) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980732527781374738436) (lf 1026907585788018718) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719405) (lf 9371720694350722990108) (lf 3288719405) (lf 3288719405)) (node (lf 48934106603545) (lf 98415686270988) (lf 48934106603545) (lf 48934106603545)) (node (lf 70927023726687) (lf 81373390077966) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8043618172539877081226) (lf 1116988374428614702) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023575) (lf 837756399626174494) (lf 2023575) (lf 2023575)) (node (lf 1099008067021611172) (lf 135805658841130) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3490073) (lf 1044916484390076436) (lf 3490073) (lf 3490073))) (node (node (lf 99517145063587) (lf 1135032458745249803) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021045) (lf 7896071249239915102252) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307833233580) (lf 693629115311538184) (lf 130307833233580) (lf 130307833233580)) (node (lf 3260747) (lf 1044925280483098660) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 286739) (lf 3178861) (lf 999889283538681892) (lf 286739)) (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 9372062976718496792620) (lf 1564735) (lf 1564735)) (node (lf 62129856946225) (lf 1071931485487185928) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 352267) (lf 1144021517937393688) (lf 1071960072789884988) (lf 352267)) (node (lf 59927477755949) (lf 9298122867041077215256) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 1144019866925006912) (lf 876635) (lf 876635)) (node (lf 113643749955258445950812216) (lf 7305703363693911605260) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7822230220957885309060) (lf 963877533915988008) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995961004) (lf 9150422815860589019164) (lf 105564995961004) (lf 105564995961004)) (node (lf 12913148743045081579550) (lf 806234502782550030) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 70927023841393) (lf 96766553096206) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 103364630315148) (lf 1026922978950807610) (lf 103364630315148) (lf 103364630315148)) (node (lf 12416524441) (lf 774711502401011752) (lf 12416524441) (lf 12416524441)) (node (lf 66528037642343) (lf 135805256138840) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162411) (lf 140747421515796) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3359091) (lf 11811553322) (lf 1597603)) (node (lf 57727649128485) (lf 6862945483724127797272) (lf 57727649128485) (lf 57727649128485)) (node (lf 17114325179) (lf 9298113875234985246772) (lf 17114325179) (lf 17114325179)) (node (lf 2007267) (lf 127552476479496) (lf 2007267) (lf 2007267))) (node (node (lf 86871016292486) (lf 954870333855924252) (lf 15972810840) (lf 86871016292486)) (node (lf 846773498580074636) (lf 6420178592157042720796) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449731087) (lf 1035953266137808996) (lf 7449731087) (lf 7449731087)) (node (lf 16980599003) (lf 8707754992490189996044) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677893641) (lf 878304193461829676) (lf 1677893641) (lf 1677893641)) (node (lf 101716973625493) (lf 1035913683719208988) (lf 101716973625493) (lf 101716973625493)) (node (lf 6778806307) (lf 999897533499818004) (lf 6778806307) (lf 6778806307)) (node (lf 17249050873) (lf 1071934784022446094) (lf 17249050873) (lf 17249050873))) (node (node (lf 999886538786652302) (lf 1035935129564659776) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738222026805) (lf 7822284270745919422504) (lf 35738222026805) (lf 35738222026805)) (node (lf 136904835899561) (lf 1153051258992459884) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408183) (lf 1044919782924959770) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 130849266401322) (lf 11074117765)) (node (lf 128104984289445) (lf 7084360455804573614104) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197695665) (lf 9298023806540972556346) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121131109) (lf 7305577262904345001996) (lf 8121131109) (lf 8121131109))) (node (node (lf 5570256915) (lf 774706006654812190) (lf 9445795942803289505896) (lf 5570256915)) (node (lf 131404458762415) (lf 9297915703657241051164) (lf 131404458762415) (lf 131404458762415)) (node (lf 134154714497172) (lf 1112485874110955528) (lf 134154714497172) (lf 134154714497172)) (node (lf 141304224768189) (lf 8781650055176219508748) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 85231410240267290920763402) (lf 878300895061114926) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564857) (lf 8486285987109820284958) (lf 1564857) (lf 1564857)) (node (lf 130307766132963) (lf 103366105989162) (lf 130307766132963) (lf 130307766132963)) (node (lf 3195149) (lf 6936714443421567451156) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 1026938372113596502) (lf 11208532131) (lf 11208532131)) (node (lf 33538661785629) (lf 9150620980841263448104) (lf 33538661785629) (lf 33538661785629)) (node (lf 68727060930661) (lf 8707502788712033533960) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227973) (lf 122056126218266) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 878300893584719896) (lf 11811881008) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 7822284261949826400280) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1468229559387799623) (lf 9298113881832055013440) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16443547861) (lf 6936714439023520940044) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516071190675) (lf 107212987826206) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477615) (lf 8412499009715336232988) (lf 4362477615) (lf 4362477615)) (node (lf 1549304248486510616) (lf 1112497969007476748) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 115457138711704186634747966) (lf 84671925010446) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4093878299) (lf 1144021519413788718) (lf 4093878299) (lf 4093878299)) (node (lf 3825639465) (lf 8412580075608140677150) (lf 3825639465) (lf 3825639465)) (node (lf 61029808136231) (lf 1112516663121346608) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277083) (lf 792714904183635988) (lf 3277083) (lf 3277083))) (node (node (lf 125906229436579) (lf 1144039662764933220) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557138605) (lf 9298023798844391161900) (lf 106115557138605) (lf 106115557138605)) (node (lf 1957999) (lf 738665108498317320) (lf 1957999) (lf 1957999)) (node (lf 3359063) (lf 792723700276658212) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3342701) (lf 122056797306916) (lf 1204357)) (node (lf 11342766243) (lf 6641530511643681980440) (lf 11342766243) (lf 11342766243)) (node (lf 8523358271) (lf 8412553062806469427246) (lf 8523358271) (lf 8523358271)) (node (lf 70926084186217) (lf 8707655911099364409352) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1155085) (lf 878294296783290396) (lf 130854501072956) (lf 1155085)) (node (lf 59926403915789) (lf 9150611964845915668504) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925339) (lf 8412679184486756958292) (lf 1925339) (lf 1925339)) (node (lf 141303956185273) (lf 8560081960708442816524) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893331) (lf 1035935127954047016) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 9298023790048298139676) (lf 483379) (lf 483379)) (node (lf 17114587355) (lf 12013649934) (lf 17114587355) (lf 17114587355)) (node (lf 70927023743041) (lf 8781442890692871716878) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 4228112411) (lf 1116994971498381370) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 9150368779262130241576) (lf 1531963) (lf 1531963)) (node (lf 62129454227497) (lf 16577790056) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309867) (lf 9445795896623801139220) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 103359999082538) (lf 2483101701)) (node (lf 89464347826477860678582308) (lf 8412471985918548705304) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 9371810785588751483038) (lf 9371972909123995729972) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2023651) (lf 8707908112678497615880) (lf 2023651) (lf 2023651))) (node (node (lf 1006739465) (lf 1026927927893983260) (lf 1153049056546455640) (lf 1006739465)) (node (lf 1062952877763625100) (lf 8412426952121298173980) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698602707) (lf 1135032458745348196) (lf 14698602707) (lf 14698602707)) (node (lf 17114816699) (lf 999876089399148556) (lf 17114816699) (lf 17114816699))) (node (node (lf 84628054252196339615170568) (lf 963877534184423468) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 134702322458773) (lf 1144000075715706908) (lf 134702322458773) (lf 134702322458773)) (node (lf 15772475619) (lf 135800021516314) (lf 15772475619) (lf 15772475619)) (node (lf 1157564759124410560) (lf 129751902421006) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8191210140077751713934) (lf 1116999922857476160) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064504365) (lf 864783494948585512) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925227) (lf 6493884492663606050824) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 96767358402586) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 15838576682) (lf 1543577607)) (node (lf 128105521225897) (lf 810731503327019032) (lf 128105521225897) (lf 128105521225897)) (node (lf 1153027620231151792) (lf 9298185936127558189114) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8389566549) (lf 8707529812508821061644) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 810734803673841694) (lf 14161240211) (lf 14161240211)) (node (lf 855780697969049742) (lf 6862963500321660567580) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 48934106488855) (lf 9127223304) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224653501) (lf 8781713105571002810380) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 87421711769747) (lf 954870335063883822) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564851) (lf 7084360459103108497438) (lf 1564851) (lf 1564851)) (node (lf 130307766132901) (lf 1466410) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326221) (lf 8191093040436098662420) (lf 3326221) (lf 3326221))) (node (node (lf 29140078370853) (lf 1117010368419266646) (lf 29140078370853) (lf 29140078370853)) (node (lf 95509714830349899919622172) (lf 9298275998224501112872) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 110016824881924623630630988) (lf 666607514460258312) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162439) (lf 140747824168986) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2751668233) (lf 878307490654584856) (lf 122057602613296) (lf 2751668233)) (node (lf 26941055131661) (lf 9150449835259330035736) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503777927) (lf 963875880890449984) (lf 15503777927) (lf 15503777927)) (node (lf 991351) (lf 8707601870102859120652) (lf 991351) (lf 991351))) (node (node (lf 86321931657349) (lf 1135014319085289502) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362477613) (lf 9297942725255005323292) (lf 4362477613) (lf 4362477613)) (node (lf 8255168603) (lf 12013633548) (lf 8255168603) (lf 8255168603)) (node (lf 141304358985919) (lf 738668410120208398) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1946329101) (lf 963877534721294388) (lf 1946329101) (lf 1946329101)) (node (lf 4362543129) (lf 9298023791147809767454) (lf 4362543129) (lf 4362543129)) (node (lf 131407277777063) (lf 16577429564) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211553) (lf 103364025614356) (lf 3211553) (lf 3211553))) (node (node (lf 125906229469349) (lf 1117019164512288870) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472877) (lf 9371900847131911159852) (lf 139101174472877) (lf 139101174472877)) (node (lf 69826438291503) (lf 738665111585325064) (lf 69826438291503) (lf 69826438291503)) (node (lf 3162463) (lf 8781442902787499622436) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 140748495257636) (lf 1204359)) (node (lf 11745419427) (lf 8412417942723020161048) (lf 11745419427) (lf 11745419427)) (node (lf 8523341871) (lf 837768494254080052) (lf 8523341871) (lf 8523341871)) (node (lf 111225898279995991999184944) (lf 8781496930589865377800) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 774704907278172292) (lf 878297595318222876) (lf 9445777904215524180028) (lf 774704907278172292)) (node (lf 130304007577765) (lf 9150620972045170425880) (lf 130304007577765) (lf 130304007577765)) (node (lf 893005) (lf 9298185950421209350228) (lf 893005) (lf 893005)) (node (lf 1121531563521933496) (lf 7305757406889440149516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671546515) (lf 1116999921246863400) (lf 10671546515) (lf 10671546515)) (node (lf 1466515) (lf 954848890426392604) (lf 1466515) (lf 1466515)) (node (lf 17114587295) (lf 1062947927880466446) (lf 17114587295) (lf 17114587295)) (node (lf 70926621089857) (lf 8781496933888400261134) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 6375596047) (lf 1144016569262653498) (lf 6375596047) (lf 6375596047)) (node (lf 94905178124557991190806554) (lf 810740299420041256) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 13282160193960349040680) (lf 16577822828) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3440943) (lf 8191093043734633545754) (lf 3440943) (lf 3440943)))) (node (node (node (lf 106501) (lf 3449251) (lf 1062952873400696874) (lf 106501)) (node (lf 89464347826477860678565896) (lf 9371702677753190219800) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8657575985) (lf 1144013269855240244) (lf 8657575985) (lf 8657575985)) (node (lf 2056403) (lf 6051171644292049518604) (lf 2056403) (lf 2056403))) (node (node (lf 401423) (lf 1116978478823964700) (lf 129757271130206) (lf 401423)) (node (lf 25841409253391) (lf 6420223628153316507676) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 1144050653250650224) (lf 1744981) (lf 1744981)) (node (lf 2072701) (lf 1152998479011446796) (lf 2072701) (lf 2072701))) (node (node (lf 84122707067016) (lf 94567329038380) (lf 84122707067016) (lf 84122707067016)) (node (lf 9002839869819446395028) (lf 6420223629252828135454) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1876069) (lf 1112497970618089508) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 8781695092272004923406) (lf 3318163) (lf 3318163))) (node (node (lf 4362330137) (lf 1144021520621748288) (lf 4362330137) (lf 4362330137)) (node (lf 68723570860077) (lf 954855487496159272) (lf 68723570860077) (lf 68723570860077)) (node (lf 8255266859) (lf 9445363544462503018504) (lf 8255266859) (lf 8255266859)) (node (lf 3350935) (lf 103364428267546) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3211649) (lf 1153049056546455594) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 7084387477402337886232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728707) (lf 1116994970223247418) (lf 1728707) (lf 1728707)) (node (lf 7852433461) (lf 693631314334793740) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190542357) (lf 864777999202385950) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715618958) (lf 8486276978811053899804) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108003719927611542) (lf 1062947927477813256) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606910140) (lf 666610812995141646) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 120409073901723) (lf 1035923581135798318) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564823) (lf 9297969747952281223198) (lf 1564823) (lf 1564823)) (node (lf 9003074085041039229092) (lf 135805256138794) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457297) (lf 9445471637450629873684) (lf 3457297) (lf 3457297))) (node (node (lf 88253503491431971867082756) (lf 125353654616164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187741) (lf 7084387488397454164012) (lf 106115557187741) (lf 106115557187741)) (node (lf 130307900350637) (lf 8559955857719852957704) (lf 130307900350637) (lf 130307900350637)) (node (lf 3293511) (lf 846766893926006820) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11342520455) (lf 1026927927625547800) (lf 140749300564016) (lf 11342520455)) (node (lf 59926403964965) (lf 8486457120597125791768) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630345) (lf 1026926275673751616) (lf 1630345) (lf 1630345)) (node (lf 2040055) (lf 846753699786473484) (lf 2040055) (lf 2040055))) (node (node (lf 117110136316053) (lf 878296496611885096) (lf 117110136316053) (lf 117110136316053)) (node (lf 7583703081) (lf 7822230220953321111580) (lf 7583703081) (lf 7583703081)) (node (lf 14967070875) (lf 1044933529236733964) (lf 14967070875) (lf 14967070875)) (node (lf 140204578824415) (lf 9445471634152094990350) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 86322065875085) (lf 107214464221236) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639513) (lf 9298113863140357341214) (lf 8120639513) (lf 8120639513)) (node (lf 9076870068535266394278) (lf 1071960077420576828) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227941) (lf 9445624759837960749076) (lf 3227941) (lf 3227941))) (node (node (lf 125905692565637) (lf 136352529055856) (lf 125905692565637) (lf 125905692565637)) (node (lf 139100905971869) (lf 8486529189186280128556) (lf 139100905971869) (lf 139100905971869)) (node (lf 140203773485231) (lf 9445471630853560107016) (lf 140203773485231) (lf 140203773485231)) (node (lf 3318163) (lf 8560136017098110894116) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 8707755005684329529380) (lf 286725)) (node (lf 8412526037914533249156) (lf 1135043458626453624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298023808194401632412) (lf 1116987273641852972) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139654017630382) (lf 999873890375516168) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 106507) (lf 1134990678310223896) (lf 108864268189756) (lf 106507)) (node (lf 26941055082509) (lf 8412679151501408124952) (lf 26941055082509) (lf 26941055082509)) (node (lf 745551) (lf 9298194946625347829824) (lf 745551) (lf 745551)) (node (lf 70926621024345) (lf 1062926485121482764) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 7822230220957885309074) (lf 878304193193394216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751766697) (lf 7822257242551085383708) (lf 106114751766697) (lf 106114751766697)) (node (lf 69825364418639) (lf 1112519959240359948) (lf 69825364418639) (lf 69825364418639)) (node (lf 9408965512754617893054) (lf 1071934784022069262) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86321998758028) (lf 878307492936286266) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953526441) (lf 7084324435803647606824) (lf 12953526441) (lf 12953526441)) (node (lf 62129454243941) (lf 1062958375723958342) (lf 62129454243941) (lf 62129454243941)) (node (lf 3424553) (lf 127553281785876) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597579) (lf 3457393) (lf 9445804912619148918820) (lf 1597579)) (node (lf 8486285992611741450374) (lf 7822131139562495524888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114341567) (lf 864790092018352180) (lf 17114341567) (lf 17114341567)) (node (lf 111830139851395718072385586) (lf 1062924286098604040) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3154370575) (lf 864776899690758172) (lf 140750776959046) (lf 3154370575)) (node (lf 130304812884133) (lf 9372062965723380514840) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302181903) (lf 9150611998930776129622) (lf 5302181903) (lf 5302181903)) (node (lf 8523833403) (lf 9445579719443640451084) (lf 8523833403) (lf 8523833403))) (node (node (lf 7895918115861830975622) (lf 810742500255236140) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568007182266614972436) (lf 9150611967044938924060) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 2097374) (lf 135799618863124) (lf 2097374) (lf 2097374)) (node (lf 17249067257) (lf 999877188910776334) (lf 17249067257) (lf 17249067257))) (node (node (lf 122606218043535) (lf 963877535526600768) (lf 122606218043535) (lf 122606218043535)) (node (lf 1126003273486450842) (lf 837761897184313384) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136904835915945) (lf 1112519965414375528) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424565) (lf 891797393312661530) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 122052099637290) (lf 10000343173)) (node (lf 128104984289447) (lf 8412490000317058220056) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557171377) (lf 8412580091001303466042) (lf 106115557171377) (lf 106115557171377)) (node (lf 9224480056518695862450) (lf 8559928838321111941132) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1225005487863463944) (lf 1144021518205829148) (lf 140753327095916) (lf 1225005487863463944)) (node (lf 97318524477583) (lf 8486258964412544385052) (lf 97318524477583) (lf 97318524477583)) (node (lf 14295908500) (lf 806234502379896840) (lf 14295908500) (lf 14295908500)) (node (lf 114852675792889672658419772) (lf 140746884644876) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 319511) (lf 6641611579735509680158) (lf 319511) (lf 319511)) (node (lf 7315693605) (lf 1112516662316040228) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 8191048004439824875540) (lf 3211529) (lf 3211529))) (node (node (lf 1297071879068287000) (lf 1117009268907638868) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 35738221912093) (lf 9150611973642008690728) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846282987) (lf 6936615357632695353352) (lf 16846282987) (lf 16846282987)) (node (lf 3547567) (lf 999883785980543002) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 878294296514854936) (lf 8707709976285125509168) (lf 11208351879)) (node (lf 90067113590792198824411146) (lf 837753101091291160) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 178127595274244) (lf 8412670166292385923136) (lf 178127595274244) (lf 178127595274244)) (node (lf 16980549861) (lf 8781343810401557757964) (lf 16980549861) (lf 16980549861))) (node (node (lf 83418980840616371656237074) (lf 1026927928028200990) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 62125695688749) (lf 6862972507520915324956) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426882073) (lf 135799081615372) (lf 66526426882073) (lf 66526426882073)) (node (lf 70927023726655) (lf 8559955861018387841038) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 1286173) (lf 1286173)) (node (lf 9076653869361316282518) (lf 9150422816960100646942) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1892455) (lf 135801497911344) (lf 1892455) (lf 1892455)) (node (lf 3162395) (lf 1062930883167993876) (lf 3162395) (lf 3162395))) (node (node (lf 125905424130211) (lf 1135032459752079460) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399599773) (lf 8412580083304722071596) (lf 103916399599773) (lf 103916399599773)) (node (lf 138554371817644) (lf 84671522357256) (lf 138554371817644) (lf 138554371817644)) (node (lf 3293515) (lf 1062939679261016100) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 9518673074317735018500) (lf 3195245) (lf 1044925280483475492) (lf 9518673074317735018500)) (node (lf 3154452519) (lf 5829873772398985314328) (lf 3154452519) (lf 3154452519)) (node (lf 4362592315) (lf 9372080991117006307372) (lf 4362592315) (lf 4362592315)) (node (lf 70926084202601) (lf 1152996279987814408) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1155211) (lf 711654512359882780) (lf 122058407919676) (lf 1155211)) (node (lf 59926672416781) (lf 9371909843336049639448) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175328519692063703050) (lf 9298276011418640646208) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 113643491687329514818043960) (lf 792710506137124876) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1237015) (lf 1026913083346157608) (lf 1237015) (lf 1237015)) (node (lf 105564995961000) (lf 9297996768450533867548) (lf 105564995961000) (lf 105564995961000)) (node (lf 12913288357382577569822) (lf 98415820488718) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 70927023841345) (lf 8191147080333092323342) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1302559) (lf 1026927929907249210) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 6862972514117985091624) (lf 16711622825) (lf 16711622825)) (node (lf 62129454243881) (lf 129754385449048) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195179) (lf 8707908119275567382548) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 1044931877552914474) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 7084306412609045069848) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819226783) (lf 1026919678603984948) (lf 12819226783) (lf 12819226783)) (node (lf 2007251) (lf 129751499767816) (lf 2007251) (lf 2007251))) (node (node (lf 95667109314694) (lf 963856091493089308) (lf 17180917848) (lf 95667109314694)) (node (lf 1062952877965025444) (lf 6862900449926877265948) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5839167571) (lf 9150621013826612281444) (lf 5839167571) (lf 5839167571)) (node (lf 16980598971) (lf 8781541968785162420236) (lf 16980598971) (lf 16980598971))) (node (node (lf 5972893717) (lf 864785695783780396) (lf 5972893717) (lf 5972893717)) (node (lf 103915996881045) (lf 9150620974244193681436) (lf 103915996881045) (lf 103915996881045)) (node (lf 15504023779) (lf 1044933529773604884) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751809) (lf 1152999578523074574) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 999903581552459926) (lf 105562445316160) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738222026797) (lf 7896071247040891846696) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241449) (lf 5239505895649074839560) (lf 15638241449) (lf 15638241449)) (node (lf 3424567) (lf 1071941381091835930) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 140746079010858) (lf 11074183301)) (node (lf 101716168319113) (lf 7822230218754297856024) (lf 101716168319113) (lf 101716168319113)) (node (lf 869299194305118384) (lf 9298113878533520130106) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121131093) (lf 666609716570521612) (lf 8121131093) (lf 8121131093))) (node (node (lf 10134659219) (lf 878296495940796446) (lf 10134659219) (lf 10134659219)) (node (lf 131403519221903) (lf 9371702679952213475356) (lf 131403519221903) (lf 131403519221903)) (node (lf 16376307860) (lf 846775145363636232) (lf 16376307860) (lf 16376307860)) (node (lf 139105067180221) (lf 8707908114877520871436) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85232590831888008332066826) (lf 878304193596047406) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515687) (lf 783713204097630238) (lf 1515687) (lf 1515687)) (node (lf 128108474425509) (lf 135802302988330) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244301) (lf 7305649324896429572116) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 1026938375871692886) (lf 15235063971) (lf 15235063971)) (node (lf 68723570810925) (lf 1116985074618597416) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129722662957) (lf 8781289765007005958152) (lf 62129722662957) (lf 62129722662957)) (node (lf 3260741) (lf 127553684439066) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 837753102903230488) (lf 1044931877553242160) (lf 7305658333200028598407)) (node (lf 1417261) (lf 7896071238244798824472) (lf 1417261) (lf 1417261)) (node (lf 1468220762757849094) (lf 9371900858127027437632) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16443547829) (lf 7305649320498383061004) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 1116979578335592478) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703087) (lf 8486285986010308657180) (lf 7583703087) (lf 7583703087)) (node (lf 1549304248486494232) (lf 98415686647820) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 115457138711704186634616894) (lf 738668407033200654) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15944730714125) (lf 878304193998700596) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825639449) (lf 8486367051903113101342) (lf 3825639449) (lf 3825639449)) (node (lf 108203214782563847118798886) (lf 1112519961656279088) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293467) (lf 96766955749396) (lf 3293467) (lf 3293467))) (node (node (lf 99517413531813) (lf 126453166243942) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557138589) (lf 9371810775139363586092) (lf 106115557138589) (lf 106115557138589)) (node (lf 69826572574823) (lf 6493992579054663139336) (lf 69826572574823) (lf 69826572574823)) (node (lf 3211609) (lf 96768029491236) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3211631) (lf 127554355527716) (lf 1335429)) (node (lf 11745435815) (lf 7084252369413516525592) (lf 11745435815) (lf 11745435815)) (node (lf 4228341807) (lf 864786793483468846) (lf 4228341807) (lf 4228341807)) (node (lf 62129722695729) (lf 8781442887394336833544) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3020136461) (lf 774704907143184412) (lf 140750105870396) (lf 3020136461)) (node (lf 59927477723149) (lf 9298185917435860516888) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794187) (lf 8486529211176512684116) (lf 1794187) (lf 1794187)) (node (lf 1153058410315284712) (lf 8707655913298387664908) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10671562903) (lf 92368305782824) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 7896161312436369653788) (lf 1482931) (lf 1482931)) (node (lf 14967070879) (lf 999897533097164814) (lf 14967070879) (lf 14967070879)) (node (lf 70926889590897) (lf 9445525677347623534606) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 6375596059) (lf 1116999922454822970) (lf 6375596059) (lf 6375596059)) (node (lf 33539064422427) (lf 9297942731852075089960) (lf 33539064422427) (lf 33539064422427)) (node (lf 66527500738601) (lf 15838576691) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326251) (lf 9445804903823055896596) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73733) (lf 3375481) (lf 12616957994) (lf 73733)) (node (lf 89464347790445215167578120) (lf 8486258962213521129496) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1581121) (lf 9150620987438333214772) (lf 1581121) (lf 1581121)) (node (lf 2023635) (lf 9445777875628221857800) (lf 2023635) (lf 2023635))) (node (node (lf 122893) (lf 1035935127148740636) (lf 1071986461069115480) (lf 122893)) (node (lf 8707709976289488437388) (lf 711654510547943452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 9298276031209849946212) (lf 14430134419) (lf 14430134419)) (node (lf 16846250171) (lf 1044912086343942156) (lf 16846250171) (lf 16846250171))) (node (node (lf 84122774184073) (lf 1026915282369413164) (lf 84122774184073) (lf 84122774184073)) (node (lf 6936804533563976614036) (lf 9298275991627431346204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15504007331) (lf 16577151002) (lf 15504007331) (lf 15504007331)) (node (lf 3162371) (lf 130851414065166) (lf 3162371) (lf 3162371))) (node (node (lf 2080612377) (lf 1135012668542779456) (lf 2080612377) (lf 2080612377)) (node (lf 33539064504349) (lf 9150449844055423057960) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449976939) (lf 76974940848136) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 8191147086930162090010) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 15972810794) (lf 2617319431)) (node (lf 128104984289417) (lf 9150395792063801491480) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027620231119024) (lf 9371972912422530613306) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8389566517) (lf 8781316788803793485836) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 878300893987373086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1071961176731410598) (lf 7084324429206577840156) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 103367511432038939215151126) (lf 12013600776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664527037) (lf 9445795892225754628108) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 102815008792731) (lf 963877534318641198) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 8412526032412612132894) (lf 1466535) (lf 1466535)) (node (lf 134705812644005) (lf 2023466) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211535) (lf 8560027921910960783380) (lf 3211535) (lf 3211535))) (node (node (lf 55528357437477) (lf 1135024766928781398) (lf 55528357437477) (lf 55528357437477)) (node (lf 95509714830349899516968988) (lf 6862999537914772619308) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 110016382146554406048989228) (lf 6493920521460625080328) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211591) (lf 8560289133987883630618) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061028098481635332) (lf 954870333587488792) (lf 127555160834096) (lf 9740061028098481635332)) (node (lf 59926672416811) (lf 9298023787849274884120) (lf 59926672416811) (lf 59926672416811)) (node (lf 127008023044231) (lf 9150548936441364922432) (lf 127008023044231) (lf 127008023044231)) (node (lf 1040503) (lf 8781388846397831544844) (lf 1040503) (lf 1040503))) (node (node (lf 99516339658901) (lf 1144001176099864606) (lf 99516339658901) (lf 99516339658901)) (node (lf 7583703085) (lf 9371729701549977747484) (lf 7583703085) (lf 7583703085)) (node (lf 6376087579) (lf 16577036300) (lf 6376087579) (lf 6376087579)) (node (lf 141304358887647) (lf 90169483231246) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 4093878293) (lf 1026919680415924276) (lf 4093878293) (lf 4093878293)) (node (lf 8120705081) (lf 9371810767442782191646) (lf 8120705081) (lf 8120705081)) (node (lf 131407143526599) (lf 1044938479656304700) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277089) (lf 8560136008302017871892) (lf 3277089) (lf 3277089))) (node (node (lf 125905424130181) (lf 1135033563021803622) (lf 125905424130181) (lf 125905424130181)) (node (lf 139101174472861) (lf 963864885774172204) (lf 139101174472861) (lf 139101174472861)) (node (lf 110620845065368920025317422) (lf 90169080578056) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3211615) (lf 7305757420083579682852) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 8560289139485441769508) (lf 1335431)) (node (lf 15503515811) (lf 702645112269930520) (lf 15503515811) (lf 15503515811)) (node (lf 8523341855) (lf 9297996781644673400884) (lf 8523341855) (lf 8523341855)) (node (lf 13577380161132323209264) (lf 9445579717244617195528) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 85771370446980) (lf 810733704162213916) (lf 13288276038) (lf 85771370446980)) (node (lf 103915728511117) (lf 1116976278525575192) (lf 103915728511117) (lf 103915728511117)) (node (lf 630797) (lf 1135023662652325972) (lf 630797) (lf 630797)) (node (lf 1153058410315186360) (lf 846753701665669132) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642899) (lf 1135014319756378152) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 9150539909450900865052) (lf 1482805) (lf 1482805)) (node (lf 140202699612375) (lf 1071955127135223822) (lf 140202699612375) (lf 140202699612375)) (node (lf 14167680481138641338432) (lf 9445579720543152078862) (lf 14167680481138641338432) (lf 14167680481138641338432))) (node (node (lf 52228882915343) (lf 1144021520219095098) (lf 52228882915343) (lf 52228882915343)) (node (lf 138001394393243) (lf 9150395800859894513704) (lf 138001394393243) (lf 138001394393243)) (node (lf 136904835916005) (lf 16577839214) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457327) (lf 8560027925209495666714) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 1071960072789655594) (lf 2483200005)) (node (lf 97318121824421) (lf 6641602569237720039448) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228421268288241712) (lf 9298276004821570879540) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2056371) (lf 639588115719241740) (lf 2056371) (lf 2056371))) (node (node (lf 106505) (lf 1116999920441557020) (lf 129757942218856) (lf 106505)) (node (lf 61026049810447) (lf 6862945485923151052828) (lf 61026049810447) (lf 61026049810447)) (node (lf 5973385299) (lf 1144052852273938544) (lf 5973385299) (lf 5973385299)) (node (lf 70926889607277) (lf 122055186694156) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 101165338640532) (lf 107213927350316) (lf 101165338640532) (lf 101165338640532)) (node (lf 9002857884217955877012) (lf 6862945487022662680606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6778806309) (lf 12013830180) (lf 6778806309) (lf 6778806309)) (node (lf 3326211) (lf 9445777878926756741134) (lf 3326211) (lf 3326211))) (node (node (lf 532511) (lf 1026937272601968724) (lf 532511) (lf 532511)) (node (lf 68723570860061) (lf 8486466136592473571368) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040960235) (lf 5460875831733246869512) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 8560136011600552755226) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 702645114081869848) (lf 1153051255569743914) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 7822257240352062128152) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1859779) (lf 1135009369001164858) (lf 1859779) (lf 1859779)) (node (lf 16980582645) (lf 84671790792716) (lf 16980582645) (lf 16980582645))) (node (node (lf 46732801155093) (lf 878307491057238046) (lf 46732801155093) (lf 46732801155093)) (node (lf 1071961176664227982) (lf 774704905331245084) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 806222408020246540) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1139548161054703804) (lf 6493920524759159963662) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6862900449933387776138) (lf 1035935128356700206) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023615) (lf 9371756724247253647390) (lf 2023615) (lf 2023615)) (node (lf 1062977070778040484) (lf 129754385449002) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3178773) (lf 846758097832984596) (lf 3178773) (lf 3178773))) (node (node (lf 88255274378863047984037892) (lf 125357412712548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472891) (lf 8486340038001930223660) (lf 139101174472891) (lf 139101174472891)) (node (lf 139104127639725) (lf 8781316786604770230280) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342663) (lf 891802890870800420) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10268778629) (lf 1035935126880305176) (lf 8560289146082511536176) (lf 10268778629)) (node (lf 33538124898317) (lf 954846691403137048) (lf 33538124898317) (lf 33538124898317)) (node (lf 15637995657) (lf 9150611986836148224064) (lf 15637995657) (lf 15637995657)) (node (lf 2089207) (lf 891789696731267084) (lf 2089207) (lf 2089207))) (node (node (lf 99516339626117) (lf 783718703467708456) (lf 99516339626117) (lf 99516339626117)) (node (lf 7583834161) (lf 810733702350274588) (lf 7583834161) (lf 7583834161)) (node (lf 14698569883) (lf 1112516660705427468) (lf 14698569883) (lf 14698569883)) (node (lf 9445881521099734106334) (lf 792711602964348942) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103914386186389) (lf 1116999922052169780) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526453) (lf 8412679154799943008286) (lf 12953526453) (lf 12953526453)) (node (lf 9076843046387410583718) (lf 1112519962461585468) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309861) (lf 9932832788) (lf 3309861) (lf 3309861))) (node (node (lf 125906229436549) (lf 138547794247792) (lf 125906229436549) (lf 125906229436549)) (node (lf 139100905906333) (lf 1026915280557473836) (lf 139100905906333) (lf 139100905906333)) (node (lf 140203773452463) (lf 792708304429465608) (lf 140203773452463) (lf 140203773452463)) (node (lf 3375461) (lf 8707709969688055742500) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 155655) (lf 3424615) (lf 9445624768634053771300) (lf 155655)) (node (lf 8412526040113556504708) (lf 1144050657881211000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298010295745849426076) (lf 1135001672419770412) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129856946281) (lf 1044909887320309768) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 122891) (lf 1135014318682636312) (lf 12617187388) (lf 122891)) (node (lf 59926672416805) (lf 8486466127796380549144) (lf 59926672416805) (lf 59926672416805)) (node (lf 876623) (lf 1116998268758130752) (lf 876623) (lf 876623)) (node (lf 113643749955258445950943320) (lf 1071933684510441484) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7822230218758660702340) (lf 878307491728326696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864788446912544936) (lf 8412553052910864777244) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825364418591) (lf 1153057303689166860) (lf 69825364418591) (lf 69825364418591)) (node (lf 2105473) (lf 7305703364793423233038) (lf 2105473) (lf 2105473))) (node (node (lf 103364630364308) (lf 954870335869190202) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953526425) (lf 8412490009113151242280) (lf 12953526425) (lf 12953526425)) (node (lf 66527500755045) (lf 1466456) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457321) (lf 129752305074196) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3482023) (lf 846773490995822634) (lf 1335443)) (node (lf 1384489) (lf 9150296712871999160344) (lf 1384489) (lf 1384489)) (node (lf 12819325103) (lf 9298023803242437673012) (lf 12819325103) (lf 12819325103)) (node (lf 2023669) (lf 1071931485487562760) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044522893318) (lf 878307490923020316) (lf 15570108504) (lf 81605370723245044522893318)) (node (lf 130303739076749) (lf 9372080980121890029592) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1035945569556414550) (lf 7449862223) (lf 7449862223)) (node (lf 17114833147) (lf 108861046964236) (lf 17114833147) (lf 17114833147))) (node (node (lf 1253401) (lf 878300894926897196) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 9298185919634883772444) (lf 103916265447589) (lf 103916265447589)) (node (lf 1859683) (lf 12013699092) (lf 1859683) (lf 1859683)) (node (lf 141304358969537) (lf 1044913185855569934) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 122608365592719) (lf 1026926277485690944) (lf 122608365592719) (lf 122608365592719)) (node (lf 1126004372998078618) (lf 9150422822457658785832) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638257833) (lf 1071986465699643500) (lf 15638257833) (lf 15638257833)) (node (lf 3473717) (lf 84668301262874) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 127550328864810) (lf 11074084997)) (node (lf 101716705222821) (lf 9150359763266782461976) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728441) (lf 864793390553235514) (lf 141300197728441) (lf 141300197728441)) (node (lf 2007157) (lf 8707502790911056789516) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 756691608145297438) (lf 140753461313646) (lf 1812111379)) (node (lf 131403519221927) (lf 756690506821730332) (lf 131403519221927) (lf 131403519221927)) (node (lf 134154714497172) (lf 98415417835528) (lf 134154714497172) (lf 134154714497172)) (node (lf 14020102025499227619388) (lf 8560289126291302236172) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 32437673631771) (lf 1144008872681259052) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 6862972508620426952734) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 7852564517) (lf 1062947929356861476) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 8781343814799604269076) (lf 3326217) (lf 3326217))) (node (node (lf 1335331) (lf 1135023667417153620) (lf 1335331) (lf 1335331)) (node (lf 68723839311917) (lf 9298185926231953539112) (lf 68723839311917) (lf 68723839311917)) (node (lf 1126030764565946594) (lf 639585919782993928) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3178821) (lf 1044919782925336602) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 878296495538143256) (lf 108863462883376) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 9150422813661565763608) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1459221260487196676) (lf 954868681635692608) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 16980549845) (lf 738667307521572876) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840616371656237060) (lf 1035935127282958366) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3288719401) (lf 7822203199355556839452) (lf 3288719401) (lf 3288719401)) (node (lf 66526426865689) (lf 1112492471449255948) (lf 66526426865689) (lf 66526426865689)) (node (lf 69826438225983) (lf 6493947546356924235790) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1946378261) (lf 1135014320159031342) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 9297996769550045495326) (lf 1515577) (lf 1515577)) (node (lf 61029942616135) (lf 12013928496) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195163) (lf 1071938082556952596) (lf 3195163) (lf 3195163))) (node (node (lf 99517413499043) (lf 1135032463510175844) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021037) (lf 864785693971841068) (lf 139100906021037) (lf 139100906021037)) (node (lf 1135037413930598572) (lf 8191047997842755108872) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342667) (lf 1071946878649974820) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3244397) (lf 1062939679261392932) (lf 1106053)) (node (lf 6912548903) (lf 6198808653873847435288) (lf 6912548903) (lf 6912548903)) (node (lf 4362592303) (lf 8412526041208705155118) (lf 4362592303) (lf 4362592303)) (node (lf 62129856913457) (lf 792708307113869320) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171595) (lf 878288799225069596) (lf 127555966140476) (lf 1171595)) (node (lf 33538124849165) (lf 8486529178191163850776) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794243) (lf 9372062987713613070400) (lf 1794243) (lf 1794243)) (node (lf 141303956283625) (lf 96766418878476) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838675991) (lf 1026927928699289640) (lf 5838675991) (lf 5838675991)) (node (lf 105564995944616) (lf 7822284264148849655836) (lf 105564995944616) (lf 105564995944616)) (node (lf 12913288357382309134366) (lf 891811142040076302) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 70927023808625) (lf 8560081961807954444302) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 2080595991) (lf 1035935129162006586) (lf 2080595991) (lf 2080595991)) (node (lf 16711622809) (lf 7822203205952626606120) (lf 16711622809) (lf 16711622809)) (node (lf 66527500754985) (lf 16577708126) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244331) (lf 9445777882225291624468) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3424627) (lf 1062946276330831914) (lf 1089541)) (node (lf 57727649128457) (lf 7822176175558769311768) (lf 57727649128457) (lf 57727649128457)) (node (lf 17114325167) (lf 9150611980239078457396) (lf 17114325167) (lf 17114325167)) (node (lf 2007219) (lf 130851011411976) (lf 2007219) (lf 2007219))) (node (node (lf 95668115988618) (lf 963877533110681628) (lf 1062977062656868440) (lf 95668115988618)) (node (lf 1062946280693858444) (lf 7822131141761518780444) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 9298194966416557129828) (lf 14430150867) (lf 14430150867)) (node (lf 17114816747) (lf 9445624755439914237964) (lf 17114816747) (lf 17114816747))) (node (node (lf 48929945329673) (lf 878307491996762156) (lf 48929945329673) (lf 48929945329673)) (node (lf 134702859460773) (lf 1116978477548830748) (lf 134702859460773) (lf 134702859460773)) (node (lf 15772459235) (lf 1062947928283119636) (lf 15772459235) (lf 15772459235)) (node (lf 17249050817) (lf 122055320911886) (lf 17249050817) (lf 17249050817))) (node (node (lf 999903581552459918) (lf 107215269527616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738222026781) (lf 8412580081105698816040) (lf 35738222026781) (lf 35738222026781)) (node (lf 16712016041) (lf 6051162634893771505672) (lf 16712016041) (lf 16712016041)) (node (lf 3473719) (lf 7305703371390492999706) (lf 3473719) (lf 3473719)))) (node (node (node (lf 738671712145571973) (lf 3359103) (lf 14898937898) (lf 738671712145571973)) (node (lf 128105521160357) (lf 8412526029114077249560) (lf 128105521160357) (lf 128105521160357)) (node (lf 9445602264933595545776) (lf 8486529196882861523002) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121131061) (lf 81373255860236) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403094675) (lf 783713205909569566) (lf 10403094675) (lf 10403094675)) (node (lf 131403384938639) (lf 6420241642551826022428) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1112492471180820488) (lf 1761367) (lf 1761367)) (node (lf 141304224719085) (lf 8781695091172493295628) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85232590957989897477251082) (lf 864786795295408174) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515671) (lf 9297942726354516951070) (lf 1515671) (lf 1515671)) (node (lf 130307497681061) (lf 108863664209962) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260685) (lf 738671708655091732) (lf 3260685) (lf 3260685))) (node (node (lf 1017911383462019235) (lf 1035945575126450262) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 68723570810909) (lf 1134999473396514856) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727060930605) (lf 9445372551661757775880) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 129752707727386) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 878304192119652376) (lf 1062946276331159600) (lf 1122313)) (node (lf 26941055131685) (lf 8412580072309605793816) (lf 26941055131685) (lf 26941055131685)) (node (lf 1468229558850871302) (lf 8412679173491640680512) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16443416757) (lf 90169349013516) (lf 16443416757) (lf 16443416757))) (node (node (lf 117108525670547) (lf 1116999920575774750) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288703017) (lf 783712104586002460) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 135799081992204) (lf 1794139) (lf 1794139)) (node (lf 115457138711701987074490430) (lf 6493992582353198022670) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 33537051025429) (lf 878307492533633076) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120639541) (lf 864777997390446622) (lf 8120639541) (lf 8120639541)) (node (lf 131407277777123) (lf 135802303217724) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326235) (lf 8560081965106489327636) (lf 3326235) (lf 3326235))) (node (node (lf 95119098552453) (lf 126456924340326) (lf 95119098552453) (lf 95119098552453)) (node (lf 139101174472885) (lf 7896161321232462676012) (lf 139101174472885) (lf 139101174472885)) (node (lf 62129856897071) (lf 6936714436824497684488) (lf 62129856897071) (lf 62129856897071)) (node (lf 3227993) (lf 8191147092427720228900) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597573) (lf 3244399) (lf 129753378816036) (lf 1597573)) (node (lf 11342766215) (lf 7822122132363240767512) (lf 11342766215) (lf 11342766215)) (node (lf 4228341791) (lf 9150449847353957941294) (lf 4228341791) (lf 4228341791)) (node (lf 70926084153393) (lf 846751502642413576) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 5167751181) (lf 878296495806578716) (lf 8707908141265799938108) (lf 5167751181)) (node (lf 103915728511141) (lf 9371972893730832941080) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925259) (lf 1026937270790029396) (lf 1925259) (lf 1925259)) (node (lf 9445854497302812360888) (lf 8781442889593360089100) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268893319) (lf 107213658914856) (lf 10268893319) (lf 10268893319)) (node (lf 1532083) (lf 8412670146501176623132) (lf 1532083) (lf 1532083)) (node (lf 17114587351) (lf 1044933529370951694) (lf 17114587351) (lf 17114587351)) (node (lf 70926889590849) (lf 846754801177296910) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6375596055) (lf 1135009370007896122) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550665770) (lf 9371729708147047514152) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66528037642281) (lf 15839158380) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359023) (lf 738675007189975066) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 999902477677985834) (lf 1409392645)) (node (lf 89464347826474012186542088) (lf 756688307798474776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 4362575921) (lf 1116991671688364084) (lf 4362575921) (lf 4362575921)) (node (lf 2023603) (lf 9445795890026731372552) (lf 2023603) (lf 2023603))) (node (node (lf 3288457229) (lf 85771236016156) (lf 1153051255569743960) (lf 3288457229)) (node (lf 1433647) (lf 9150296715071022415900) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1117019159479058534) (lf 14698569875) (lf 14698569875)) (node (lf 16846119099) (lf 1062926485121859596) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094446217) (lf 1026927928967725100) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857885867424759972) (lf 9372062967922403770396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15772442787) (lf 98417296883748) (lf 15772442787) (lf 15772442787)) (node (lf 3227907) (lf 140747018862606) (lf 3227907) (lf 3227907))) (node (node (lf 253981) (lf 1135014321366990912) (lf 253981) (lf 253981)) (node (lf 68723570860085) (lf 9298023796645367906344) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315742763) (lf 8559919828922833928200) (lf 7315742763) (lf 7315742763)) (node (lf 3178813) (lf 8707655920994969059354) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 17180917802) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 9297969744653746339864) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1153027620096901296) (lf 1035930176393625658) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564565) (lf 6051225687487578062860) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 837756401438113822) (lf 1220629) (lf 1220629)) (node (lf 1071953480082833550) (lf 7822194192156302082076) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1108007568553951430) (lf 9127780360) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153060609606975724) (lf 9445804899425009385484) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120407194837147) (lf 1026916381881040942) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466519) (lf 8486313008707584557086) (lf 1466519) (lf 1466519)) (node (lf 134706081079461) (lf 122057803939882) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326223) (lf 8707601874500905631764) (lf 3326223) (lf 3326223))) (node (node (lf 55528894308389) (lf 1144031966183538774) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557187765) (lf 7084360466799689891884) (lf 106115557187765) (lf 106115557187765)) (node (lf 110016824868412175078228012) (lf 6936642379230459625480) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3227975) (lf 9445777885523826507802) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92919001325703) (lf 963877532842246168) (lf 129754184122416) (lf 92919001325703)) (node (lf 33538124898341) (lf 7896161310237346398232) (lf 33538124898341) (lf 33538124898341)) (node (lf 1035945575395639430) (lf 9298122889031309770816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 974951) (lf 9445471633052583362572) (lf 974951) (lf 974951))) (node (node (lf 117108525703317) (lf 1144021518340046878) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477609) (lf 6862999529118679597084) (lf 4362477609) (lf 4362477609)) (node (lf 14967070931) (lf 999897532962947084) (lf 14967070931) (lf 14967070931)) (node (lf 141304358887615) (lf 8560027918612425900046) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4093878285) (lf 1026927929504596020) (lf 4093878285) (lf 4093878285)) (node (lf 3825541145) (lf 8412670147600688250910) (lf 3825541145) (lf 3825541145)) (node (lf 131407143297191) (lf 1112516663926652988) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178789) (lf 8781496937186935144468) (lf 3178789) (lf 3178789))) (node (node (lf 99517413499013) (lf 1144040762276560998) (lf 99517413499013) (lf 99517413499013)) (node (lf 103915996946589) (lf 9150548925446248644652) (lf 103915996946589) (lf 103915996946589)) (node (lf 110621361578709332567638062) (lf 8191093033839028895752) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3244383) (lf 846766895805202468) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 9445777891021384646692) (lf 1597575)) (node (lf 11745419399) (lf 9150287705672744402968) (lf 11745419399) (lf 11745419399)) (node (lf 12953575611) (lf 7822284277342989189172) (lf 12953575611) (lf 12953575611)) (node (lf 13577380161132188991536) (lf 108860778528776) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 94567463469188) (lf 878300893853155356) (lf 122059079008326) (lf 94567463469188)) (node (lf 130304812916909) (lf 1134990677303492632) (lf 130304812916909) (lf 130304812916909)) (node (lf 7315496973) (lf 1144030862041284692) (lf 7315496973) (lf 7315496973)) (node (lf 2056315) (lf 103363488743436) (lf 2056315) (lf 2056315))) (node (node (lf 10671546503) (lf 1144021519011135528) (lf 10671546503) (lf 10671546503)) (node (lf 33538661720085) (lf 9298113862040845713436) (lf 33538661720085) (lf 33538661720085)) (node (lf 122610245099679) (lf 806234503185203220) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304359002361) (lf 108861181181966) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 87421577519247) (lf 954868683447631936) (lf 87421577519247) (lf 87421577519247)) (node (lf 855787295844221082) (lf 9297969753449839362088) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15638257893) (lf 17181335680) (lf 15638257893) (lf 15638257893)) (node (lf 3522863) (lf 8781388854094412939290) (lf 3522863) (lf 3522863)))) (node (node (node (lf 172037) (lf 3506553) (lf 108857557303338) (lf 172037)) (node (lf 92919941079177) (lf 7084324427007554584600) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691421873) (lf 9372062981116543303732) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859795) (lf 6493893502061884063756) (lf 1859795) (lf 1859795))) (node (node (lf 3288440841) (lf 1134992877333479452) (lf 130857453863016) (lf 3288440841)) (node (lf 91277957943850287122169894) (lf 7084306414808068325404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5973385237) (lf 9372081032898448162936) (lf 5973385237) (lf 5973385237)) (node (lf 70926889607229) (lf 127552744914956) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 828746454143238280) (lf 1116987274916986924) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516153) (lf 7084306415907579953182) (lf 516153) (lf 516153)) (node (lf 7315726437) (lf 16577232932) (lf 7315726437) (lf 7315726437)) (node (lf 3514795) (lf 8781713106670514438158) (lf 3514795) (lf 3514795))) (node (node (lf 237593) (lf 1026937276360065108) (lf 237593) (lf 237593)) (node (lf 35738221977645) (lf 963862686750916648) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906726115) (lf 6051171642093026263048) (lf 15906726115) (lf 15906726115)) (node (lf 3408193) (lf 8781496940485470027802) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 1153052355081388074) (lf 11208302727)) (node (lf 8560118009301034123400) (lf 7896044216647034552344) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 178127595274316) (lf 9298276008120105762874) (lf 178127595274316) (lf 178127595274316)) (node (lf 16712114405) (lf 8191048000041778364428) (lf 16712114405) (lf 16712114405))) (node (node (lf 46732801187861) (lf 954849991749959710) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 9150359765465805717532) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 806234502648332300) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204256956) (lf 6936642382528994508814) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 8043492070650799079562) (lf 95666840666158) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1368215) (lf 7084387480700872769566) (lf 1368215) (lf 1368215)) (node (lf 1099005867797004452) (lf 135805524607018) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3227925) (lf 81369766379540) (lf 3227925) (lf 3227925))) (node (node (lf 88255274414894044026257412) (lf 1117018061242564708) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916399665325) (lf 9297996777246626889772) (lf 103916399665325) (lf 103916399665325)) (node (lf 139104127590573) (lf 6051225685288554807304) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162443) (lf 90165859401764) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11342520453) (lf 107212585173016) (lf 8707908134668730171440) (lf 11342520453)) (node (lf 59927477723179) (lf 9150539907251877609496) (lf 59927477723179) (lf 59927477723179)) (node (lf 1908873) (lf 9298185939426093072448) (lf 1908873) (lf 1908873)) (node (lf 2023655) (lf 76971719868428) (lf 2023655) (lf 2023655))) (node (node (lf 117110136348821) (lf 878297596123529256) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 9150395794262824747036) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846119067) (lf 1062947927746248716) (lf 16846119067) (lf 16846119067)) (node (lf 9445881521099734106302) (lf 846754799298101262) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 103914386186381) (lf 1135014320561684532) (lf 103914386186381) (lf 103914386186381)) (node (lf 12416622761) (lf 9298185920734395400222) (lf 12416622761) (lf 12416622761)) (node (lf 9076870068535266164902) (lf 108863664357446) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 1062930883168370708) (lf 3326245) (lf 3326245))) (node (node (lf 6641602578041397330052) (lf 138551552344176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7084401006900703232156) (lf 1035922479812231212) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 139654017663206) (lf 846751500763217928) (lf 139654017663206) (lf 139654017663206)) (node (lf 3391845) (lf 8781496945983028166692) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p34686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d473c48e9a33a1f0c35d849701220234047852323a6475c46d888d03120fc447488cb0bca173c74a80b51e21475e048808d23ae3eca1ccc313028e0e628e8c31307314676048808f0356148c8cf87c30d763a6441c876313592806048808f069e0d2c0d448398122023c8e847c38f863a6438c870d1072467c50048398f863a6438c81bd11d11f0e0de8091011a023c3838523035647643e188f51072213421e83a907920624446484d8122023c29181ab06e20da41ba8373118e234c47688610cc616bc5d548398d4219d4048808f0a4606ac8ec87070f7a214442786eb0bd60b5c46785f111d11f0e8ec8707011a467439288d711d223b435183b10ce60dd4324843d0f821f0c41d87c51072213434486c50b2e16442e485cf118e238c46591db83e20aba8ecc40d0826235c8ce88f4a3af05a474751d590a2213a8e9c091011e474c7da81911e19474e048808f032a066c7734f1586b611523e4c8450f913a660478f15011a02d474c51d1884611541a781a8899b16bc26651cf8ea61eec3e851cd885a0b4c1af81a8a39706f40e188608f4b20ec3d251c981ba0c8a3d9c8510f650aee15d87a891130854169834b04b1220644087111111471e8e388a5037a22328e3c1b70382236a8e2c09107c645628e1c2190af946ee21091baa383152c32251bfa31e0c8a8bdc67b071a45ea8dec3fd031146ee10a830305a546e633d85ab0d2d46de2118454a32319cc1b79190a36b18ec36c51b3885e18023f5c6730c9a135434691a50fd543ce1a390f30f0146c6334833aa33b10ac8ce432386220c8a8d7c67d0d4e1bf23f4c84b0fd146b6048808f0356045428d81a91186108c38888a48e7f024404683ed030504ce39f8132a3570c541f7837d0cd20ce28bcc091011a45e28d4c091011a00840088103020e0fec0c451a791b61c6c47451a590a220d28cbc3790ce6465a8d1d19504711e1e4138786a34311541a682d2a33f0244047851b0355467604883170d660e9a8cdc7c1233320ec41c483f8cca1b6239fc73f107d0cf618a833ca30b024418b9184a32f08e434691958f0e209c41e519386f219cc188864f03a646463468321231f1e8c41b41af822a108c0d441ab83560d6c0d7518d8c721b5a8c5c6690db11d063a087c2a3133f340b48ebea30f14b42ac5185883e0e7a8c1c67b0cbe46041a68696905719ec33183830d2d1d0e3a1882b0c494606296857ca2ff1efc3d1c84b0f4545f635987008f531d0c3d483468f0b20ec3c2480390a2200a8bdc65d0d2d20964138824a2f30fd40c451778c7a0d928bac6a70c8945ce336833aa2e319f421787010e0618f4163836494130a7c36c47638ec61c6438589b88ec726d43898a088e7f1cfc3b1516f862e19f43598644924b24940ea81d312e9249649a81d7124945b618a833686770c5419d5167811a459c8b5d169205e0a4c73c516984f209ec74a5027852a409a1cbc313072d459e04691659fe239a41408fd8a2c721443f551618d4e1bfa8afc2d91c1236e413d8db09c130b6414982791c110b660468daf1bd60a046fc42d785ae0d6416c515d81c6456e3e6876190361d8236fc317074218c41b24335862a0cd236dc6df0c521b6a8acc3170d5a0e928abc37506de2e628aac67b0cbe44ca2adc6650dba18e42ad5153862e0e7a8a7c67b229d45465388a6f0b9629d2896c6670db92eae33d912c8ac719fc10e85350af515765da8bad09c22eaa263c6290c76131a22bc55d0c56158a0a1c4bf1dc504ee0a1834f0275114e22b834b08a5453e1c686610d3545361c5814106be09728a5c34b06b2097265dcc8719721c3465d51498cd615628a3c729084a1c028a2c38b04bd450e0259120a28303dc89fc08d0092027289ec38702812026225844306c91cee39d8808813f0234153804b013d203e40787cb90661f2a89dc3890d3944e627687ed8f9221143f647ad85860d1c3cd883b0f5944de33d84cd871a1a72262c4c50c5a133289ac6290c76130a3cec8270f39098610c857e84b7096c1a68260a2670e3434d513181f61322897c38f0d3944b61c7869aa2572a9454684e1150544a604780aca24f0884296857aa24b197c34a51238c2a446a890c08d013d099e0458266a23f210c3c5511d893614fc01a8462a237126c29f85d4a2330df422851178532027a88ac54508c5444e24d85450082118a888c6650c891e4e39d8792a21f00ac011910d8b7a1262885c04108c6077c884c7cf0efb1fec3be510789ee1912882c42d06c9440e2de85e28f1b21143c650eda1da1e32880c4fb093143fe2dc82b904cd43f632e8698a1f70104115854303b943e61c38454905b212c41647d390861f4a3a2c779108a1d1287bc5b70ba943d61a387a121e721443d450f188420b72875c4310d4e43aa877c29b0bc51d964218764a1db21143aa477b90661dea26ac4ad09a943ae33e851b0e421c02079c0e901e600b2874c67f04320d92873c42b0d660e8a872c6570b9a435a0f2c1e503ea00b2871c3870279438633e85fd21bf08842c050dd8bde084415f4bcba1ba32dc2c98bcaa1bb16142c48bcca1b70dbc1ba8c22a1b308642bd50d78b0a14a42a450d586d20c440ec83bf0641434e08c84d8a1a3094c122836480d301a423b50cf86d20eac21e50cd8a5215b20f7c1e103de00b2343c6730d0d29561b4837314a9) (ReplayFast.packedGroup 6 0x1892006c7bb00191e563dd87948eff1eec3bf476f8f761dba3abc7bb0ead1f7e42287de8ef321143bc47fb904e20023adc8270eb51fce42588488fe3212c3ff47b590961ed23cbc8510f2d1ee63fd87b88fdf206c3f8473790661cda3f2c8330fdd1f5e41987d68e7b210c39e473590861cd23f1c8430fe5189641786248fc320c4312448d8fc612323efc7e109191ebe3f2848c8e7b1f7c24643478f5e0d1a006c73d00191ce639c800c8e6f1cdc00647358e6a00328dcc53f006a20b624d882ca30719ec8ee48ed883623b28c0c67f238523c625a88f0a2c319f48b05157871a46e22cec59d2305455633f9180a28f19f48a3513b86f2455a892c67b224944ce33d913aa24f19ec89950df8cfe449a130c67f04c10576048815c82c302440b041638122058a23bc45908ed02c604780b080d3116403446fd8cfa1bf252ac37514a90e9e18b83a6874b0c5c1d247058cfa1c1237fc67d0dfd057e048815e8973116c25c40a1811a028204dc08d01351a6e33d869a8d2f19ec34b46958cf61a52381c67d0e05035618d80d486730c5419c457d8cfe15f286cc67f21bd160633f85808af319fc2bc50d58cb24352869c67f21b115ee33f857a8aff19fc2bf453988ba14e20e7c319039d02ae04780aa813b023404e49638d02434a26bc68109ad137e34084de89b31a0426c44dd8d02137231bc63712c520662d591548bef17dc28688190ff3206c3fc521d858a0d9240ec7fb1039486e1668600a433017402f8364935b159c2cc482d88c6203c2ea47478f761d1a3d5c3470c4a20b43d54489891212144d64209849e0d92100c209002a0802056c08f00ca0b3c05652178cca1b7290ac4b10a01484e0cf8364a4230e1c1be8106a41f1e4c3b647b1868e1f143d84767908a1d9a906c2b1041147a604784fb034647a2905ce9f241305a47dd5203851a480a3a5c8450e95481e6b88d7306c948160618e18a40709d473d49938122264a873c31721cd47a68f4815ea3b31ac41cf478ba3b21e2a900c05b008a020a8ffc6f705a2180a8fec38723c604e21d1c31708520e8a8fdc17702d63972897c67b225d47e60618e36a3ef0c5c1d151f58d863cda1d0c3170741136e34084da900f20ec40351f3849a04dc04151f18d261cca8f7c04902f6033c08451ed822a10b40d451eb803a080a8f4c01b0155479e5b981b914e9479600f8498a3c70d6c22651e1822a44f28efc21505a91d7e419875ea3b3210c3e351d78f921dca8e9c05b2251473624c91bd8b8a170c32240af811e02ba4d6c9ad072a1e443b5814ea35b08141958364a34f031c07051a5805212628d0c62b0c721b728cfc6f50c0545f635683a0a1fb11743225021872a0f4a788c387089926b6244848713593a6621782d493fb447c40549b9826e0d923a9c7bb0ea526d637886028eeb206c3ba49b18c5e1b724d6c39504d1266e046899a933f023c4cdc05b0155264e06784fb02bd260e340867d0a4125a629f85432041258e1aa86410af51dae40d876a929f1b2c3688644928f0c6c18c802c927f083c86648118ff6204247ac38b028123c608e84d88e0319f4215917c873f19f43804337862e0f7c19c8337073e01340f380cf005923b635086750e1617c437548df862a03d41c0833891af0244442c3171109233e0e488cb893a150c88548c78122023c0d547e78fce1232442c429073d2206212844e8d3319ec34c487190e2233a430c08f2375133633d84cc8d3b19ec34e484f909e22841dd8894909f0ef41e889289073223405288988f870b4c11085fe8ec721843b187c31102213c47885231071220643087630e5e20e422991a107e60f744678f1110e3232c13188d6909f1f0c048808f0356267a426d1a5109d2036422880c8ec721c43e18763109a070c442484d8ec621c44268091011e06ac50088c71102148c74c48818e0e236c0e1888091b719ec87e4763909a024404781ab118e1f0c2918e9911b61d8c4fe48db8122023c42681ab23ae148c74c8115035210a41ae887111a6231c04691dd1e22236c38891ad12d2266c0c4826307fa251a46dc091011a258c4c988bb04c606241fe893e90e321344698091011e1f0c04689b5129e236c4388115035210a44c18f1104c6475c49691bd1149236e42688d3129e1f0c4da8091011a3c440df88a503120ff41f4892d04c6260a469c091011e4732426c8c70f8612544268e9911a626d446d89b923a6148434081b910e247744d8870f1359234e74c87c3037a23d4478871111da19ec8ee91ca909b213446d852323a521368e587070f860244046852323a6475c42688f123b222343958185031223b406b80f701ea0ea446f88d3087a19344d1d17f0645231e8cf91df233e1f0c46387210a46267e8e988f0918f231c8cf87c3133e06f4478499f9d32467c33e91dd133e469c476499f837a231e8cf867d0f86024404689b511b61c848e9851723ba231c4d189b109c2475c4cf88a501ee06128efd1cb10e206e446d51dd871e43f28cec091011e108c09081a891d3178415748c78122023c78481911f611f0e3e18861812202344308191016a3962430c08f1e151f0e8ce88e90f86236c8d088cf08a63c444308455083e235c13188cb07e2475c4464861811a004400c808f070e0e1443088c7010601cc6d980b51b854686047842123413c46046808f1dfa)) (q (ReplayFast.packedGroup 6 0x14fc77c537b8a86151479c53798396123c24a804700be00b21e2c3c507960ee460c4bd597aa2f5c56883ab15a92f5e5ea83af076a2f5a5efc29517bd4dde14d9310a12f425c82c82952071425e140827d212d2f6e26c847697ab2b4c5ea83c117b54dd613e8289204e40ba9a9d3531d154dce14982811fb52f7e13e828f1fc92f669b98beb17b20eac5ef5373a6e62f6c1db8bd6a6e70ec41e18bd4a04f0a04813537182221faa0d9c1150365044e08b811300594dbe3a880989bb708ac1148ddaa6db046c016536b9ce21514766536980b2129404353678b962b829b2c4930bc14b2632792c8a6c7466441153618b1e2caa9afc7b3108d4d76249935b8cfe19f42ff5359809a04029abc5a30d354d562cf9154a5d701340828103062a4baa9a9ce9109a23a329a8c1a3133d4d3e02c846ea52b068c94a801f01554d3602192ba8f7705843dd815ea6970a74050534989a24d1e02c846c8fcf0e543f3879504d14d163a48098a687128426892aea683067c959533f869a04fa99ec13726770ca408053398b6e09aa99bc035249d4cd602d8850a24f16bc8935333844215ea998c6a7265f145c8a3532d805a251c10d8364a20b18f4318822122094cae35486ab09314ca61c78140a64f106c19253258b0e1ffa991c00f003a081a990c65d224d4c7e327868ca63b1a948e8531b87da114298cc06722514c5e3508324a62b0fec46f53138cd2237a1d1c15507454c462de85e4a61f1a9c1cf459b8ace166a986c6f50c09166e2cd873b0fb54c2e2188704a61312e4933480180962002983c5bd0bc14c163c387a6a5834b0449f530184664c042a447bb88521eea981c4930bc54c063f88782a5ff018c40452fd8d12466c21e52fb8cf616c2933c5e90bc61aa493352f9852640ea97bc24b05360c3a97ac63f0b8d3d7615b80ae81c704bc071477f8efe204a7a5cf5d04f23d2a979c1c903b9042e08591bca39b11648e6511580821e2c88a52f18a7e185441652ef89f606c288ac49b22294bb62de86029327068c4c952d78cda4b5a975c0cd06c94ba695982ff022a4802973c78f0ef60772972d1170f5d4b8e35691f6a21344240ee512384ea448a970d21d25bf069405552dd8f92118a233c0410a8a119a96dc5b70e794b66024817b01394b5e0fc916ca5ab266c21691d2a5a7069c4cd52d18b6e09d413352cf8b6e099a966c66b0c894b2e0c3809ca5930dbc34452c78f16118a93fc0c7007e49fc954875d09061d940a652c589361182947c0c7251d4b0e359842b0dfd4b062148160a57f068c4cd52bd8fe61b1295dc2a122414ae615e9228a52b068c27d80ab015e126400d82c9252a058a959c05b243a211495952b78ea6026295ac365256704dc90052b1824213723f6c4610fda13a2891c5b722454a7602d929d25414abe0b484f5032a142c3fa87f70ece1f5c0a6800708d94876055921d22514ab625c8644a5570e0419c52a9897e49fc8ad8460a54f49ac04c52a5884e0e82951c2cf05a20d92950c05b13694a7e0d281a706c94a760559129026e04d490ec42d243912d625a84daa5370adc8945299819e058294bc49902c24a5635a83a0a52707ac0165291869606b2947c19509ea0532946c5b904cd4a2e031806506c9433e25190cea4270684909528988561acc1d05287803a0812942c781047149fe25f927ea50709b41335281818e038a93fc12d01c549f62de91018122440293dc381028149e6021809c8e731e4c39c5277854e012c04d52758542028292cc66324b149ce268926ca4e304043378102a4df0dfc8b6526d8946159c235526ba39e118a934c5c124cf16fc32252658202040c337916ca4c719b419e526183fe080c2ab8338a4bf134423651918b7207248c8525d8fbe1fd292dc63f09b148ee251923aa4b30e0c34c410b81a212e2082c10b0026041292bc4fd0c89495640287f10a91494e1258308a4a3109c3dd50ef8b7a43ba927c4bf08c149362fa8815102e1e343eb86ef001211ba925c6cf0c8949263538704a48f10ac3598704a38315448e052458a5a15ea921c4af09b149060219120a477150c91d523f8fa61f1a91ec54308c548ee23185670f8e1f4c23752398aa6178a91bc50b246b1fe43ec52338cce1b62918c04b0532026a917c5450392175c4fe8266801b00343e8522d86ca48ae08d811f005948a604390ed04cd489e3358560a44b072413352238c7e1582910c061005947768ee8266a43f486404151dd8f2a1f9a8e1c7050e6514e60e68538a3230af4133517d8f6a1efa8b4c5af0e6544c60e5802ca22f20742fa50ff818e0542867c56708dd433640e87da936b011c1248082927f033c0af4851859a44a22a6d0d1061914e62a6856f0a71212e16680ae909309b41874845848609441b2484380ce02aa41dc28b240520ce32791908fd713843f548318b8a26d2417c677127d209e1379168903719bc8984801811a445a132c08b04c909ae045826a8fff19dc866456d8cee15b2134c08b04d11bbe04590fe87370c4c1cd44d58cf21352345c6730d151a2633986888d1b19cc34646ed8cea1bb2375c6750ddd1ba633a86e8864b19d4375414b8112052a0a8c08902a1053e044814e829b02240a6432186220c82053c3110649021e04380a68f8b10348674099810a02623ddc31722f91e7e3e2879e8f131f143c446259076) (ReplayFast.packedGroup 6 0x39cc73b80b90c260b6412a901493cb0c14430c8610ec5255e04791bb12ae02348c2898b13ca0c1415849e592ea02340118011126a081c13183b31fb64be473d473f811e0dfc50089a7237647144ab898b1cae3c9439f893511c6098c21184510e5e276c4f285cf077640ea72bd1c51316023c8dd8957011a0fac1f783ed126a2794458809504c63a142e789da94030dfc0de81c30382238c43c88b113970454463c0f5027906be07a8182803300640d789a7118e06f447148c78122023c463898b085206a408a8e56918f023400c8023002206bc4d389cb040a0acc1d48975118e140c500890d06e20bdc048808f081a395c08a9061035204f40a089570862035c037820d13d23f1c3e287070e221c344ef918313c93f1e3e087bd0f4a1e148ea83230472232c32785830e0e1a744ef4e57803206bc11889a6939728041188115027a03d40e088b08463070c43c41af921a024404680230022023c0d781d1040a0fac8e282b113160b7c180831312ae083420a873f11c6467421181a91396043408a867910f20ddc87982308e7f06e40db873f10f106be04682af056610fc1f888b1035e24960db88e2835f024404781a9022a06fc43c4019921a02440118011011e080c00c8fc7124a06bc4714925926a0244046808f124a3be471d81911cad249649281b70e7f22c407a873ea0c3024404791ec9f8f24d449680110046080c18791669df3023c05a8ef905023bb27e2c64f273d3ec612482029f4f197434a4f978be21c4c35293269e5310bc3814f178e1a3bce35086ec803324d443c808d0046004400c890d0406020c039915e9c2f109c1d3486193b60bb417e82fb10c1371e2138602925b0b8c17982ef10c3255c4d38861121924a604883e722b1240e3de91d50649235e88f876504d20994245800b02a102de04680b71d61233e1af82dc91971a94376487183363f121fdc66307f521b621184508e9f0e0c19c43fb87061a6a144c3830cc645b205bc74f0032023c05b80b51e020a2443683fb04e609e478489b51de521b601b80391dc20cb477943fb816a0a243a780110032127404180b7245e02643a687cb092e023c23f8f27247a118c779853b0a7e07b4794889507f6179a144c0b5011e02f46e340b78e9e0c7400c808f05123c5c81980b70166418470b89b508fe3fdc84481c904f2232a144c74f0032023c436827d051e0a2478090291fbe02cc4da8e0090db02d4467874f011e3c041ca886d1e4a24a48c288d7239624b2436c09100220064047808310e2371c784890300e63e5c43649038122240c7cbd18522a6109c1864f25892e02341bf81ed056645b433686690bc1378e15b830c919f1d3c0488019011e3ba47d388cf04e609e47d88f97136a3c92467c0911f4e023c774874f063a006405b80b31f62378c4da847f1f2e233c7e353d582d23f0a917c091011e05a49ed51c587ae4612796c6d30bc9229613d85b9057a48ba3a7c091011a023c3a793d51dd11d3e9ef874f011e4f5a3a7d3dd0122023c08a81a908461d3c07a843103564f7c0b488a5118602d48e288bf0e1a148c79653df811a3ac29eec08d1d624f743a780f5011e4f7c79151c58e9e03d404791c511420e5478b832d07f23bcc13c8894a7bb023c0488ee9011a4f5605a8e5a9e4b02cc6f14871816e02fc6e3474f9e4a21c41c0813d022a4f749ef831d024e21c47928381027a0d6c08a93dd27c64f8424b808f1dc200dc063816d238e038444691ab0ec239fc3a793d50a463ca4228829f0bc94f8e04793df01823c229f0c08f1e024f7e0b4819111194f76048808f27b702d477453d9812202340c153d7816a3c02792c091011a061273fc191032a3c92438c381012202340478e4d1cfe390472d93d7027a04ec1ad835f022a059c0c8888d07da0f841fb887105a6020418753d7811a024472d8e7f1c9a0e0419c8e9d0c520e540b783a5030622829eac281093e02629e9c45908b64e22440c3890e4e22029e8c35f05a94f3e266912f01054f361f884528ddf011c193824d03fd01560e486ee80a7014c02a424f864e093c0ff53c780964f1a9e5c04b054644829e4c04b01394f1e151809aa78b0e0419a53c380b2433a9e0c49100594efe1669318a3d7003c8f5481f8bea1e5440f53bd8a5a15e29ddc00f22414ee63c9826aa76f0dfc19a53b5865a07fa4c9c17d13254ece11f81cb03fd4ec60668135020d155e2ab854f0c8917de0559129031a0adc2fb53af86de029a118c37700e608c23d8c313082e1ec29d6c3f30db5469604884ff073a46923d7c32f0c89123604485b704fe0e5424687af0ed61e4c0a8800b26714eae15480a09ebb1d9488f814f04ca06347ae53a9893a00ec23053a788420b52257c4af274b048426c40d381a612e29d1c6d30bd14e862228247061d4e7e1b7868aa73b068c0b1405580aa1ea29cdc4a308d94e660138015020d4e5e1199395a32a1a32260c4ad09814e46212938aa71b075c9bec233260a029a06dd37d271a036c9c853938b2a465a9c8c0d9183d4e369c68a14a71f116424c4a13863e284a9c6ca4b01be29aa9c5c38708a14e2608c84daa70f0d6c1a58140a70b1fc441b43d583aa075c1ea51a5a34a0582943c00f250d4e0e8c780a6a703009c102537fa50e020a9a3c4a5268d4df650a8af901ba2c3a9bdc51b08621c0a77bd37b1dee))) (q (q (ReplayFast.packedGroup 6 0x5d4a30910aa34f05ac095831f234d519624d8463101e175aa31c05713d14b1625d92c4a8c3002c070456f8ade17fa78ec4bf1e39517e3c68772a8bb1344a18545b8d6a0e92a2cc57708ed4fa60b5839527d1515e1079254a8ab033c0d65453807e4bc2348c6910b6151460848027040d4a660bd9298a4ab14a492a856ca82f1b7439944898912505aa27c2fb135d50e62da860b2871513688a941ca897151487b49fd8c2a27f2a24c1a31085497604484f524ba142aa18c12d2861511e0638167255151161fb8204a7a30d6c9e854438a8a395aa20c42307e21132a1fc63f0ab150f61e18e1ca8774654344543980821514143882ca86f0c5418c8204a86b21ec0e189a8a86707b41bf83f70669463e8c792aaa86300fc25f87eca85f060404d542d862a0c6431786410ab20812a15c045026a0334081542986b206b2a13c24d047e0d92968c17d02c147ce0d291f325a15096268850aa84700244f45421822a0d92a0fc7d3219d049609a80cd024950762db827b244927f629f85b704ea27f4002882ca83716d441652d1a6ce06b24fed12313fa4b42a0ac42705a90696023805b034a50528f9c04700b647cc9095419804e07faa0ad1f306c943de14388110b6e505487b53e183464f840b150f784ea43daa0ac7930efa4bcc174922484830a1c2db9414841309041045415a82a27f4912450b832a13d4285541782d612329f6c08927d94f6627d93d8a82b151414385d4a213210c8849318a827108c2264f5582fe06b27a9c17b1c113d367aa8f4d1e9e3d4c9398f58a823023c02d8047128d503e02d80670901503616480af08460c2aa05c17302d23d0a949c1fd2525502610091ab061d501e18a8319040d501686c84790af5482604991fb2411500e0c593d903114b7e03192dea803382c13e8e1aa7ff124c2f253fd80ca48729fdc2c9015d4fe633f868100ce11da9fbc179097e4fd604c93f3a39e11828eec49d007605c41ca91dd01313ffe9f98fff04fa3f9a9f9c28f04f240f2693cd27097e361a9f8c54327df072472b536da6da4c6416482c51086116402d808f008a4d9c9008947026e4acc9d9867f08ed4db603f825104aa4c6416482c51086116499a805b011e251c9d984770cfe158c9b6528d83924a329f6c4f50e794fae02b90cea7b7091c9ed53e989ea06540a75359823604549ac53e78156067c90e53e58f021e5c16153e3834602aa9f0c01b01554f7e067817d009a0cb4084525789fe495a276c68509d94f7600b802b03fd4f6e1938200a7b3033c0b153d78cda45b29dac6290c72157a9d9c68102420d929d8c40102aa10229d7c6d3261d4bee33f92faa73f0c24185838504b94db602d808f108a01fc9b6536f8f264dba9bac6650abd4dce222830ea6cf04d49005357822a04f2957c32d0401395e0208e56a55300fc9544bd789424aba452c49b11490f161e28bd6a477010491d527f82ce49fa233c49b08cd38761b78e1c90f31c5443c5349894a4d229a7c3a926e9409e1469026a67b011499e531f852a4dca98dc37d263548f6020923ca4730a6c91c4833862220ca98ec42327151ffe2c287fea62b01149d842d986de0b62989c04727653c5e2098f16a5f312949a748cb8832232a955c64f275d4a3e3309356a5030dbc98f525f82324ca2917c419263920be2c4882e925b0fbc49651838e56460a905c669262914e62e1853891e31a0447851578cbe455a8f6c5b904d547763a885b92771472e08a81b0a38b108416d51bb84f247728d9c66d0ab146768d985fe9f63011c7d85185809a4ed28bcc2a92241459e2de8600a2bf159c2fa513189a212842854467897e119a88fc99f23a6442621682d4a1fb0e3c34c50f38f92205284dd0fb0ef61e3a830c0eb00594176868830e9fb74d9c56e4fc788b643f2792c167251d3c760b392809df3180430284310b8a146c1cf4ea58dc217fa72bd10908c538f6024809a9c770f9c9284e1d85b2463c9644e09819e0572500c45900d644c24f4c4a124bd27962fd849893bf194435185cb0d89276e32c8322937b024404689a7a3f6482a4c5c66f01f64aaa4bac0f527b11ffe10885ef0ffd255e3258595126b0de434449298bd60c923e1c497011e1f0c16b490d8f661e82458c661224d21e632485970d112186106823284631954191401990c2006424b82310bc50b6632783208463006424b85e100320a6c14f82d9121a24a44c58231134e238c4ef8879125a25d41da9179116124b61be89258cd245b2471c72d0712236a43cc9db0b2e276c8bc872f116221e438789e921d6249243cc08d011e426c78e8ea508fe02cc70e42319252262c00c89db05360a7c16c890d05be17241b8840d10f208c44ef871b0b2e187c21e8741105108c63959183046121e61d589750cd20a244ef83ab075e25d445880b7067a4c4c07f887909ce26f216cc0190122023416c8305053e269c0e0818911610b6600c84970bc5006600c82d9134e21840de81c311c621e408a88f5049209540e188790e7f02048a642d98e7e0234011801112ae279449a8207125a459c22489db05b2280412a913313be3824149827b1d12184c7414e09811a382413c8eb71daa1a147664e09a0ba412434290589403280405e8e0894032804046808f1b7236c605c8e4694030234047829304f638f405c8db085b302340478ef91c76) (ReplayFast.packedGroup 6 0x4e2a7edc2b723a53c9e95b81089dcb496434c865f040937fe1b28be5061a331e212860297fb0acc1844be5858e331a191c31b29090a4e2e4829317ca1bbc10082491c0e0a5c19192a1133e04545fdd3a102792f96377820106464cd414985c9093a00ec22b91d3133e0adc1628ee508c61f3c3e887930ea602640b981bf03822fec5f282ff060231ec5d7847b0afe31e42c69015283a3d8a5f2ca451bfe2f925fdc2931dca00ec24e820106461bbc23187d10ea602640e087cf0f26474c16482c5056e172422b805b266a023c022936d0afe2fec17f830126ce48044d48c7b18f22ebc09b89470b1a0d9480a941d1ab52fee377820106464cd48e982c526da15fc02282931dca00ec24e84630fa21d4c04c81c1037e0b2415b899f0b92115c02d808f126e29145f28bfb128e020408a8449170e4acc5fe8fe90b1a18246d24ee58dde527a6ffc44526ad0c8e05a85c905260c8c10082490dde381c24e803b1bfe118c3e88753013205cc7714dff893a00ec29f8ee502e602646ff8f269c0f0a5c24e803b296e4abc702c16524d537fe8e7924e921b05cc04c432385260ea4377890d016a172424e803b1dee118c3e88753013205cc0b48ed906463b6a486c0b5121933260be893e921b035c2e486ef05260ea424e803b1dee118c3e88753013205a477a8f030647118c3e787930efa0c8a377c47f04010c8ea2685b703924bcca32910b267219541b583230d46105448691d0864f11241874293840217241368cc905264a848e9899f08fe0b2408a83270bef011c1248de1255e461494e85310bed0c9e09e86ef064e11149ed85310ab218a433293b1074e10026f1c36306a204f26f0c315063207fa149c20119924cd41408293093a00ec7f385b523a60adc23f8fe30a7e181c23187cf103a11ec8af8fdc999302d41408f02998f0b2c1b24201893a00ec05e82010b0614fc23187d10ea6331c66494b3013202d40bb8dc5258a386a664ccc7017a0a541408dfe998f00ec24e82010a7e118c3e887530b06378c05e8cc7296602640b28173298633249628ddc99930a5c2c185c9065a52dc1238481009a023c22c93f900ce210c4a393592439331e14080bd1c0517de3138558840302f471582010bee02f466394991c31331e10080bd1bc6530c2fb849d007652bc04c874d0f96118c29d8cc7059a3322663c24b25f6331a664c0bd0402378ca61803b093a17dca5780990e9a1f2c231853b08f24a52663c0af297e44a2100c0bd1c56378c14b85f7017a127401d824b061e331ca628200998f530c6f1829704960c24166830f08920ea405e85f700765244a4b8e0d198e382a100c0990e9a1f2c231853b28123f6c1004cc78a76506a2fbd4c31bc602f413682950502381c6648cc71bfe092c929830f281a4e8416682c508920d947058e0d00c64b7c2da860927ce38146f084a709ea1b8c2fb5499a9323762a62c1731bb152be0bb8e189fb70fb47ed5491852e52bc15b9490a96b1144186549180761274a5a525384da494c6f152c5859a4b126f1d4c3017a00ec24e9491298a444c3e88753013205dc0b491130f9e531c057912900ca380c66c8cd51c3237946f184452425531e15b944d1c05531605e8df4a98702f405a8dc8a98308b497954bf80ca0c3421191aca58b4c64240529584964bec16482c50076127404992af235a02ac94a8525297e0d3c08a819f2412062404c92eb258a1d32a5fc24b25f60b1416491ad01560134a1b808f243a06b434980cf0b62521c86c52958a464b7c12592fb05920b14047803b093a024c02692af235a50dc94a9209031202ac90e80990a2a0cac3a694bf258a0422a5fc0270052081424c92590b6214cc86c51ad809a50dc00e8063235952f6222830ca977018c404830ca97305cc7a8547f862a51faa5bc04d065a4abc8c28027039a452408454b5a30a4abc0e3853b258e4b3aa57c29706111bb68ea86eca0bf0e5499c800b0295407e39592589fd300ec24e94a908c61f3c3c9905f1fd252cc80f4fe985263fa2a0bc6270c6219f4a0b505fa04a507482f501fa03e52bc82d54b38b6a14fc303882ca963140424c54afa2261e2e3c5928ca2bf128c8af50f3a1e6447295bd2b708c54e5e1bc9396a95b1514a3254ab8b4e0c32a54c5450a7e407a6f1c7930efa15146f154a78f9a1d8407354a58a8a4052a51c4e70d19174e2da86070ba53fa61408fe8a94319f4302549f8a8a14fc80a549d862a0c5c1ff549ba49e4022a4cce2327ef00ec24e93f69bc750746f192f2a92f4abc6ff54958a8a506e304941aa92748fc97c52af852e4aba95bc7d102ca4ada8dcc5b50c0e46e288dc5b72235524614982811bd54b163e592c4a68b0e540b888d72689378e1138de2a91f087c9964d81a7f23602935c0990a7649aaa46c16d27da4d128dec493097246f2a45c39511ad42be8578543201d52262da8607223551560669454a90f11740e6802ca90b0c540834b238b2a2c8aa41c2210afd52064268324a8ff0df41b2547d8a86395aa3dc7cb24793f9614282731fc951e69ae8982a2134c641109108a8ef44d489653ed894e4fb2927c03f249d51d606884c2a8e717f42d852e58aca4b92a38c32b020951be15b944ca8db41d4833856720f14fbe2a1826f27dd4b6e04592daa8d70e5456954698e464582a33c421089d518601a812b063e)) (q (ReplayFast.packedGroup 6 0x405a31ac753008a267c0c691d305920b1424e803b0dbe09b46a592a104923784093813723e60c3c3138635086a130c3b9886d065a4abc8c2853b004e118c08487cd02ca1dd40e247738dbe09b46a58249061e10d48e987530592267c9508115024e063424e803b08921cbc2f48bfb038a14ec96e87729a971d4c6a592df1e924b7c36f875304f2354a6a5c6df0ea6011423f91d30592267c04993351de22c640cf8f49051e09e46a58d4d25651b7e3a9804523a60b24162899f093a00ec6bc92a104920a6c6f08115026e47cc18786270c6a130c36f852310da0cb495791850a76009c79346df893a00eca2a8525035a112439793ff0bd2381436f4d798ea611fc8e982c9266a3d1c77892df1e924cd48e982c908fe3d1c77892df26a21d4c15b8d791aa7474c1648d551aa64aca6bcc49d00763d3404c87510e9a1e4c3e58d789e9b3d343e78793251a05a47e84f4d893a48f40b48fcc9e8f1d4c7a38f4d25be3d227a6c753008a474c164899f01262c640cf8f49a3a60b2469e8d3f25653d1e23f91d3056e127401d93351e924d449048f469e931d4c022847f23a60b2415b899f093a00ec04993351632067c5fd8f4781321d443a687930f9648f4828849d1af348f494690be97f705dc6b98d7125652c66a2a81ad03120d3c486c11524c91d4e3a9899f040224341368f771ae924363a9847f23a60adc4cf8201266a35e47b2949928164a8414b819f17f51d4e4cf8fbf098a11fc99a91d3058a11ec2bf82c901261d4c4868ef126a2148c0c2940b163209e47a8849d2012511c7cf9447097e3e847ce860d16352c66a058093030a13147b0849d2086511c7d69447097e3e947d5856716313bc67fa8524921b267c0c6849d00763d8c7ff8ef11f2205cc9a88f8d1f451d4e23f933523a60b1423d857f056e267c24e803b01263d349a885230a360614a0580990e9a1f2c2318753053e2b6c56e8ae30b0a17b485f475380761274a0580990e9a1f2c2318093030a0adc7a38753203640543068add16560bfc2c48ac68ea712743a9890d1e913d367ef8f4c9feb1124a6790970da620649da91c29fbf1d4c4868f609e9b127401d94b901321d243a687d30f96526c7a6490d8ea624349468f88921b12743c787cb247a3e123a9c90d0ea53dde95082491eed3e4624e803b1ec63ffc77881731f223e8e7d18ff71f9309f47ef4fa3897e493c09692a90f8e1f3400387d30ec21dd486780e7038a0efc7fa4f91893a0a3c13c9033206e51748184f8d893a0a3c13c9033288e3e8a7b2c49d201e3d5c7c88f650f163e327dfd2a104920a6c7bbc11521c60c3a3a9c49d00761d4c927923d2161243624e803b0ea6493c9b78ffa8ea71f443a9890c9e8f127401d8fbf1e8e3dda7dfc49d00763efc04c87510e9a1e4c3e5924f1f92422a7fdd28d247a411a7f1c74d28f642f26bcc49d007642a404c8ffd27e5357e6af827d1af13d8ea488fe304fa3fea7a4cf49247a3d8a825c31f22153efe0bc816d1f7d3d9e31691b497b7190c31b8bda9e8f3d9c9a28f469e871a4c1c8833d0c5219a48e141719ee605c47a14fc9a0964d147e4508b9fee40cc946908aa9b3134423552b5a6ce4ad2a6bd23d20b24a3486454d59b4648f46a354d39aba09e46a354d1a7ae24942f454cf853e0c9a85ac11503591b7e0cf86df02c11e2e3c5923ca0931f1c3e9926ca01f127401d817301321d443a687930f96493c85a9049251a403aa66c51909b14dbe0b9936ea997058c0af83db07ca0c3a8bbc63122ed4c7e31585c697bf4c7c5ef5451865a5142a64c1691bc951460269450a98f19ac261863f0abd4bbe9778160a98b0fdc0834ffd897e3e1a5efcbdf207609e47fe51398d0a44e2a5fc4bf215148ee02c923aa95f0dfc8d8423d848e08f41b2549982ee4242a28c46308c214ec25d9450a92f02d41008f32a92309e41479038a90b1f5c3c7541b88fe530aa04c35f069a04f29edc00713d13d2e996821f06c93bc67a5827d051e3d22776cef104fa0a3c7765295869a4a529acc6d30a494d06003814aa6134e3c24052c58bd2178c881830f061216fc47192b7a1b216c288bc0b5222d4a561a582dca4d7197436c5117a22e494e23f8f3082a30544005826aa3bb07248ee51cf853e17a436a9266a2bf0fd41875117817a372284bc29f2745422620f830c9fcf16042d84eff82d23f3a778cef104f23bfa7bacd5f04f235226bdd303261135d68298279202d1bbe09a921e852b1b2432242938c6a130a100c49d0076080414982951fce4cd48e9899f05921bbc29f94b308c61f443a9809902e605a40bb8f771f7e35ec6be93408ddf3f9c10091d3056e267c14a86ef093a00ec6ba8f7502ee02643a8874d0f261f2c23191130a76405402382492542045409e8381040a071c9678f6327ee411a7bacd75052a1bbc149849d00763dd40b980990e9a1f2c92790889aeb3f9c10091d305920b1415b899f052a1bbc149849d007601146ba817701321d343e584630a76527c12494371b2647ca6bacd771aea40e494e944d1ff53f9e14a8293093a00ec7f3853f08c61f443a980991fd302d40bb8f189fcf02d43778f30852b1bbc14982010b92127401d829505023f9c99a91d3056e425c81e847b0a7e16d4303903108c6128c2b391170f9d3f9e1498295050202d477f4fdd9bc20c2418784211012) (q (ReplayFast.packedGroup 6 0x3fee894842d01553fd675f81731f093f8e35283969fbf144c24c47958cc21a623b7c0ad059a52ec89441518ede1e540a84fdb884a107c35c4fd18c5e190c18a831b098604227dfc7d325f13eb611593ee9f3f0c5c18a829f1f3d0c1e16e83069f570a942004fa5a3324b227d1c15703113e864bd83ab13213dde2ef85608ef70f0c1d88c1a83b71dec0ed4d79811a3dda14cc2991af1077e0e4803d807a077a7bbc0431eed3e7e36984009f3b0a6c6bcc2491af13e4609581311a453e3616691669eef0c6418d845924413dd627d93e09ecb196c7b1c3691e9b0eac4d1c9a30f893d26317864309852c4e58983b716053d1e1a4835702813c9e154809a9e4b040c1c08108873b033c1ce92d097f715145fd4eff89b23bc631d92f49d9714cc2bd4eb98cda1912756d3050641202ea5994890002507c405426184c24ef42b182029cfb09dc9124d438092350a738c24b0aa64b12736c17f27553996404830e9cab529c2304e53834602ba725d2890a4135360ca8f2509ea35326d4ca570b96293a6d3c7d90ff214226b1c4fb0346057a6b0c1a327b1357e06792d09ab7447491f93ea9aa70a740bf80a09a930de41194291a2261f343b0854509360a44a304d458cd20cf22ccc6850b31143e25186e309a2143a681c08b0b7207248dd4d018ac6073c92d847699c3020c1a69356903f16e440f928c99531344898923524d9249e49381d7126d038601e8175063e03823fbc11909b91dce0e491ec83bf0c7c0ef46df853e4dca2fbd3350bee1fdc12486df0ee636746af47739002340a36fc7730fee4a8409b8135049201149b686df0bee4cd423f91d310020b146a9857f285a357c31386331a0233ac2ac8ca88fef4cd43fb8ce12031350e14e942e99c31fdc36f805b266a33846a48da91ac634ee94d944c99c3369c6b08fdb2899207613d92f28fef1fdc3b9804526da1b7c02d9335011e338423f84571ab620746a4867f1a8a32a469d481d8c6e350c69c89470a7e20726a4cd490fed357e3b9805b24024d9c09b921c9ab71dcc02280411abe35248e99241056e09b4a2694b31ab5357e020912123a609b415b94b3289a35626a4c77323a6267c92082c925d133863fb87730dbe474c4cf847f24820b14164845705fe33846a48d47256933863b9936d266a0b142bf82c9008a1b7c02d808f19c2366c9744ce19b4636144a38543103b159c4ec47f7a66a17dc3fb805b1cea1b7c7698ce122511fde3fb877326da4cd423f91d3058a15fc36f8457056e17dc40e8e6d1ce232a62b3853f0c0e32aa40ec5b5222651343e78e7d1d06207425185670c0e17d23fbc77326da4cd423f91d3058a15fc36f8457059217dc7398cff1a023aac76692b50ace150c18180811abe2a3a285c4d1032a142c27a816b029b1fd43fb87670fae4f6c0a64773995220043b986df0bee4cd47698e550936267c23d818d1d5a3ae493f8e6526a251747654ca999521dcc99a90188ee732a436f847f0ee62004920927908f609b414e8187257e405c7a8849b007e52cc801900d28ba40723b9d1d3058a0adc23f899f0dbe17dc99a8ef12542092423d81150afe4d5c1c78e53093616d43b98e511c9614fc30384a30ace17d4424c815102e1f243eb84630002433a3b9c5f70dbe11fc778824908f6267c950811523a60b1499a857f26ae0e3c7298387031a1dcc01f849b1dfe2124a594eff9d6a3aa4a2e8ec69ca7267c0c68e531d563adc766856724fe398c9a88ec909ba13445de4ef1995217dc7374e0784fe417a654cca90dbe4cd48e982b72186513482a4ce5853a0c22654cca90086010436f805b248249e48e9847f04da0bfc14e8165056e020c0938ce5296651348284ce580823e1ca5f8ce508ca150c85e4d5f838631e2672c7cf0f9a1e4c3b0928d01ce0c7c81d4ce1a8de3a1a654d1d3056e1b7c2fb8ec1289a3a025fdc27b10592c666728ce306c91b7e9a685f700b6474c05582c90dbe2fec23f8d5f04922c646704bbd977a329c2cb8ca897f71b7c02291d30592016c0558bfb04da4d342fb808f03a211fc7028b19128e33d49594e0588ba12442f293750bc535e60238de09aeb159c342860d196d35363b387f50a192fee9a685f70dbe474c4cf847f056e0b246af82270492094458c8bfb1a9a33846a981c9251a01042a192e6963301149a6933525be067c7788b189abf1b7c9a685f700b648049b3813719e633d490e4d5380b633ec67e921c9a9b474c16493351a0a340c9594ce1a3a60b246708cdf2565352e02092c725192fee8e982c919ca338c95947538c66073a36fd34d0bee4cd44cf847f031a11ec3a986df0ee74d447278eb124fe397236fcec31cde393c7588ea71d7a3afc2a186de8ea73efc4cf46df807e12fc268904908c918d60b58ea082db05b47dd45f7840211fc3a980450c6a1b7c124877304da17dc6f08d5f25391dce36f82490c6a1d4c022847f0402127401d8e07293202643a687cb08c614eca1b8d9b25391b7e31a875323a60b2410086df25be1dcca698f7525651dce1008635266a474c15b847f0dbe4d4477f92df0ea60b2424e803b01321d443a687930f965354a6b8bfa8dbf080431a8d75133e474c164875328aa080423f8635093a00ec36f819f0ee602647f18d4717f73524959477380b60594a4c933d1b2e366c90e46df893a00ec77f80991fc6) (ReplayFast.packedGroup 6 0x1c1c96c91592242200416f80d7011a1aac3548b59168e1cfc3258689107a209459e892524920d341a5830d09320b7447585eb0c392cf61ba864b0d1220dc3d1883d104a1a7c16f8b790c3a17ac5a2825125562da40eb841328862cf25a3c6390c52012495d88010ac12d1634f863916ba104ca2189b1168a43645ab473f91ca4caa0d9c1bd144e350c02492bb0db61c1c96c9159013a200416f80d7011a156c0d986dd0a462d540d5873f0c9619345a380ff16ed2d562fb8a668e7f0dd440082df011a1cfa5a3cb6104a22d5239fc6a90d5612644758c1111c906ce02488011a864aec31486690c56191c316855b037a289c36d870725b2456416f80d7011a148c39085010e7e2d1c0d98c2d04a231420d9c1b30b2e162c6078b61189e2e840d590d3281e2142607c4130e0e0b7c12886a516aa25dc61781aa83670dd438382df0d1220f4412861d0bd617c42f681c30366304c9998c4e8367104c38382df04a21a946078b5512ee293c61781b28e7f18b431492d91a86012495d86db0a46140440086690c56191c51383750e0e456416f80d7011a1cfc2e38b79182316446088c1ba6c61a225bccb7904a225ec24c4c11a93e187a5bcc99109311cfe6a1804925761b6c39088010cd2191c38392d922b20b7c06b85eb0e7e20d441e91d5104a070c60890150c3a2e6c60d81d716f130462c8859516f22e6e206825118761a94192473f86ea1a244ab859103862de41288b9b0e7e294a5bccba50e7e29925b2d49f0a86405a5a3cc3304a23152533c6ab0d524c22513cd4300924aec96c80d714ce1b745138d4300924aec39586da967b2cf417f8b4696b302ac00f932a944f350c02492bb0db6148c38392d922b2027416f80d7011a06f40e18b65182206ac513914101ea2de47b28b5898234cac00f88ef11063fec85a4b65932a4caa533d1590db6197460881bd03862d945338523022a06ac0d685f7270d3046334865d0c5618a43168c370db6023460883ab0e4225f42068c3f0a461a942808c2f035606f45ac4c2f8e0e0b7c24c85c70bd62144a1e8583281d304620686650cd2197431586470e0e200416f9091134630bc2918721211a30fc608885310b21ed43a0922f087a0d9c52a819516b206ac08a8c358bee0502608c40d0d4a3e5c1928c110bd6181c2f694a5186a11e486c49a386d2268a61bc6db0e0e456416f94770cca19743348cb118b6276c61b54778db6023436e872b13f64caaa30c6dd22ff18e42b049db86d2276a7a6c5a52301276e3e283ab22fe276a4d8c5ed287911d6a1e84338bd64362128c3750c9e3d32121c5f7035610cc12194772629090e1288243108a45dc4d8412391e200b423a812309b9511635294438be250f6192861d285f209442b54278c3a208c40391990ada188c344541fa12a3f5c1ca905aa113454c21390888a6b087429a81cea80b075c80a53f383ae083c9be53ef871e1a7434c847f0c5605041af8117039e03ca71ec1811c794fae8a983a1019e13fc94b53e186b20d2c12b53db8c0617fc9ecc2210af94e869c390b4a6eb29f4517859714fd38f61548e3ca6df126ca2142cf859e484a39cc807104503269b1861c80a719dc107823304721ea401992250392014c0648738a6bf1a8c362935f23a149261bf8924a48b52a486551bf8bfa437a8cdc31506fe0d928b5c4230361459621792489cf7167c9224e6b83da0a224afd0870d8642a249dc93b07660f341e58b0c927724ec57b83d1183924ee1dd83b9160124861e683bb183123f632791bf259123e621e919b25910bc68b5916485cb23e417888fd05ca2452178c2f105c2257a47cc93b11f20ba44904cbb875a0f1c1df8c1c9917499465d8cbd19152f7e8488bdf1cd609ec73d536d869a4dae1af8140a6cf08a49a7c22f20294d160b98f72a04f4d3c81352658dc24992960c29727413f8e110940480ab09bc02a4f9f819e4b02581c65b160521e620c8fe2824b11247cf405d80ba049225ac37910f1047608e84b4a52f024494b533f8d5e126299ad08d25ff148c84a5065832249fa81dc6f10bfd409e813903b04e6419297ac15709314ba642880ad25fd4b9e15385e2a4df0a1c0ee4ca3887642523a2c0750e8a530264fc1e324dd327636b8715150131b664e8c9f18da1c646514c9f8e161c4c6354c9d993a319c3868c9e9fcb0a347f252dd85ee2efa968c9fd1d0143369e190cd258f181c2b385b5094617d238ec6130e394b1631f84c2a5675114101518d8cca46342b041b3885a06ca957cffb05a93d261498f49284d4a8625f8e4ea53b527c857529b997a32ec936ccbd24d9499694d8cbb197a499294dc70f0e261c2c646526d8e3232fa65ec71b0e2232f2932c70f0e12322265ec7171979496e1ab864309b12fa6387871317d1301e5f38c070e1a302291bd36b0a7e150c73952358bf20884765439d89fe0e72910c9e9246a44c2904c17f23d147ce0c0913ea3774f8c0d18f7500ca505405751b58552459e3699310a163010c8bc508b843a14d42be505f8bee445a824c4a909a248dc9a350378b2e4b2208cc11908e2050425a857d00f201f410e802ca0670e2432f90318e621a6280ec0d70275403e38b943c97ab0c84982823696070db406e80a68527189c14943c597aa0f145818af7075a2be2581c3bf07662c0a806c115022e02aa801c35f267d))))) (q (q (q (ReplayFast.packedGroup 6 0x94461c876f81ea070c54f45278e0e32f429385248eb70dd438d80c88dd706cc327864d03861306024809d098230ac07a8a808983012404e914101fe295a121cd4300924b6489082ff21120c0423c85830366027495d880105be02346448c4b176e090c646837908fe13042f586eb0192193c3268c2701fe31aa375c9b70e0e1c3c2928c910a4f17ec7ef44c1976e3234644858301ae149c64285b1041e1bac2b0862d0c8e19ac3368c6b184e156c53a938918ee138494088370fd21302375c3790ce626dc31f862b0a62130c635855b14ea03d49c4938701e6309c63b821f09c20b7494080a910822dcc08887b08ab7193403984e7232d149e2c180d721b2167c31f85270c5631fc2618c6b0ab6309c07a8a7500e6139c71285451be5156e325837903ae029c3d387a30ff620dc2a486890c124062121c1b30092448418082ff176e350c40082df01ae0a24613836b0b0616a42d18c7f190a19649f941b380924b648908d432576200404686db0a4606cc12186eb014606ac2ad876f0db61cbc39588d88ab71b6c8d0855b0eb61cbc05181ab061a4c8446ccc17014a2dc23adc70722b20b7c18082ff11b245943ad8a270512299c5a38c7b0b122eca533c0a30356299a513cc87191e31245a38a2691b31c1c2f5872b0e42321c6478c49176a31f435284190b2650f23adc0a303564ccc6408bb118f22db42c989248dd7012495d8d432342090c0d986db0a46448496c8801011a1bac18082ff0ede156c46c875b26661cac64148d98db6156c46c82df168e2d243adc2cd0eb52d2636d870722b245943958c8f1892289e2f68a26968f16342c28bae91b31b6c3958c868edf1b6c23c858306024684383915905be1cac390876f190e323c624841d0d4a26c4a1e843319051bae12181b31a86012495d86db0a461c1c96c91592242200416f808d0dd6160c46c872f0e561c843b78c83190e323c624841d0d4a26c246ccd4300924aec36d85a70e5e0c32375c80100924aec6a186db0ab64b6429186eb0eb73bdc397872b18f91bae2fb80af2252047c39781ad22960c32354c58d1789090e0d98d4300924aec36d852322424b64400808d01261bac2ad86a904861b7431686470c5619a428085c7271e15e446c875b168a3bdc798873f060a31ec2c58c78968b4794894475b8e0e0b7c18082ff0e7e44ec344883d0eb6031459fc06f090123662ad80a303562cfc05181ab0ab62d1446c90be967f0c0417f873f14cf40544928b3f16d6075c5a948d98db62d1449288d90e46299c5a485ef16d92d1639f830514ce162c2c88c7894cf2dbc0528c1491b32364828424380924aec6a186db0e5e090a46cc925217e0af446c4925833606447ea48d996a22d2c2f68b4c8e7f236439f8bc30b0e2f2239fc5950b1e32aa121c6a91002012495d8d430dd606cc36d852325b24564890808d16aa06ac39f830d24921a9c318824314cd1cfe04686db0d4e1a7c31c88010ab61c1c16f82ff26664cac4dd89af11ba26ac20e88d913611aa637586830366350c02492bb0db6148c96c9121100202343978721282e1cfc36e863b0c7a18e435586a9239a4f6a39fc6830db61cbca0b87210bd6156c383915905be191c334892505fe090c302848104324c6412e81ab0e7e0d9c5b78b6b0b220322492d13b124a31ec6128bb3167b1654a0249258192165c2c88bae8193032434448d98b2e162c2c88bc08e7f19a432386830db6505c2f5855b0e0e456416f8605061a0864121914d04ba0d9c46c873f0b2206e453748d98d1220f4412861d0e7f06e453846eb8d0606cc6a1804925761b6c291870725b2448440082df011a160c23c872f0e421dbc39f85eb11b21b7437594ab0c091bae17f86ea91b31a7c99589bb135e1074a1e46eb8bd6160c341862d0c8e18a433286690a02135c2d8913b0bf21a2424c8835137626948ea841d0a0e1baa39fc08d1002012495d8d4322424b6436d852303661a0c3b7818d08f22364057873f05fe0b1431586651fcd2366046880100924aec6a1912125b21b6c29181b30d061dbc390872f08f2160c38382df08fe229459e86290c722364a308924967b44b436e862d0c56140426b85c70932269427089a091b31a7c99589bb135e254420e9442914b236479180b91c0238944528df291b3389c05c8f2a8edf1b6c23c91590e5e1c84a0b88d90c5a18bc314862b0cca14043b785c7124a126400f88dd225206aa3b7c5830e0e0b7c2f5876f03562dbc5af8b75144f1064352943c91b31b6c390872f0dba1aa446c860326560b340d588dc91b31b7434f86390db61c8439784790b061c1c16f873f03562dbc5af8b750832510ca1e85ed169243645b6473f8dba18e423c932b28c2007c46c41b39a86012495d86db0a46289c0de81b31a86012495d86db08f210d4341941725b24564890880101ae0234390873f03562cf436e94610c724cac00f912910a2249259ec58306ea1c1c316862f0c8e18a431586650cd21404344883d104a2cf42e3876f859a1dbc2d38604967b11e42c1868305be2de424c861d003e17ac46cc92522511cfe6a1804925761b6c23c858306ea1c1c96c915905be035c04687210e7e1b7431686470c5619a42808689106a20f48ea882511b212642e385eb0c3a2e6c5b148d991b2094446a492585fe4ada39fc375086a350c02492bb0db6) (ReplayFast.packedGroup 6 0x2294854414f8bee38b40e480af2252007c29190c50a2a10e48548499026216cc0e2945f04d5052e1ca8191094a01640a790c308c2148c15b90c50872052c8544461a6d243b4132414f8b724ae20a5c191091609ac3c787910f961f5c3b58775268e053c0a581c50906000c27184608917122c2d9814f0c021da42b287d725f115a62b4856b0f551db6286905304da299c3b6818d0322428c4218f3294cf07241ca826d0906122c13590a30f1e1f2c23c923d21791db628681c9072a02340a7876d0f261dcc132826b056e16cc85190bb21864e3c28986028a1b200480b44878ede012495d912104da2004829901727d21d9c3fa876d0f2613d40ca839503921dcc132826b056e121c2d9850d0dc2180c861450b8942142a514d48528c51dbe02492bb1a86424496c88011f7640d47fc876f031a064478c946f015d1dbe6a18049224209b402992bb2122299c84790350b6e20047fc9087145202740b28b43211a148c23f90951c3200cc098882d22261c643b74b439a86012496c92bb2122299c7dd908f206a16dc8438479210a1284268849b24b9299e6a192d91f7628a402492bb1a86424404e8165224209b44008a67210e40d47fc9085008216dc0a6882d211a184c97f4aa381723862533ca2900924aec6a19091224209b440090351ff2126c0e48e57045a11ec70c4a39857a43320a6c4f5032a12840a694249453012495d8d43212220042a28ff8944f17c406448318bee278c240940f26323fec162883093c7116424049dba12215047fc49a38102452a375c63f0c7214020d9c0332981014e0298049257620040d9912104da4b646a1808d0dd617dc22b88d91966278c4ed901513461d6c2db905093c73ccc78189e31de9276e4d1861313b63e647d489e38b6e1d6a4edc19116fe22140d58c530a4642541ca9056934742447e7819116fe414c442839518a52366a4f8b6521791bae136848108b21bac98c82c9058a503c42187e910635154293802c8fd34c64162940f10860b34038c5190a2a11dc765938e80a706cc024912104da4b646a192bb1002023402980710a4611fc37592df015e069c28a8b450b6620c43ad88851a7a37d48048f991a7e3f843f48ff8914b10e409881c4906302bc84888851c5a366c6cb90a920a63f3c3f4d0d102620e54186931d14d11dbe8eb81c48dd71bac71680b91e651bae09185b70dd637d43adc04129591bae05c8035295a3bd2091cf030172380a08bc62922fd03be398852480e34b640d98053100201246a19121013a14c40d5858305be023412181230bd611fc2928831074a01c4182844b0e521cc430286eb0a6a167c0778141022e03ca077c5830eb6187441191990fd21dbc07f916d01de191c34347e9970606e4551476fa5922e7c4ab8c308eb72e040dc8a9e80e30c3403882450b4e23d408b85270c0212440794531815e44a408f8525035a108c21891690619048e40080492576350c96c809d03664484029824305be035c04681ab08fe14944528123061a16bc12287332512149c03880f511ea045c0798999136e25fc1288a0480e301c48f345278056073c31f86390a6e52c2091c5250b060b7c182844b0e521cc484486eb0a4e03bc01385350b624f5c298810726d6073a077c58301de006c09181170281149e89a86230b8e485424c41238b06048c08393d70b6103be079802d01de23c429384c08dd7282c4cc896713fe1064a2246238c7e18ac26141238a4e221c09184c08a4f06e45a78b4317062dec106855a89832a8c54084e11515090e383852480e306f40e18a2880a720046a180710512090c02492d922420bfc84482b7036609b406b80530e0e149404681b3048620046a180710512035c02492d9224209b404e82b705fe422402984c10e0e11fc2d485270c461c4c5e78c5d13fe32cc1d593ef03ae37bc54f81311fed149e144851b0a26149c4f281bd11e5188e50593ef03862a9a293c42f0dfe18a435791350d323f7c1c78029020d13063838c3912fe1c4c2608c4080a70b7c2c1847f0b52168c29386eb00a62ea44ed8bc680a70da41078053081a188a375cc5913b632ba029c369041e014c311cc530cb24e32029c20f06d20c441d587c513461f043de86230c42196440387850f660e5c4f1856d23a216e40294527837a070c5ad8a57022a4ca2038c2431a86012496c912105fe422418081b3013a4aec40082df01ae02340388c5f0a4e1bac61e80f503862a8a375c3ab1346191c32c865b196a328496285608a4f28143839265197e130621785251fbe1abc2fd86fe80e3012489082ff0486350c96c90890366027416f80d7011a149c0388c5d13fe1dbc61c82510e0e32f4794842f0dfe1abc7ef407181ae0b7c121871b00924b6404e912104da06cc17f8d4321121bac128840d06ea160c0e184c10c9a1d6c344883d10821e1c41287410c3e10f446c87e900e22e7c07a8a3880e301c4020823a91b320042a28fe1072a3e623f4c5b528c91bae38d83750b06035c5d486eb183a193c964875b107a20dc3c387a32556075c629859f18b2083c2f6823918c201cc2178a69037a2d9c3d8c1150a3606b2375c0f5038629a2293c2431a86012496c912105fe42242c181b3013a0b7c2f5852718ba1d6c327864d183a03fc62645278bd6090c2c181b30092027416f80d7011a1bac3ad89ff0a4e)) (q (ReplayFast.packedGroup 6 0x9ac56f899715e2108416e94792659265e05282631e0115b6403856c8307245407a818310024f1209cc381027124563b4838102f203ac07a8e09186a06a2109c5f720be39120b8c38128fe084ca47830882df072c101416d82de24540b68170922b05bc74f4871a46244fc9e2463590e2059400a8381028249e431a4871870204f40b2876907020c54075913f10e21dbc48a947e8c6b11fc31a4975841a4e5a4a1c20d1a920de432693948f6b391473087b51d05245670493fd035118d648a86351cc124560b481771f7924465988b350e1e2ce246fd1bd0c051eae3d5908e91af3464427c0b519f91ed61ca819115591eae0b58fcc802b160c1fd80148aef15dc2de806d0c051dc63b887ab158a162c56347ab8b2e4d823b8cac9165e163459641a9884606a22e1c84f1286265c1dc88be843f12e435c864480db19f4212947e802b00543b885c30f6a087c18481f907021aa40f381f7003201b411188d70d821eac19c48d7921e165c4ee47ab8f6a0ccc0bc406d8cfe1ed42c1838128fe108c036813d01d6521c36084590af901b603c8473015e01b210fc5c30ee21ed43b483810602108448c86a90cda0ce446f80eb2462235c10f947f1222165c2c78c5717fe1eac59549119222162c5628b890f562e8a488cac7174a1eac5c548d791ae24442c58915122e4a4a488c9131222085a46bc5970b1e27bc4f682168b871dc42e1891911ae1aa248cc4210cfe0884a3f48d78f6a170c3b8858307020c54336833901d6235c48c893f80f2050248cc93f12ea163448c891b252525d64fc89fb252524fe4f889f32525235e33f8be521bd170e3b885c3061106a60ae81a890e3108c70489a68b871dc400a87b50b060e0418a81e703f200644f086a90cfe05e43b686c108e615f42bf85c31bfd04e607a81388f5702541dc8ce6802b00543b8c7b5049249ea00ac8710a761ed400a81e706021aa433f873702f21b043b6807908e651fc0368423015d1cde29d87ab0ee105e61c0813c802b1ed40bc8015009a1cda0bcc7b50a76080c0e5817927160d747ee48a581ea438a0bcc53b062a202433f86a882df05e4727816f1cb905e60bc817090f30ce431680d490e325d443847b587024f5c14488790d521ed49e280f507024f5c00c808f0b060c0c18294d11dee2294048808f137a06a441c48a58b06268a43cc7b5278a0e049eb8019092e45b431582890b060c5443c830321d2331c869487981ea21c64de884b9176165444847b58f6a0e042c1884b01020972425d3c5070245b4315828927ae160c354857d08b211cc29a86c08f6b0e048b68627278a03d407580f9125a0a249eb8769062a1ed4246876d0d510576977815c90632c9c58383bb15b11db610e876c8f6b0d6400f848f092205843da8303060a178489f921d035220c44c6893711660ee45ef48318b06276c77b91fb111e029444d47b58d52088424885e10e7d1eae2ca8591122d1dc648d89fb0b26278239fd13f17f91aa639f8bcb19621aa4656476d84461b023b4c41f07020c543b4876d074218c43b8841f07421da43b691530c620e04226938b062a0e049f3852303611e6645788931156230445e865309c2465a3b8d21923c11da63b488de8edf33d40bb8d728edb1db420f876f127e454a3b7c48f27d51db61c0841f06721da631483a08e6f0e0419c81390cda3ec210bd29327ad084e1c0831506ca2114801821704261b0607c9060891b085c24643978d4a1ecc8ea887905724c9a15fc41505c6098c15f83970f6a1e6235fc5dd0db517ee24985210bf610bc29186fe8ad7171424c456989a2518c3ec87ef09d1152e24e84628a63445c750450d8b7a02b41668f8d26aa02bc30190eb0bc1137634a91250cba1782254c1ed24911236109802c8917192c2c88688890f1abc37e446f8b6e4ee216dc21505b51186047910c852b210c055806309b909ae73f88711dd1064e3808431035606c48ec811b02c1063e1fa86da829f193c96492bd106d048e09192690d9e15442f441238bc617942a8854b0529032e0658fed269e37d2065c0cb20ea08a471540cb845608b47084053809202740b280530ede032c361814f031e09ac2308193208211ec0914193a24209b40c9446190023f8480d8ef50a46404c27a84a909361232135c0490ede014c065814f1002448413686c304d5063e0a7876f00a6032c3618049224209b4400818f04d709ac2308193209e142c8214461a026142c804426b8a46415c80d8193872a072488a9338831f053c3b7805301961b0c02492d922422004046818f0326427c29190a483274b640248801011a11e43f48192831f09b42818193208240041ca93e90392483c99c414f8ede014c06586c300924b6435d8801011a3ea47e98f990a463f2c0a78eeb0bee37947e18131031e3f040c9c84308f220c20c7cfc30bee37940198fcb28c6015c3ea87dd0f1a1d1ca0e8075056e08b42988fcc829f3f0c05c8de508f63f040a5d349247e444a065c04925764b647e78049257602740b280530ede4484136905301160e54243850d03921db46ca8d9b1b2e366485d814b1e6617dc96f8e2d0066015c0a7818d031e064c057884b056e0b2416290c304ca148c1b284a30f1e43141b387d70e6e11bc36086bf019615a20a7c26d0392052c79985f71c5a0e54046814f056e235c2918771218a) (q (ReplayFast.packedGroup 6 0x65e1b093fc827f0a142e14119828e4d7a05bcdb31d2608b4734406d818202ec7214015870200540368359089901de20b839880db01dc2c183fb00ee0054036858301024512036c077112221c40d788790e7e0e04036866d0aee4f5a036c879112221c40d780770ee2160c1c0879f00da45b4315893f0afa116410b406d90f2224443881af00ee1e7c3b88583070201b419c862b0afa11ec09f406d832e01dc2c18891016e1e641ae873f00da1da44c58381127e04623cfc84b0031046619980f907020c543cf94870056158c08c88de832f00540cb45778b0607cc3b891550a5a15ec2bb91868fef17c4176943c80ef00540cb807683d7016c05841e38be24c9a0cbc72f08a501de1c0807725ae224443881af10f21e64211840b0e7e01b400a87691316114c383873103c6065c5738aab15ea2bc45758aef0cae20c455d8935106a475477993170a06141c2f68ae915da11c43fb41978702262c20592d703c607ac5838ab316522c5c59288a5032e2b0c0f6808127c107ae1c0898b08164b5c0f1865103d62cbc5848ab51666065c4188ac6832f0c4c339820d06f224d441a91d50f52065c77941eb8702262c20592d703c619441c081eb166e20c4566820d06f224d4174883d0f0e08e40378140906307b415541eb8b9617c44768857104a0bb430d41e3961a2ce45798b1f164e2cc459a86a50cae17c41928855233224d45658081028101de4488871035e21e439f806d002a1da40f5853b00ee22dc0f184530bd21c1c4188b0d15c22cc413185cd205d20c62d285d1204e3a522d2cae315ba17c447685cb285e186a1cbc3952055078e3b4873f10f2224443881af002a01b40f58077116e0b8c0f5876910f2224443881af002a01b439f8077116e0bb456e40778a76418c03b81e315c22b8c5698acf15be1c241cb884713be2b720f1c5e920c6480c8484077a0c614ec03b92030bd2424203bc28903a20e043318339131622545708ad715c6225c567865305ce2ae40f186c100ee097c2d28adb15ba17b410885cb24a907ae4488871035e21e439f806d002a1da40f59063122a0a244ba81f31062230c5674915a0c6262c1c0891512eb2bac1718ad8922b4f5c0f985c31063480c84885531d4209cc81c45c395c22b5c5718ad3159e2b7c55c86530e120e5c41a893483d7224443881af10f21da4418838127ae19b419c81eb0b85231e2d483fa8b87262c3b4889110e206bc2e1879906ba01b41c0814100f21e7a461cab905d22b7245bcae515e60eec56748a58c9a194c59a4871914a21c2457c597126922461c088c71121226644c8b4105da2cea44cc2e705f62d32448c7690f32108c1c0889090f31e6421187690702059443c88919c1204f243cc9a702ca21c63cc9279270d213e96b85e4907342440b58fce8f6b422c2be845d0d811e7e19980eb01f20c543609487091e12449e9821e8f330e0400a844c8e7f00541c086358842113223ec0ab05a5085e1c093c522da1b0431581ce8307108c0d641798bee120205bc38101d621e200ac381016e45b4316862702f2262c9eb892d051203ac0c18871122a18d400a82df0ed20c5410b88090416050403785f7010201e40d4879f08fa16c49c48919043a1e6439f86c1092e17823cfc5f720be1ed4298406b80d6516210bc0b7125a0a240c188710c6a005410b939105824e2c9c3847f0f37417c76842c192221c543848b32842f4c741c080b722da189c496828927ae05e40c1863505be1da445e88bb16162adc5978b25166a084c20b8af1014a085c160820b0eda0b0c2f78b2c858318d40c18179016e0a241c093d7164a24b459a8217263a2adc05287691616105c8b6862710e2245400a82df00da51fc59b93870be21c2c42782c1072a425210bc8bb117a1e6c3cf880710b21ffc4768b2d166e1db4036421381d603e4180842102e102de05b821724b24c741c0898b0c6a060c0bc8333044a0744438801505be050449f938b00de02042058425084220e410986c0909f17dc82f8e38907322ec44888c3113220e41bc820d04761e043cb82c30be222da10bc381131618d40c18179066602dc11281d101d603e4438801505be0504037808100f2085c3978213005a224445b88bf06f212d48ca823a84270e040a080f903ce07ac0e58fdd25f6213c10942178702262c31a8183066608941c0814100f2020422180eb01f2060c31a80150ed21cc439788bb16162cd4360821703ce2b7c0b883bb25f635da112c8ab27a622bc2709031117902de11281d102f203ac07c81830c6a005416f898b070202dc4ba81eb03e627c444988ab1346193448c9397041e22d24bac0b7044a07440bc80f9030621c448a8635002a0b7c3b4898b070227e449f8a67137a108c210938700de17dc556897515ce2aec3268379272a08ea4bac997128625d43258b16932f2af44cb8aa8955b2ae456b8943159d26f60b7947f137a34cc6b7946b1aa1299e125808103c6278c36049f9816e074407580f905be0e04182830103ce268c4f8c93f0059268e44d8893128622aa112c179066603e41c08315134619ec1fd85a90b5e1a642d188090282072c0b78079060208924d1c1790306245431a8769134527b62d8848093b74bec6c549bd82de51fc6778d6f04fa35424d1cb0b117a02dc07580f9070205042fb807903521b0455b81e70396) (ReplayFast.packedGroup 6 0x13246c384bf025e496c53b8315149a0c5c52e82a125760284520800f07660d541a9834906ae02e43b681ad02fe481a3b6c63d144a06f4535914701562a0c2838d1488df01ec23745c380f6359c24087e9108d15c664984e519310c6e6b3831b0c8218bc2e488010ac2014c03d83490c860d5c2b88cc3198a15140a08cd1099212fc0968a788ae3359c18d835700f6190431785c91002158402983490c8605042648d270ae20a747c88a7914fa173452045719f22172431e862f1a4e1b7453c8a7d0b962a0224bc08d0c8218f41a98357014244840078017015621440d685c725e911be05e8cd4863733cc1008d66863309fc14cc1c90a8a16dc24d91130eb6442c3e783b708dd01ee18c822706a60a642f583551ace17dc16e847f0c6e11ec40e834906ae01ec03f831b092e1db42b88b191a9e34dc24e923a8ae30af42e185670ae233a413c8d388edb445c67d45718ace33a469c849d0f15125e66e8d0d1a16345c24e827927e10c6e1ab8643053217ac23f847b09b60c64040807f00f60d4c1aa8d670bee0b74320862f103a157c046934d2482014c4a3826d09920c6c24b82bd1a12344477b84bf137d125e6a78d5d1016356218dc6410c5e157c4aa895912a621a4a4f84e3215d0c6614c85eb08fe18dc320862f103a157c6b385f706921a6c3548d17202a356488b82bd19f651349a68da2853321c46b386430c5e130c14c864106920d5c23f85710abe0c64679934d00a63634697876d1b46349c09e812d0a8629e218cc62f069211fc34d864106aa11ec2be85f70c7a0c6418d9497222e148c354807f00f6125c2f18a090bc10a6614c881d88fe15c214ccd670c8218bc2e4856108fe527c14c849b0bee0d541a4869b1b2211eca4b857d19be48f435480410f9e089c671877d10390a664388d670b92190431e862f06aa0d4c1a48643062a0a646bc924100a6148c23f8561053a132c34c86d708a2527c2be8d271932325464b8c9b21b61c5432488958b160322448d23f269121c66b385f7112221c468a8d831af22262438c89106ae359c2fb835303621904317864310e211ec6748d0f05324d34029819b0ac2361469084c908fe35fca4f84bf16ed15c66b38f9d049215c2438c8911ace17dc23d88709123359c2fb88911a2a225444cc0b519ed22566ab8299269a49040298d411b4209b414e8d2b0a8a072424d904b21192246448889506ae359c2fb83530362359c0cd864306ae11a426f847f11324d3467948999ace19043178559113233fc3b68d8d1b46150c2688b7c9133226445b805319da229467d48b79a4634b4452c4d10a7e2df244cc49b28ba361a44acd670bee3374029934d1a12346c24d945d1a2122461ab84691ace17dc320862f06aa0d2405a8d1d08fe525c2be8f9d0b7a17fc30082f122e221e639085e090e302d4687484b862e0c6c27d939c908f0d5c033885117b520c61aa834904be50b23e1c5c9055d1ed6932929b19211e7e0988a2e8f33150c5c3476d9002351a2e1c95b12ba251a2d2c1d1055915c6023942c8293052499c451d8a3a47620aec6010dfd03ae0ae80eb1d1d105e22e849105c90bc623f855e80331ae47e34015870204f400c866d002a0fac1f78381065a0504178839988fe115a178c5e508fe14bc2af42e58bca158215fc6a5057d0a363858b36850f03047584285850a39bc747826f1d010a16143828504e63f82143cfed04f240aa140c4250e4e115211fd40b1cba059c7274171851a05c207dc6b1220d006607d8018843f011c11f413f85e20a1c09f421384ea3a020f5c423084207aa0aec09301d602f47084119816a03047854019870200641fd847f028103e60ea901481d7030c0608db480f3527c7f840198702050400c811901f200541f583ed07ae0e04040807d00f2026c09e847f08f603ac10f843f0bee0c240ae89190d52462446b8895112e084a10fc3810ec611541ac8ffb0f6a0b920b8c2812055006608c8417002a0fac1f683d70702050409e808100fa490423f80eb065a0bc421f85f70612087c0ae891900321aa48c488d7116605c2172c6a9044b0e64749421f8bee0c2448c86a9222e48da08cc2df01f2105c00a83eb07da0f5c1f783a9070204f40a08455065a020403c840b0846109421080b1043e0b8c1778b97171e2cec55d8b9517222e345c986570e12174408c421f88fe226405d81b71dee2b6207cc3810282020403c80f8827f09d473340f9802a0fac1f68381027a03e404d832d01d611042248707082e0f5c1f783a90e52087c2b886a905ca0894247813f0ed24cb209fd015225205748c4813f0b863a4a112c01507de0fac1728381027a087c19685710d520fb407c809b066203ac20b83d707520c546af9189044a00ac3b4879f0b860bc45678ae10b4a2b622e1d0150b863f943cc4225892e1ae40168fc7044a276a172c7630f860b922b8c015066203ac07c83eb07ae0fbc18a867f123251fc10e8495092e1ae47e3876c843f005419880eb01f20fac1eb83ef062a16c497d891928fe15c410e8495092e087c9e9876d8eda0b943b14497892e4f0224ac495091e00b23cfc42126591e661438ecc8ed335ac0608cfc8e7f3f941784577a7c2115211fc23f02dd105e00a83ef07d617a207dc38101f604f21ccc0c1073104fe09f8399816a3c3a10bc2d5015d06be67a80bd19b1)))) (q (q (ReplayFast.packedGroup 6 0x41ec5c08b7f137a4254145892f03da25bc3dd8985076e1b6c4db47bba12a007c3dd86430156299e05d80c31b9d1eee2478029114e0f3c3dd89b6937b299c5bc42a38922123c015801708a64f1c15183ed07b60fd49ee8207070a11541ae8353084a26f435c85551f8d15de1c2857697070ab4890429990020a625c0cb8105322d9c5b88e3697032d9c71b880116e12dfe5bc8b7f279642525bfc801086e41ea5bcc29920f62d9c5bc91f90082126c2a291130f9e43dc0618e0c96f32d9c0618dfa85332d9c00b8053224209b414e901b212a04ec14c8f931c6e42dc095831f097e21ac43a866f06790a6614c8e0d05223da25b4c22f045637ea5b3c01724822da484a9179054647cc23f90c108ae2de4a4f8b6696f3131458989be96d3490493c83a916d241ec9e6847f086e02ec5be8f3d133e190c4c2941f25b22de25bec45d08b22db417d8b5f120e26cc8c0858b13552dee4b783b713092de62628b1313412dce07b84c496d3490413692790922117400b845900a6200495d847f08ae2de417f9181286618045bd8b7d16e62da48034b7d9f263dec4058f9496f3007c00b847f0752020c897898b16f62de47c98f5b05323da25bdd0cb202a0a6482d4b7988ae2dcc811949f16eb2774487859713c12dce18f854312ed2dc6061907a96df005c89083f101392db616f909508a610dc4d74b6b8922154c9734b69a046202c8124b678a86408a5b2c2ff0c011b36248829f0d992d8e1bc8b3a96c326dc4bf83ab13311a1e326868696bf005c00f93ce96ab19942ac4b13a15a12fc7c54b0d89c2139c43b456b914e26141de89b683ef023c27c856a83cf079c0fb802c8267043c1bd84e502661a2a57fc34f1e292bf657f8afd0e2a2c02554cb130d570eac1e18b0c8d03131425c41fd853617920fac5531d7d02fe0829475020100465b08aa90bbe176405f8b5f0da607f402681f500960044007938f0d0211dc5a0818b0cfe2d54355915896c3154c023848095531cbc5af46ab8d562aa25afc525008e005c008800f0aa6176405f8b5f09321204288847696832d040bb81751c9d1cb656c91550bfd1a5e396869696bf19fc00b80110bb2126499584f70aad2d7627c855696b715f456c93bc96b3134475a4b578172392205fc047063602fc66a4b55878a0c3c45b9062922b0d642be919c817f027c05f8cf28d031a0435589149557041c555828896a30fec8a78106969f157c14d8558969b0d6437b857a80c30184111857c969736bc1008df8957b0e2c55e47f788361fda5a4c36f09152d0e06e836c96834d1474f4b3ba87608ea59cc66b096312c42614b3786f20dbc5cf4b35884610840574b338c9a528a11bc377046e4c145814b2d88420c0c22a42e18caa074c190930505c12ca62e6909089930c8426490d69633107c7884b118e320be421e4b0b82425332584c36903ae1fa2583c62d287d2bd608b8af38bbe485a254c8250c3d125e0aa8429092d0fe61fc84a895e34b2416c858303a20962577c3e50c852bb60f693b695d70e14182844c95d3103c21e4ae786fa0fac2264ae5826204ac8c7868c92eb0e1c7888455075225d239cc5ef0ffe1ce430e4861841e08e2170c2e110c12b7e94580b086db0db411848b39126227c0eb88b295bb19640eb8bd495b703641184ad98bfe08843014ad1853a4902567d08b0afa11740164acd8b7a17fa565c6c90bc1209e02092f28e7f474c10a911e827f04fc39f8e85104e39ca562c3b715a104fe39f813e957b085440e4abb865a0a942044ab5869e0d2c0d84ab38bb21262556c34b069e05540d64aaba98a040a554c4fd0aad299e1518a089423124415486cc8bab16dc13d85d48f771eec8ac4a09802e448247ec36f11f927e6248845d08b615542cf903b0c891b3636685e493e3199c26149df8d921b3c7e349db8e1626ba366c6cd0daa3f1a4dec3590696097a4d1c5b704ea4bc228fc51f2749265e3259392931703d49e244dd8b7a13724bac7071c39256e23c88c292a71c9c37f493f87e2114248cc4f709312456259855691bf3fec0d6481f8ace0ae440f48d78c0614cc2be450d859a4c6428648c3853639c245bc8b705f60bdc58848b7958e0bf455f48a5957201cc50848998622104487a87e8910b107c39783dd08a11c7e38f930e90e310a408a851b248e02b40d8469787121a5a3cac3890e621e52423c42d2459207621694208fd319541e183208edb198487e474f8cc61d3a321c155110918f633183830675170e18293cc89931fec3d3449787d24b8a237c103020e0cb40c4431b88de33cc6b380531a4e359c18d849700a634bc150863d1f22200468f862f0c861324046835700f60d240a08315149a290405c81d303b234245178a790b5a170a31ec46f00f6359c66180531981125e1ab807b06920504237831b1ace18bc1aa8643062a035c264849719b6334466082a1097e04b44008a41149a33140e981d9145e29e42d6825c892f18bc32180d709920d5c03d8349028211bc18d8d671b0e12fc097849719e618bc1a485230d3229fc3b682a10142367c53e863d0c5e1c5438d8a8114d60fd436c476d94fa18f43178c9d1b55125e1ab807b069205046b3831b08de18bc32180d70992361c0978315097e293467988010eda351c05c831f1a36424414e84968edb359c1ab807b06920504317864301ae) (ReplayFast.packedGroup 6 0x4e438c845d08b22cb44e189dd174a438432989d113de133433c84ad173614a448b925912f60c440eb87e90f421e9c3a187fb0d7a152233bc1390e3210d422e845b08b2455c32f859d21fa2cb44e1891710fe27bc5d2916f0ca60dc433b820f13a226440878313081a0ec43d487a1239225ec5ff882a837731e409c81bb165a4dec5af85a31df106ee63c81390e322cb44b088eb174a274433c81111132277432f90fd037621fa44cc1390e32133448b925906e208344bd81d7113130fe22d8c3e98f70f9494447b188621ec25afcb5f13c531e609c84350e2d31de33784ca98d7270c06f897a93b7276c4db4c618c7a4f1c3a74c5f90a206aa380c48f00520584380815e98b7199c22d84c298b3138443993d31349315e22e91b298ab16bc1024ba588b611645d24c538e2e04e2628c45d03a607544bf89e7189f19b42b04c4d822a146c0d84c41900618244174c3f8cc2130a61ec45d0cbe158261dc45d0ab215842d593dc986f27ec501870913fd30d6015801707123b9214cc02b002e199414c4c3387de44624cbc07309ca265a618c491185f10846634c2d932a1c544cc4c2b8b9624da436c17b02fa1144436841f2805307600b809c982f251460ac9410e2a24f2380c51b0e013046248845d08b224543008c1108a1304e309893d0ba327742e889fe96eb1cdc5ba432f88ba00ac00b84570ab20cbc0ff4b8f88ba11641a683850afa2e3a608c34d0af9303e38789e0868325ec4be870f130108ee4e289c30e1e272211ac23b068208d2493c92703a607544bb4bff8b521c5a5fec9f113852f7e356926a97b7169c3004bcb8862458246dc38d11b52f1e4a882fd12c12f1648b870f11c6246a5dacbc1176a24725e0c917070a26ba5dac71512352ece22e8459135646044834bb188ba11644ec9181121d2e9628b84d6974727cc2c889d8922b124422e845912292d160f882588b1f2d142c789fa973716142c48916972f19f43538fc68fd30da43f44b958cbe157a5c9c9f30e1e27da5c8c779171f27ec4f7858f8b1e245a5c6c96112ca1c544b34b898922179418087169703117422d93dd0abe499a5bfd38b06b604f2533c491091e0e247ed84508e2f299c4ff89fb0e2e26ba5bec01f060244a25b6c8c111721c5445e4b6b929224f4387894096272c4c389871b140d2da6387896a96cf16a45024b2d965a1c4c38c8a0a965b280c38689fe962726ec38789b294cf299c4db87151365299e38d8719140926f69bd80aa851726c449c413985163b1409c80bd1c611d9e3b3878d1c0d04e64de8139018241ec00f801708fe17dc248802b08b6525c70285e5049226d418781ff103600548d5920b285528261c28b2c937b0a2c762413985163b1409c80c1017a41ec14f949702720a7c2fb82011c6d209e24793d30a411e6e1fe84910056005c2d3859f256623a23a6d1c10bc104e65048b670f361174413845921b20bfc3bc813920be1d3405e8e348e9b04e45b3879b04da00ec24e909502ee02643a687cb275212ec2a5853b08ba209c22c90d905fe0a2c248802b002e00a42d89259040a0acc2f09183020e2c4a3cdc13916ce282484a826d0516007c8948b6908fe26f43cd87790492299a5b4c01f225204e488b8b578b06278a3bcc58308ba1de448985930b2e27645b489f2904f2d9c504849108ba11645ab8b6d16d6209c30091810afa0d341ac94b4904f117400b801f08b20bfc163857d104e44bc5bcc08313c52dae09c8b6716d6007c5bc4b6d8272007c2c18b6d16f344a488b4b6d96ce160c09c8b6b859a445a5abc13916ce12442b2921b0c020bfca0d813916ce282488b877988ba162c2c6858512362da4487413996ce28241458491027211fc7688b5f0ef226f4300882705fe2d162c5858d123526f622e8017003e11648c0857d01060d64110938b0619209e248860113e60bfc2cb89128ef32d9c09c847f14122d7c4de828b0bee392402c8ed104da117422c8ed70af2202c86785671daa1f544f9829b0ef2165c2c88e89104e39da09cc28b16ce282484a845d003e11646dd8b4516d602e472491290156214486c937b1dae070c0e08b570bda22d443e8aef201a263c09c83ab12f12d5e00f80ab118a222c577900d133a04e41d58980968b0a2c5b38491091e00941808b4516ad2dae1458b671412117400f84590172392489480ab10a2436476b937b135617b44dd4b698cbe2d3a5b3ca0920f60bf4060845320f60a2c0618dbb08fe2df47684a0994122db483d4a09a12a007c50491290bee02ac18089af0386070443f88b9201a2bbc09c8fa0941342541368a09222e525c14d8a67807612740bb80b501323beca3d874c94130a2c00b801f1c9202e46dd847f0f362d7c50489af06020c144b08083014a4c744754a0993f611fc248845d08b210d40e1887f0102245c18687370b1e27744f791bf16b526f614584591d5e02d406080bd1e4241ec2fb8e20854708642c042998cd20812145c28b05460a643ddc0172242027495d93cc85470a2c50482a1055241ec21b909485330a2c14c8b6b16ce124400f8a09054241ec151890727c2299c2d685a7225202ac2f0821521d62b3416a42a38516282415087ba8533005c890828b16ce0a84153907b04b6241c9b38b691c690a2e5bf8b6705322de4151828b120e1eeea27907a85172d9c14c8b790546)) (q (ReplayFast.packedGroup 6 0x1c1c4ab883d104a249c105820f13ea160487085eb13fe1ccc30d83010b9a2512493c9e7123a1a0c2ca80f90e0e255c41e878706f20b7c22e84591a9208e40ea806f128a0c0439990e113d903e64f3891d08ba00ac00b84590376029c4db8a0b060243842d88945040603e200cc4250031248632f8c3a8d570f0435549198b822b2a39fc5f70e7d226622d891890df0a7c79640fb8cfa03ea415c5f71c3120161e3892085c310d417047fd8e2649b23f4c4a1284906a609681a88a9700ec2a547a186f62cca366c38726ad063e397818e8d2f197434b451f8966147a33ac42528d1036635d80d88b870d2c7a141a5834e069201bc037291915ce01f8e5485f301948d642e1a4ca4a6a140c27d23b9090633d94168463126c12041b58066469a0d4c03f1e39064e06c81bb136e029c50582df06362e944ea8679123a17ac212867d0922259c3008309041a064c2c185730b46167c50289e706f2265c443938b041a0b7c1d4844507b20fac1b2899912fe0434189841515ba02e43d6419381b206ec4db80a714160c242488601003e2144212845d005211642be835f069a304449f83d9118206a40db88f2828f117422c8f4c821f075c4f540d9850219d40538139003e1e842128ba501b21c544e8810f046225ec17c931b13222db43808c1d028e21fc0da88eb26f6146c4288192828f2e944e882370f62270c47584e127aa051c72d42318272036438a80a705021e842e1887f174a274433a810f05c21094228867d05be0c6c36687e9046213844e18b730e021ec447581b716d908c61b783a9091e00a494088370f4608c406b813d26ae04ec80688eb20be02045b794cb1c82064472d47e98922123c0128583261202045ba832f052e115a2e1c0d906de04e405382810f422e9438a89d1021e19f416f831b0cea109417084510d9a0ea409384e50b861e8c41b92810b0604e4248848f002e009400f93090bee2dbca4b8083136a3adc18284571825170e1188b4301ae13144e142e181b204e405382810f422e9438a89d1021e19d41c3837d088a21fc4bd84e5210e0edc9448990821f04e438a8675014e0a043d084250376114c22a83a906ce0e1c1be8bc110fe25ec272810f23264a0460b8837279a1e8c56d8b6c821f160c5c740d98cea04e405382810f4210940dd80d9171a043c22a834d070a0e1c5da888305d201cc17042e988ba11642c1858f0afa27ca087c0d9050227ec09c80a70f4219d4248801f2252043c2e185e5292e0ba22e1c06f084a0c1448d807311060e1c49f91e1117a06dc47742e9802e305489085cf1b61043e16f831b02720a0406c8b8d13f619d405387a1084a19f42488017003e116408785e50bc21b34182845127164a241a6837d010626549aa897d076e18044f985ef1c35043e16f8139050203645c680a70f422e944e9867913f619d421281bb002e0ba460e8b6f224224fc98d85c327160d9c5da897d110631ec1068311021e26541db841521221ea4309928485d3007c06c9129292e0a0409c8b8d13f6029c3d086750922117422c82e90b06184c3068e471da6029430088ef0afa146c1af916a85d3007c06c9129292e0a044fd813909220db436186090b96173c4f08c171d8618042cf8457052e3a8206cc28113f604e405387a10cea117400b801f08b243844f980d906060c045c4891b0b1e305489085cf05d20db442889bc86db445c6dc847f1d990ba6037807311060e1c0a0900d222e36c206cc2810cea04e405387a1084a06ec22a8385070e2ed44418073050219d409c80a70f42109422a837d12fa195422c845d21c227cc0dd8385176a083c1c388830b1e0d9c22983a913f62f540e98c17279a22f406c836d0f4e1e1c17d823885c30a0433a8139014e1e84212845506fa25f41c3888303760e145da836708a60ea44fd82e9041a0b8411c8c170f064f343d188bd01b20db23d0ca070e2a280a140c675071219ec053845d08b20a04533845106a60d64212841f18623f1c92c8981133a1604323865f076e133435e42818cea0e24053849107522d7c26685a30b52496434c8c350bc2191c31486bd084a0a044a9860124360c04a4b8b6f1cde1b96493890f1202076447d46bd9406247c4fb89eb1302172c1b581d7099119de106820f12b919d662981bb0cea25bc32a8139135e2d7c26685a90b06168c48389a913560dac0eb820f0b9614a4980861124a919d692c8c528caf116c07f8c768a932414039886e895b12b444b83bd125512b61e883bb1145029e09c86e1014e04a461b42f986fa107c1eb845080331244247835d083e006211bc45b103504a6387870b1409029e09c802b002e0be461f812924b208dc4bf865b014d08de09c8c3f0252194c17c802b002e029e89990330b0613342d18205014d04a64e3870b1385029e37084910bfe04e409489e713fe25fc48e89f506d6075c2f6882f2022201425f87a3014d04a637084910bfe19d438586a112f6277448b89ef06220dac0eb8529041e04a49e989d1095a1d0c3d087fd06421b0c2a4412992f60dac18884bb0cea005c014810710fe037458182371eb23d3c3d086e502521ea217cc1bb13b604e20ddcc79037616a45af41bb837604e44f389ff187e271c32b8b5f099a160c2d1891d24b227d41b882f9041e25fc29481d704664c046208780837706ec63c8c3f0cee) (q (ReplayFast.packedGroup 6 0x1c1c16f845d002e116c014867d0e4a1c1432285b10bd627e42a8866d284e0acc08483e5124d0e7607c801f08fe01dc06c936d02764e1c7a3830d0fe21ccc378839d01560b721cec6b30c62194c06b80d90e0e0b7c3d8881d073a0e0449384e1210e24ae1e183b112d9249e4ca8f6312f91fc69c384910d261c940a085ff124d1de62c180d90922123c22e845b135e1de433d868f0d261c942d185ff0fe2191435c8427038621fc0a0892786be403416e47f19e8e1eb60e1887e8ef326bc1b880d90e0e117422c873313f64384324893513de20f4420820f0f0e1d0411c807310fe04ec06b87790b2a26423bcd28907520f7c47e897a8e4f0dc42a487c107761c9c4ca87378472465425a43bb86e20eea393c3710686083c58883b1131d1c0e4d989ab06f212d410791a28a9346643c284b50472083c4f943d180e621cc4418371096a21043a08549077710341d88b10868f01dc07c83470776241c06c89170b061c1c16f852307a2246c399864906ea1a2406488410bd61d0492389050b2b10341d8843c87a3160c06c87070e4a168c48f89130d42104c4d843bb81b21ca448f86a10892245c2c18707002e007c3fb88ff060223ec89085cf2122179c1dd83d1015624143218892868f01dc06c80f9092217942f094cf2472245c2c18595120e0d1c0e088928b2b036438382df08961cc4394830125ae246c48f88ff120219241b78a26868f0d1c0e1886486db4a24399434796e6262c484890107864f4c84385a91216138448d41d592020f0c48340f980ee036407c89e3122e124422e8459068e17842f287f10ef215f45ad822103a90d1e06c89e308ba11641a3836d0732243c5ba8b9b0e62244c9ec830c86db0d1c06c89e30a4617dc400859518ae4f741368726868f03642918017003e278c04185f700de245c39b901510020db42e7870281f30d1c0e887ad01f2278c3f8c0172576417c75f47ad868e074403b8017003e03e44f180830e6f17dc03781d108ae036422c852327a61cdc1b6949f292e27347548b591d8d1cde56890bd20a20c648474347892200ac00b83470e6e080c0ff85e518ad1cde1a3880100ee036422c826d0536148c24085f70e4f179c381c5f7292e390c2fb94970936116422d84d708ba3afc7538eb11d7a165440584d128ba066c62b91491d86393c4708915262a06c2346c19b2091179ea4b8ec08b2b00ac00b820507f62dd21a3d01501f301dc06c80f909220d1c2ca845707722e442f2459593ba16344ec43b988ba2e52174c2e90b1e165c4f7434780ee0364248845d08b215f42bc82210c060756394830c836f22f42cb88b881f3124422e84590b12164c39b89ef0afa15e411086030e4e0c3203bc91d01f2279c0db81d500ee40542c989fe80ef075407c89e700ee281448e81d707f625fa0eac583036e03e44f3891d0922005c1a389452242179c0ea89ff0b9a39cc82f80bd16950d1e0db80f913ce01dc502867b123a1244247845d08b60d1c0eb897f062a198c14492590c8a0f7c39286b8868f06dc07c89e700ee281448e834712fe0a2492c83f7089223040e089b6868f0b7c1b582e50f021e0c3c288030fe21f0432c82df08ba116c2d189ff13ea1ffc86b882f12ce18242f683010272282c4db868f22de1f144cc42e58b0608cc10785a313e906de03b8a05005603e400b82050cc60e0c1019437036e1a6438385830cf6117422d86450d3e0b7c4ff82e5136e0c343928a0b08ba1164209943d136217ac86c89f485cb1c1c16f83010e4e259c50582518836510a0dbc077140a00ac07c801707f6081207cc077140a124422e865f01f22d3c0c9c5e50ab103e65b38077923a0b7c1bc80f900ee1c1c0c98967041a27fc18683090b2e112422592d712fe40dc41e8787104a08e403789e30b3e27d42f7861c832701dc48e83790d060b7c22e845913fe165c0c98301136e1ccc870842f13ea083c128883d0f0e352411c81d1036d094648e89ff0b2e1c1c1bc845b0d12191c32684c3138d06de48e820f0b2e01dc38380f906f20b7c0378073110e148ca13813b0bd6035c3829247022e2664a67825112fe0e049eb4193923a27fc2cb80770e0e03e416f849108ba25142f281b703260b9422b8647068d064e03b891d092217944a281b713fe165c38380f905be4f7462b8193138e19341a3c935107a1e1c6a4859f041e27d20c9c2370cae221c0df88c080ef03e448e83790d060b7c22e845b003e116409c81bb014e0c6c4db8a0b0cfa10940c9830121c227fc5c4894513ea165c10781b71a921e043c487b310820d1c9ee866d263619148b788c10e021a7c4cc83b900ee23cc28d8c5f26f50d1e248845d022e0b9499786470cd6275434684e1138d06de0e88c508327259c0538a0b03264b0c4cc8415062606ec4db84250dfe18a4381891d041a03e41bc867305be11744ff830926f6145c5a788f313aa029408887ad0bde167c4fa40f9923a0de4339868305be279c2ca80f912ce083449381390376064c05389b71416109438192c30a062664189841526f6145c47989d50222265c1a387eb110e1e1c4e38d4916e608dc0db81d715f9249e48e80f912ce08344f3859506f20b7c3838957107a1e1c6a4823903a2075c039897f110e0c342478029089200544c5811502be30744d388c081f324744f385950d060b7c22e845901f2) (ReplayFast.packedGroup 6 0x4c9a0edd2af05ad06ee957912882bb279c4d489e1201e25da0a3c1bb01b226da053c0d9014e282a03bc0770922117422c81470b0646040ed824516ae0924040840f1746057443e440f8b0612442c585851106278422b85e5060a070c4d9424580ee051c122824916ad09162488077028e160c0c985e103b6116422e9181002e007c1229121068e103c18191290c02525c7698e85246e391c15e8958881f01dc0a385830326076c24885e1048a005c890828b071a0c2c10a825d0bee525c91b9434848b160c22c845d23020a2c458830504890a2e04089e2848b005c0148aab0c7a50d42c2853f0a8621f44e0897901ba3d5a0edc45908ba01dc0a385832302124400b89ef03b627ec0c985e113ba14fc2a189e3049217dc80294970ace39cc4b48b652241064e248845d0772197c0f8819283b7116422e8077028e160c8c089ef0922161c4ee89e30492020422b887f0bca0c140e189ae82bb115c2f28305038626aa0a3c07702ba0a2c1a382ff060a076c122824b0922178416f814701b21c1c29185af0b4e1ccc07c8601248e103c2e589a912b227844ec83750bde0322207c0d90e0e26bc4b089fb1322103c1ba83b125f90a2e145807703b60954248815d0bc238b41bbc0bd1d810a2e03b81db048a12440ae82df002e448418282ff0516051e4ff89e7136e259c0dd8707028e1ce44fa414783761c1c22e8459028e160450285eb06db192c19fc37501910a2e5ed8077002e448414e830505fe12440ae85e121220a2c06c870703b6091416f845d08b2160419f89af13561ce44d4433f88b2117403b81db048a160400b9121053a0c1417f849102ba1784848828b01b21c1c04e82df076216bc3998c7b1322263439c898e851703644a883c30762252c4a68e6b06d9076e248815d0bc201dc113845d003e11648c0837704da0c1417f91290c020a2c19f8f392192200414e901520b2424402082bd03924a344b389510f1e0f0c0ed428b80ee0ddc0ae828b13fe27742988801293d14c617f801f22520c144d7949f03da0a5c4bd83c30a610a2e248845908ba01dc8c0837705fe180400f9129060a057414587070ad6279c4ec89a912b217bc79d80a511ca168488b8ece8b43005c04e829d0c8642641d8898c8ad7116422e807723020b7c2e589f50e72259a1bbc15d0922178400b9121067e0d1e1a38945185624f21a3c5d10b9e17344f3433f9d9a445c2fb80bd1c650a2e22c845d230212442f081bb01b227fc4db89e713ea0c14181894512ce18042e685ef2191057603b849108ba116414587070376036405389b714160c1418184250bca05748c085590c0218a437f415d8922092c2d0811702b90a2e09c80770922117400b801f0052116440c833f051607c418282ff169e115c39991290cd619b495d886f251212042988081020e062c7fa856b0d56227a145c4910bca0a2a19fc5ad00ed0a2e22b824913c503e622e86470ca219242b089e080ef01dc06c8377068e03e42c1870705be117400b801f08b20a2c04187310e52148c19f807310fe220c44583790c92032435087f70bd617b443490d910f90cfe22c845b09ae1bb4350833f13a227ec359887e8ddb116422d84d71116281c35989d6867f036438382df08ba11643fb833f136250f437685eb10aa466425a896521b227ca19fc0d90e0e0b7c19f83430a0e08e44b28789060220a44a085cf0c3d1bb606c870708ba116419289b10bd61bb47f1858112ca082c28346ed93e621f44e786b389ca388a145c07701b20ddc398807701f20d1c1bb847f0515141e1bc8736883b036438385068517036439493d30896160c8f0813b26da05041ab8363073a007c05580d90b061c1c16f849108ba1164029828b0602180c2c0841d0a0f1874283896b0bcf17bc4fb450781b21c1c35087f70bda257220ec823104246648ea84b512ca23b4503428b81b20b7c22d81230516179a1cec0d90e0e27444fd8a0311d6192449a86a1083a141c37688348517160c06c87070b9e172c4668949126e1074350859f05150dde1a3807701b203e42c1870705be117422c830f061a11fc2918779073a0ddc9c386b30e6626cc87083790c9212d406485b1135620f42f5820f0f0e20943828d490c3e18a40e885c90ac10dde2c180d908ba1164439807306ee1ccc870870286ef21cc1bb85830e0e1c942d485a3137626ac2f6882e873b0b7c03b80f901b20d1c187830d08fe148c3bc85830e0e0e7433087250b52168c49f81c310f924fe1b8882f0bda070c445482f841e187441188070f0a20bc11c807310f519861b8858301b21c1c22e84590e661984870820f0fe2491c2f59427124f070c44147f187a21c9a1cec2df00ee03e406c8347061e0c3423f85230ef2160c3598661041e0e72359c5a30fe119861b880d90e0e117422c873321c227cc32484b5019221042f58741248e0eec4c7439d81f2116c2b2839d098619ac33085b0873b159407c807701b211fc09d8053270e3d1c1a3837105be0c3c186845b0a461de422e839d0d66249c32386490c8a19ec4e246b381b21fc439989c50d6612d449f8986873b159407c807701b211fc09d8053270e3d1c1a3837105be0c3c186845908b6148c26b87790ca6249c3f8839d0e66274c35984b5131224fe42087410775249e22e845b124e1ccc33d868f0c89249e2b280d70b06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a406c8459090216bc24885ad0bc203e41458733085e160c29187070d1220f44128207226a1c142f580c90c32172c17e89a8840f20dc3f9883d104a043410a80770266095c1bf83490252036422c84810b5e12442d685e101f20a2c399867d0b061c1c22e845b0ce245bc322869f286a172c30f86c505fa2dea099c28b08b2116c09480d90a46135c086821504d61c1c03b806f08fe0204103825906960d9c1c6837f0e6615ac1b68399276a531c2e487050bd60dec1cd8133183618621cdc927136504ce2c589cf12f22704099887c86f727ec4e8887f12f604cc4e1436d821a085403b847f040e09641c68081051609ac09480d90a4612442f0836d05770aec16789fa86db116422d84d7217a0db44ee89a906460bf4836436d8b960cfe3d689ae8647278443d84e513990b3e15d89ef0b0e2772103c08108fe0a2c086821504d604a406c80770922117400b801f00520cfc9ad919d0bfe1bc423e8725059e4f2c19185e5040e07cc8a48409276211bc0c2420788ba00ac00b845b040e501c3d7432383a207b40f882a506450cfe88f82d6859f074423f828b021a0854135812901b2124439982cf03da07c42f0832385b60aec0ae85cb21790b3e0868215003e01dc217847d05a6477c944867d010204a4248848f002e00a489085e5059e058419f89a711710b3e12680170312062c0cf82cf1e920c8a19fc48f005212b40b09091134e173c44b42db93de26bc4fd89dd0a6225ea15dcba30b0a162c4f0428b82520364086821504d601dc24884210e5217fc16a425185ea09162e79076825304344ff825105fa26dc0948729048904a608684910252085413585fe84a3124409485eb13fe043410a826b0bfe094412289e7032616b4145888684d7117422c877884a3117422c90e113ea161412287070e4a1ca4502836d136d091650481468253043422e845921b227d44ff81290bda282c122861105fa04e439489b6848b007c03b810d08ba116486c89f513fe04a42f68a0b085e0b6c055867d1ace2af4443937b03271ca40e189b68253043422e845921b227d44ff80770252064c502858b04d604a44ff810d042a01dc17a82fd128a26dc0f883850b5a0962094c9ff021a085403b812905fa4e9c4db4129821a117422c90d913ea27fc4f385850922178410a8077210642041a38545282a3fcc4cc81ed12fe16bc50281291d32282a094c12908321a94a4092c8821b124408686030546029c38382bb03260cfc24882bb032617840868603054601dc1a982eb048a280c4fb896b085627aa122c10d0922180c15182bb03260d4c17585e1014e1c1c03b86a106f609444f789dd042217cc12285292106215429f856c84a301dc248810d0c060a8c15d81930bc20d4c175837b0d42029c38385f12106172c1288b57010250d21bdc96112ba25642f6839a86a71cc405342bb821a029c2488603054601dc39982bb0bc20d4c1bd8a0313ee25ac4f582ed085717bc1cd437b8e0e007c894837b12c225744ac85ed0b963cfc05d908286f71a841bd89ef13b20bb42f8839b8b96420a1bdc2110be6091442a880706f627ec99289dc86f7091442a88070ffe27842c587f686a7029c383833f93fe259c4fa89e705da161439c42bb8922043430182a300ee0cfc4ff896713ea0aec502433f821a1c1c24886030546007c8948077067e0d4c1ac840b0032107c22084230cda0dec1cd8a0313ee0aec503439b85460e6c4f788e705da17c420ac0a51e250e6e35083850be60914429885510ae1e8c8cc879d073627ec4c8897b076e2bc21cdc3850ba20bb415d90dd20c63ee41ca899486f725844b5896512ba252c2f693170b162134964433f8e0e0e1424886030546007c894833f12c225ac4b2895d0bda1a842c5844d07522dbc18982f512462b9c0f8894b0f86053a19fc4910c060a8c00f9129067e27bc4fd8a030c921a842f9824510a61fcc1c2801f225211341d48b6f0d8a172418982e323b624f2189c3131e250cfe1c282a305da0dec2f7833e86f70bb44fb85f1067f3c4c2268b6f062702d474b42bb85da17bc2c5826b8b5a42020c9c5ab032504360868425028e19f41a9845d08b61bcc32286470df21bdc2158029091e10c40b1807705d61c941518707003e44a415d826b11ba23ac47388ef0bde162c19f426b88b202940de826b105e3c1a15dc951037a2342086c6ed01b21ca408642a388ba1164151410d8dda007c89482eb0e6e206403b80d90a4620844178f0901b21c1c05288dd09be06c40d589a5021a04540a2867910e61c940df85a11366229c324837b02aa20d44c287b306261a8c20a82bb073520be22d845909ae23344d248198e6e0bac37680d9003e44a403b8459037a148c5d288191e0e3c3478481c309a220ba40ccba5003e44a40e18821105e23342489029057a20643009070919b1344839482f91c2472c43b482188b2419a40cc45d08b2086610c87798b4e15f239bc01f225225440de87370a36234239bc1c3037a21a48e588d085d72f1c17582ed135d1bb600f91290dda26dc0de88f30386313444346ed8e520e1403b84548d674f2c0c3468b878623f2099c0dd0265192e10a93a68c7b0dbc9c18fc489bf116c22c812109bd174624780292826058a1bdc37b0d1516861bd8373136515ae32a864912f914c62c3900e881f2dbc78842458be6) (ReplayFast.packedGroup 6 0x75400c8f1082531724094432f888236ca094c0f90056005c0ff83a900f201dc158809d025201dc6658dfd01f200ac00b81ff001a359c099801f13f2167c70a832f05ae076c055834d28810cbe099858300f203e403b801f2252370c15e88ff12c2259c4b286770a0d06de0068077033b0e646f6400d81f201dc248802b002e178410281b7055a067403b80f9036e01e409985b10aca00ac00b82050922178422e801f08b20fc40a3873321c244a43cd818102fe3fb40068faf1f6e3b9ca499112801b116404490671eda41dc8158f0b0082444c06381c900b200320cec07701f206dc00b809d033906de0158017040a12442f0836c833b00ac00b8205092223a2099c07901f201dc248802b002e06742f08b75040a40543728133033a03e403b807916ea06dc0158017040a405424885e120fe151448789e113ce277425a88410e821b94197833f1352418c1dd83e513190cbe03b807901f206745ba802b002e081480a84910bc20cbc37241b781f2067403c8b750056005c10290150dca12442f0807706ee06dc197c3f1055906de07c801706ee067403c8b750056081480a86e50922178403b848f0052027445982b107b205848c4419d80f203e4248845d08b206741bb822501b206dc1bd857d0af21ca456c422581f2247417d89fe836f067403c81b701f20ddc00b801f13c6020c1c3807708b60894226941308421094413896305d2245c1ce89fe85d30bec17688fe844b0fc4197422191260bec45c41b7802e027407c801f033a278c041852327a611640608ec71d523ad4268890b05f627420cec07720ea067403b8d6700f203e4248845d002e116c014845906f606dc33f857d0af208840568ad905d227fc06c82250de21914335810918d63b72174c3710922117422c80f900f20dec2be857915b202b433f819d036e01dc6b3801708b600a42cb82e9123a240406c86f10c8a19ac084890901be3b721b8c49108ba116407c807906f615f42bc8ad9069a0d7c33f819d002e01dc6b3845b0052281406c842b06a508962488ad9015a0d641af89ff12c2029406c822511d50ba6248845d08b203e41bd857d0af22b64056822106b20d7c2cb891d11fe029406c88c9044b1bd40d841b7836e224a0cec0f906e20cbc03b8d670a7601e422e845902ca0fc40a3810d0e66067450882251d260dec2be8579169a0d7c05686f5036238fc748819b119223ac2cb88ee844b09b4237419d80f20dc407c832f07e2051c39983e502ca09b429d8077091e117400f802908b2115c2ac81d12796191c3148353033a058c28d930b022a10c40d89129015a4384174846f1d25067603c814706a61ccc370871701f201dc22e801f08b21ec4055822506f615e437a846f1d163a4471f8e59029a12840ce8d4d081218f446a446f893a110601d92a6865f12442f2832e86e301dc1b8815c876b0ed48738c2c86e30dc41a9442b827a1bc4966810886e301dc831807901f2124422e845906e20dec2be857906be0d6456c86f5015a3c440d8840903aa165c4ff897b078626ba0eac1d5123910264d9839b837a23ba1bdc58f122627bc2cb89f286e301dc83a435381f2005c00f8b7882531ccc63d812916c10ba6174858f12250576229814680f303e403c815d0cbe005c00f80830b522eaa0aec0790b52278a03cc079075203e403b84910056005c2f0820502ba0d4c15a836d868e1b947f8435380ee03e40158017040a12442f0807907522e0a172c2e503ae25ec2e5897e867f279c4bb83c313510b9648e85cb122d057607c8079075201dc1bb888106a501e607c8077092201e42f293dd12420d1c3728ff106ee1cc406c82e516bd01e607c807709220cfc1cd85e102ba24744ff897f13ce0b9417d81d700f10576248833f0736178433d80f900ee117422d845901b21c9439883771ace418c1bd815d0c8a191c34789e300de0ee42bc86bd06da243c4898b9b0b9641fa1b6c371135625bc5a3836c86e31a8406c870706e2104c58887bd0f7e47543f993170d8a17b42e589d88773124400b8025003e00a422c8ad9159e17fa0aec0770922123c00b815d0d710e6e2d483b886f70364383891712f6280c4d7836b0caa1a84209843d0f821efc3d287f306421b140eb85c9187a27721bbc377122e0bdc4d7437785f60bf4483436d86da19541b580d913b2083c392873104721af44d4878508261f04588436d83ae172c7f842e581f224744ff897f13ce0bec1b5865903ae3ab4172433f81f200ac00b82050cbe007c19f89e31756020a19fc0f90056005c2d48204859f4604167428b927a0f344bd41db803e076a135c421081d095e22e8c4e840f117422d83151d7107b600b815d87ca04ce04e82ae825324ac5bd410d8cf619f439940f982520364086821500ee007c22c828b026612042d787330cfa10bc07c8f47157a11f207cc28b067e04a4086821504d60a2c06c8459026612042c185ad0b5e03e410381d10a460db40f6825702b90db624885e108b2116c26b8077002e448416d82fd06ee384a16dc9b3134a21cc49784e505ea41ba12bc65101b21c1c12b89ab136625bc86b93851691095e3288a5504ae27cc4be83c30991095e32880d90e0e1a24807883d12f21fec86b420783a20d1c0f682db0b96057207cc28b067e116409984810b5e0a2c1cd810d042a01dc099825706ce)) (q (ReplayFast.packedGroup 6 0x94443f4129935e173c16d40df81f201e400c81470e4a036424885e5002e44840068077091e00ac014818b030a0f840b19357027e0d4c10185830b3e037c0e18907135e01cc38140df90ca21fc3f8887281b300640a3800d032626dc44381c1037a0e0446089cb11e50066006807706fa0064212872908a90066248800d00320fac2f283d7091e01e403b86b920ee0d1c6b48206803300341be831501f201dc22e8459089a0d6c1ac80191862005433686630b0216c41a940a78922213c2f04079801a03e403b837700f2245c17a82e911f610845734079801a03e41bb837d00ee0bbc17d82e7127a25841f58634801b03e403b8491003e00341bb8225025201e41d483cf076e088406c82fb05ce0a2c4c880a712c1036607c800d044a04a403c83cf04420edc1e683a906ee01dc248801f122e23ec48282e9014f107c053407981f20034094822501b21c1c099858300f2057496488370f460ddc03b845d11fa387406b81d101be2dbc0ea82fb05d209ac4328b43121207b484882e5244e243a0f6c49108b617842a884ca83ab03e4006837700ee04cc2c1822500f2057406f8b6f01b21c1c0948e1d03a24b2441b87a308ba005c22d801f122e0b9c11481d712c22774135808310fe33346678b43138619ac2b086450b921a7c0a740df81b21c1c0948e1d03a2037c0ea891705de0aac49e41d581b21c1c70e81d105ea0bec15588fa8253240417d897a81bf036438388fd1c3a074409483d907b61b9420b82210cd6037c63582f5126104a606c87071c3a0744248812907e2179409f88fb05f624f2094c1290441057648d82fb13f504a6014848f02c2036438388fd01ae08fa053d28915de02ac23e8ad905ad0036099807901f201dc006891d1202246c2b580a702520ea41e783b71126241420f8f1110ca06e432188c8825303e448b891d0e2a160c06c836f0d1220dc3f98729123e1a8436340a78266160c07c8079001a246c48b891d0e2a24041b7856b0d1221043a080d900ee359c086873303aa241c47c8ae90f8a10440e081c311fe2414464889310ca21c428d8aad10390036094800d0266160c03c807708b2029c4fd8a0512fa03640e9859f1282057439989b3174a0f0c4e9906303da01bc03988830a4604ec8f980bd26a507b639383e5036f070445e415d80f2029c099800d0b3e27cc50280d90e0e25f41b589fb0b0603e403b8491002e007c22c815d140e17fc35085ed20d206dc2a48e1510aa020c37493d320e213444e941b780de01cc441913d270e4034207831282bb01e40538a050e520362053c00d0266160c03c807706f2029c09c815d0ad624d441e88410f0e1d040db807304720d0c107833f0e52082c006813300ee12440f641b78266160c03b8079001a029c0ae856b126a21043a0883d0f0e0de40db82390686083c197833f8b3e26ac4bc89ef07862c42197c1330b060de403b8079001a029c0ae856b126a20f43c381b70472082c09c84910e5207b62cf85ff03b619da0dbc1b70266160c03b8079001a029c0ae856b126a20f4412813906f204a40e8849100de07b4394859f227a17fc9e991e126da40341ce91c5083907b62b581390b061ccc09c852302764e1c06b81ed12f61a2c4d741ed8c3e03242e485eb022e1c120dbc1330b0601dc03c800d014e05742b58935107a20943c3813906f204a40e880f908ba116c435887f03a6167c433887d041e08e40db872907a221cc8b783c30aa207b483141b790fa21fc44585ed0c39057603b8079026600340538379025207442c189ff12fe40dc327859f107a27d43c38825041e08e40378073110e04e4291861f01924e1c2e485eb0bda045c3828a0a814f160c383871701b2029c4bf8425174a193c2cf89d513ea083c87c888700e613948cb4129801a04cc2c1807901f201dc094891d12fe28142cf89f5041e35243c187890f46210416c92c907521c1c229871682530034099807901f206dc06c8707025204cc2c1807901f2057448b891b25920676254883c82bb036438380790ad604a400681330b060574964883d0f0e20946a4820f0b06167c30f89ee82bb0dac06c87070b0627ec2cf89f3041e08cc3c187890f4620a4190861b07520edc2f689952512281a094c0f900f204cc0068129036e05743838077033906de2c1890112f625fc4be84b5107a167c3c38979041e35220cec06f0b06067448d8a0500e60dac2b588830b3e27cc09d820f01ae4df20cec06f0b063874964864f06de0ea441e88370f0e1e8c95580d7033a07548fe8ae510c90676037858300e63524107813b0b3e21f20aec1330b0601e407c807701b2051c053891d12fe2814212807312ea221a094c5c9001a01dc0ce80f900f204cc2c1812902ba0cbc06c807720c6005c0b2809d001a359c01581ff0aaa06dc23f94c91b650cbe48e897f140a2cdc11a864f1d5906de248848f08ba116c0148161234a0f6408686448253003429d8077026604a4831847f01f201dc01580171bda07fc9e5849b04da0cba0aec15d036e15ac1e7890116c625f20dbc91d12fe28143278b6282bb05941d487070d86029c38089ff076a25fa094c3a900ee05742e4800d00ee359c099858300f203e400b801f0e0e06dc2aa812901060cfc11a878910820db44bf92c914090db61d4856b16c625f41db83c3132a2c644d9433f8752) (q (ReplayFast.packedGroup 6 0x42407c8133117206fc43f4133801a1cbc1c38b7e81f3005c25d802902120274006848f07ba058411f8079117103d64bd81d3127901e600688e300f1037e006872f07ea063c3dd818a80f303d42c1807905f60034397831b0976123c00b802901f2037c099897d06d6064c1018883070e4e2c0ea888516de0fd4875816303f1080e0398b03260a08d20eac079001a1cbc07a858305f60c6c07c80df026625f40ea836b0326089c25d848f002e00a487c938b29962dbc1fa81f9917a07b6084823e83ab281c0ea896506d60bec18d813903da1e9c3c38233046a082c10780731726220c33f8387103907b632d832116060ea498e888283ab196c1b582fb041a106c2f882330f021e0c3cb87a305860c8458180a50752220c98e88ee8327117422c8359081610846188423084a25942c088ef041a075405293e5046504ce06f807905f6003418d822708ba005c00f84590cd22e5c087835b06b210847fd8c31084600544b2858111de020c44181d5014a01cc6e6410f8e5e30ca06fc00d00f20bec397831b01ea160c07c813906f21c3c08781930cd22e5c06f89430266108461941938e5e2604212930f21d64cc42818192821f003439781390e1e01e417d831b01ea160c07c82270922117422c810f0cca0a642d881ed04da178c0c781f921c2037c46283cb106507e600b826d22420c2409f41ed8b061cbc11381ed084a19d4987933128e6140c0fc84e1161a24cc1c383f308a107e6326928112864e5c41a8955068a458c26a41ed8272037c4a49281128620dc0f68132821f1cbc09c870f0c9a0c6c07c8b9701be4a044a1810f106e04cc4a481ed8f4610841808b0321f2222a06fc4e701bd043e5cb870f08ba116c9cb8833041e0ecc5c9899d0cfe1ab432240f98e5e04e422e81d1125a03e408786650ac22e5c2ef834103a62daa07cc1d108ba25f40eb81d313c225043328f7681eb01e417d800d0e5e0c6c09c82270d2e051c07a81d1125a03e4332810f12fa075c4f0410f83a224b4397813906f21c3c0878425261e43ac99885030326075c47293711399064e46a937112e5043e087834081f3074422e8b970abe0d040eb8c0f13d503d60068079044e0bec397831b0d2e051c09c80f501f1051e22e845b06f62dd433f80d90cca45d207cc00d0e5e1a5c18d8139202a0a645cb8a07077203645c985ed21022004767800d172e0ee46d2872f003e080488b90c91ff62df46198b8081eb0bec11385970c9a1c3c80a8299172e03645c9820f0ab64e5c06fc88b09c24f4c4eb40d988ba11641dc85788167117422c869f0d5a1fdc4ca8965083211d203cc49108ba116403c870701b202cc06f83030432180206fcc31070a1152059c7070976003433a82a301be02cc325813303aa12ec38380df016603d45b7845281eb007c15b91290d06003433a870701ea2dac1f9845281eb0b8c18940b38d060a8c0068675002e007c182830322422dac89481ed0266075407a80f9028e0924059826313221c3c4ce413396d2258206fc00d0976005c00f80df060a0c0c8909129032604cc0f6c6ad083e0f741d04133860a0c0c151867501ea04cc4b0896512d625748bd85ed0496051c07c4133854619d409981d583aa179c50141d58be217cc4f7419391b62502099c0f90266051c1258697132a098c059ce0b1e0a02cc74341479ffe39d413b8e868267095412486971ffe26541318e8681f33c6c75180b3280209247ff40f5891e005c01483a907de0fd40848161047e226c45c88a3116a231407c889681bf192c00680df07e60f741d482a30cea03d44fd89f3140e25944ca894101f317b410882be81eb238c00640df8546003433a8385003e519c22791290846238c4fd89f3140e259447785ed05da105206cc00d01b2247c87588c92662242c088842500f21c1c98785030d4e19f422e845b122e30cc471890112360dbc3f5861716ea0c6c88840d980f22f1400640a793be0ab203cc00d0e5e04e203bd06f0a8a3faa00cc5430a8a41fa006c019028e01e400680f900ee117422d801f08b2148c26b80d901be1ccc05385c902662dd40f6819320da11fc2d88e0f21c244a407a4193832607540fc85cb13aa138450241f993f613844e841ed88b619bc26141d5938e172c4e1419388b627844e6832309c2206c4df413383f2095a053c0d90032051c2918079001a01dc248848f08ba005c0148459014e0fdc1ef809d02c241dc2f082a50cda0bc409990671f6641cc9a18e8e82bb26840e088aa82673a3405e8e0e814f01dc03c906b00ee003403c8019028e148c22c845b09ae41dc8339073014e13441c089a5038621da094c8750386268207ac0b91e11037e06c8019028e148c0868079001a0c5403b8491091e117422d84590706198c46387250c8a1ae41ef90630672037c96c90671f6641cc285906a81bf12442f082b081b300640a38079001a01dc24885e501b21ccc463834720ed036624885e5003201e403b80d901be03d44d781c1117103d61228897038224ba06fc019028e1c9422c845b0a46135c03c800d00ee195c06f8941126624c4270906a81bf03e403c8019028e1c9406c84910bca116422d852309ae003403b801f01be0e041a98129038606f4432887f10c619848948ab481bf00640a3872501b212442f2845908b6148c26b800d00ee037c07a81290386) (ReplayFast.packedGroup 6 0x104c08481c103860574094864d03aa17b406441d583aa07b20edc56508ba160c2c782bb03e6157a084c7bd23aa1f048cc81330826029c1ba802b001a1c1c34486210c9a0c942f68108836f02cc099800d00f2078a06cc0b30266003439081c103862314905888a8167029c0158133001a1c8438380b3140626042c582fd259221043a087c5133a036420888f7092e070446240d9a59221043a087c5133a0dd447c83c1037a231424b88f681670034059807906ee0b7c2488721005615942ff81db05d502ce05980d9026600340db81ed932207040de88b9092e23aa0dbc0a70c9e04cc1ba802b0e0e17b444a40d9826600344b681c1037a227c24b88d4816704cc20980a700561594006872b0e0e1a9406c897b0166082a06cc37508ba0eac3e288f90f82160c15d87a50cca157c0e882d881670dd442a885923321d043e2843d12f60ebc0e1858b113e21ac3448b7303d9029e0158133001a1c84395870713f6281c17e85ed0826029c4be80b3132a1a9448187c4816704cc006872b014e1c84503802b13f617b417e84910aca17fc383845d08b60c5c35680d907ce38ec4b280b30c8a199415d873913c10366356831712fa0da420987070922117422d81f9128210f43e087bd0f4a475486a832513c2188433283210c8a07446b68d7d10de1582053c00d0e421cac503802b13f617b409982fd0e0e117422d83150cd2029c4ca86ad07c61914059c35d0741029e20986a5064a21643a0820706e6220c90581b6805704cc00687210e561c1c01589fb140e27cc17e80d90b0602cc0534207887a0ebc0e188bd2416220a053c00d0e5600ac4f9867f08ba116c053897d062a19a432240a7801a1cac01589f30cfe04cc4fd82fd0e42281c383845d08b60c740538995062e253c4ef86450cca27841038e3b03f22ca44a0420780560034395866513c204cc4fd82fd13e61c8450380790922180c4b282a30be20a64186891b03ae3fca053c41308ba11643e286a50f7a47547cb832508662592015c133001a1c84383845d08b200ac4f78a0301b2104c2c1821112f6193c9648835106e21048ea87a30e820884053831706aa26442c086a51251029e006897b0e4219fc09987070922117422d894f13be191433289dd21aa24f410c8991040e38ec30182a3014d0886099800d0e42280c209870700f21a7c3568325132217ac3e282a306ed0846006872101b2160c0998a03082619fc1ba870700f2117422d8459062a19a4322869f0d5a26441088835108247543a0832503aa17ac86c82ea84231a2432691351385075621e83af038622e4905887e805704cc00687210e0e0884114822503aa169c01589811202104c2cf897712ae20d40e081bd23aa227c46a8211092e1a944b6402b8b3e169c0ea823500f200ac00b820504720c3c3728fec847308d409987070c9e0dd422e8459014e436411bc5eb0191029e0158017040a19fc006807908ba116c1868d67129e029a11ac2fd0265078e1bb83f902d90756006872102661c1c11a883523aa19fc334845d08b60c5432286ad03aa1a7c22c81c1038606f411b920b1116078c192843310d108de34f88c510be223c0f18381022a441444d415d8cae08dc42f412980f200340ae920b025108d6006867f0cd2117422d83150c8a04cc1ba870709161a2432691350b3e26fa112c221026600343908707044908a61108133001a1c8438380d9044b27dc17e8413044a25e40e081c3116a482c43e422586ea23e41e083ab116a263c24b81bd11cd0886099800d0e4211742c185910b2e03645d889130cca15642af85df13c60bf40f986d3127209244bc83bf20c504ce006872b00f226bc4d981330b06162c2cb8bb2826701e4383800d135e1c844dd82250e5626cc114845d08b608d432286ad130a04cc42a919904421a1c3d08c58846b01e4006872113761cac4d989af0e0e199c3328669134226a44b78b49106a20f440191d50ff604cc4c2823513561ffc4a88e3b125e076487242358e0e01e4006872b136626bc334896f0cca26a45a488370f460dbc2c886671342191c11a8377120e075c59d8b03255601bc80e8872846b003439085a701b108a618a831712de26141b7864f026621548cc88af0d12160c2c58bb282671a9420c845d08b2078c192813312a1089603c800d0e4226ec4d784910cfe4d6c4d585ed1b39088662d89a084330da41d587c506420b7c2d24211842225ea0edc21503b508464c0820b88ba11640f18325129617ac2f690d912f1081e03c800d05d60bf471d899083f325f41df894083db19344b841d5882610344ce416d85e60bf449e41338bd617b486c89aa821f0d8416a40df86a20d742264079801a1cbc00b80df013a01e400680290266064c4e488ab084a1c0408781ec82671b8409c801701be027403c800d091e00a4099870f02da0fbc1ee816103aa1e548c188ab020e08fa0eac45b13e208ea0b6c01701be027403c800d091e00a40c989c51156460c5ef810302c205b20c9cc5b001904ce03c800d0213116c5fe40df801a005c22d802907ea04cc0c780df0f76042498d938b13e2041a099c72f001904261fa848f083e108ca0140f98e464e4203cc4bb001a123c00b80290e5e01e41fa818f01be1eec0c4921110d901e625d800d002e00a403c91ab021e040c1ad801480f3005c03c84bb0052)))) (q (q (ReplayFast.packedGroup 6 0x493a161c2c30a11103680a8f85063e423a205c22b0a8249ba14ad2b105290c5e9b3831683d707ac7884409a46a11da203c59b24e503860ba8a128017002c0704405855617a21fcc4870dfa1ac40f643f3980a1c445f343eb8b7e16021f3c37322a602440f64209811e082403181e28797516c1e543dd84de0f721ddc49d0775029e38880a6832f0d540cb43e38046149a0d2c20b03490f7e2968b5a87bb183c40f419786be065a160c68305810f6631586390db10bc6178867107af521c95642d3985e0b4a1e8c4f716b90f36009941887974a246e3915287872aa457b8b0107622be21e0c43101e90eee01d93f485d70bac925873287732f4c5d383b717390b4e56c82d30c050ed63bd8c39075631721d9cc870b0e32021d7c85d1176139445643a5886210b4301439f92762b845628ad2865f0cbc1cf859716450e7e597859316490e765068aaf09ce2ada1cdc37b17b2201461383b318950e0e93287b519161ff438a8c8e86f710d465d8bd886f31cbc394872d26c90dde203840506fa45ca1b9c6b707410dc683d90750d0a41aa1b7d2891b8e0e8204dc04902f6026a1b6c8df01550dae022821c86d314d423b40178086005a185c29f088a0c2a18bc3171b6d0d4e9da8313073e1cb21a3c54308dd087e10f8258868b0a3c9fb4343808a1bba11cc29904710d0625094d886734ed419c433f8cce48cc71e84ca86731bac280862d0abd0c5e18b822b1b5d0cde37d86f10a490b3e35387210db1087604880cf00590816300919d05a503c61168ff081db0734026808f05f2521c102821d01da03c4167432f958e2b0c2c88ac8864b10ec75d43238dd615f2190d2a11d610c761698600862f4d9c05b431586920d5412f8de086270d648aa919c86230a5ca5b424b811613cc1254305857a3a02178c01327010aee2e082ba8223044456742ef9e4617dc71142ed9dea17dc6fa42eb8d921cca174d077013e3fb2173c82b1b890b96021917925950b8e79885f71c550b6e7c3934d1bb10b661ca8f5c85af12dc24a42cfa8e24baa161c5651d490afe77a8f1906323c0a15dc4f903d90ae680c909306324152151c9931ac213ec0d18e4a853313e42e281ec85170a949d1427182563932135c12b1dc1098e11d907b0872418a12bc99b23a64b549e881ac84ab07ac575403d86fa0cd2005c00b007909467cf81f0849716ec3ef424582563df211dc437194508e69ad910703d908d60b5902083cf0a5c193400d801a079a0fbc00d03ed08a60068ab2844b00349154223801a211a110c00d1e95087e006848c82270034089421d801a1b0210cc00d08c10846006927c841b00347ef420b801a5042103c00d13c9080e006894683f3003499541f3801a4cb20f8c00d252d07be006910083cb00340f241ed801a1262079c00d01e5078e00681ee805b003401641df84e20ae42dc924c802b005490f41db849217dc14d855325ee0c2410f90f083af09dc8c841d5a47a51f43e3858d1f7d047e020811e836f00344cd846102ae49e20d8c6b70749064e12994bc82db1d7c00141698cfe52820aec27703bd052637a872c828f4a7c56f4015826a005209cc37f067504ce83580531d61047e24d85b70392444c3e787c70f261cf40a4873481cf003406780492532057c7cf81b1156a045408f9271066e0402072d06b097e3db2001c0e700060392094cab5121a06c2088c00d043a088c0164109801a10bc7a540f5801a476499f839e81b305a47d940b3a6ce41f4117822d1fdd029e32483750d12213478b40798b2e2d8a015c02b217a41dc30790c2805700ac83a860720f100ae3058615217d00a61a791e2804b04ac7bf401f9e8205ac7b8401782fe3c9a006c07901b226bc00680a7016603644fd80f50b0600ac09c8079002e009400f802908b21c445018b9706920d5418d8acf05be0ddc0b68b45057503d62c1845d08b218bc33282cf028d036605980a70b0600ac09c8079001a117422c861716260c6c5cb81470cca460415d40b3814e160c0158b5e814f029c0158079001a03d4084896f135202cc61f9183134221cc266837701b2241a059c079014e04244b78311016600ac09c800d09222c4c4d986a721d619cc1b7819311ba26845d289a502221fac2708503250246bc1cf8835081610bc48a919d0f5225442d3820d120d042607a80b3014e00ac09c800d0e360bf418d810921d62e5c32e839a82130bf401581390e2601e40068b1313d6260461f91831392222c26680d9123d03d605980a7005604e403c800d0922117400b845b003e00a422c866501ea0c6c5cb8b130cf630fc8c1859d22ae191408385ff01061ab4084871313022724445891f133a03741018073075607440e98dd51bae045c14f89488213005c0148107137625bc4d088731356241c06e85ed00e6377207ac00d0cca01e422e837705fa0bd449781f11eed02ce03c89af001a00ac09c80b313f61c4450190eb037a23aa059c0a712f600ac03c800d187e460c4e1887f016627742668377122e03660eb8202816700348c1887f005630fc4e1865d0cf6029c4bd807908ba116c8ab8377122e0c6c101864503a203d42ef8116814f00ac09c8079001a0c543348b97014e26bc5018711203e27ea053c00d0cd20c545cb802b027201e480f8b1280570034395802b016619a40ed81b70266029c1ba870701b2) (ReplayFast.packedGroup 6 0x2b44920847f08f6527c22b826d0046002c7bc900100064212005c49b098a002c7a8840d081e325c80986130a46406a005c49b222607543e787cd1ec240d43be87610015008e80a908f00063e12002c1db0aaa3b040ed849b04a211fc75f853f008a33d4252805900463a7c04482491d0216dc13f826908c6001414b85231d7a066c9a492290faa1f6415b880d0f1a1dd418685d7267210d4221844b243e049c1de81c4852f3a7c75f8ec11d8a1b6c20986130d0a1b0c65c42699d7e1f3c3e388110fa6137c4f486131d7a148c7624089893639bc0ea8e8080470164252804519ea3b041348e5d1d020224737824925820a5c196918506120f3400e802305960d0c0f942699d7e3b0424d8e8103aa39bc124831083ab16dc29f804104f607240ea882c84a3393c09692a1249e1f1c3e687d30fde11fc75f847b09da3a9c762805913d2148c75e41db8ab6014c40080b91c5a37646fa90650a8a37940018d531c3105b605c8e1482d702d42ad415f8172379a0a5c12d07ae3752071c25d0d51021e23687d90fde13aa02fc0bb010e02e402f80a3016a076c07185c91c22010c8bc814a81c7028c05a81db01c6021c2e480b900be3db40728e11205604b400b82e902da418a071c0870b92017c0af80491c7a038c05d814b8956418c8158fb322420ba42dc82bd072a06440b5826d03924894914843f0f21038e96c815e814b026c0bd8e3d24f20944067817b0092038c08193872396052a043c0bb00be41dc043849b0172017c708847b08fe1062043c15f0172017c043816524f23842043c15f0b6a017c2558431248249e4136817b0302418c7d9819120560af41ca80a504d21d543c88087087f1dac9a0443180be0dce05c8e1082bf028c0af43078a4641ea128ce3d03af05ec067825082bf02d40ed414b82f6033c0af83731ea5017e05a814a802b0b7c03d824905360054184830f03ae135c21f805f060d108692b938e802b01341248014881b12fc7a842dd89fa13fc2ab9302829702e40a54015861e0c24210929505ba0d8400a93128297052c051880103b5075e21092950861063e0c78a6a8297075c029840d08fe04ec23c8dd91bea131409684bf20ca29f46f2814b054202840bf8e1902da380a0a5ce2d029618242918e30890747048e7440d83ae014c262840d027637647158df5025a12fc2a1800320ca29e470c8de51cda115a206c05308f62b449a6924124f209b40b28483007e04b425f84d5093652cc206857289ab405c26a905283af028c0eb44d582da424202fc05f05b910c6124829b008e498410d82dc85e350dc1784369811e0da20f5c3f103d5022613d808881cf4d3421840e382f6039a018c03101c5108e02094948827011c21143d780de104a1a1c3570685065e1a6819681a713f4069411f84060f5a044c089023d039e04880e681db18cc07641df8946077a20ccf6d20ea106483344c383f21b5a241cf871ec23de451c8f8488cf47042f1444f826204b46e840e1825a038220bc46722b606a21eec4a307b90c162a18003808204b40ba831f097e11948ad800284c304b422741db8bd6390c0eb84c304c202e46da81db09a9098672183051d7e098475e819b082e3a9c05c847b1b69105e20b93c284c3390c0eb84c309aa156c14d8ebf1d6217ac023824908f6120c29182610a76108c35444c39c8615a4721855b1d7e3b042f5847b098513560368e8e83af39bc72185691d62390c2f58ebf0ad63af40cd855b08f63a9c0eb84d48ad73afc75885430ab6120e23d85231d4e3b143068685090515a623f855a8ac31b0c644455b817236d22aac47b1d4d120e24193c28227044c0a045538336064472f44838fb61cec4d641d7890632a20b6c175063e05b40eb414b9c5237d470f814b1c59031e01f84bf018e4574232454989364cda298c3951d0114a629f849b1091106620c924e8517154c1454527a0e6142c7d94509a7f233aa0e7c1cf00590c460be8310885b418c216907a864f0a74193400b825a002a283c6270c66158497d44c39c863b0c2618ea689bf09fc88d43078492011c041813d052e09242fb834d0696111418344d786b6233a26acec31c8648ec75344cb8efe1752052c39504fe16dc3c68767014a09a2264c05b0156069c89491df19c20b52261ca391d0112b61ca815089531b9c9af4499a7a20db2027c04f005905762a2815c892f202482e44919c3205ac6f2448f811a0aec0d192091eea4a94057448d8b4e0c3a245c08b09ea1f9a084c67d0211121e82983951f9d0da6033884306da04841b4822481ff03fc262447589ea4882230ca5314e20eac532445d84f609fc7fc445b825604c47a7426b826209aa22cc03300623d42227c31f147911060978568887b0d7ca14443983463dd490480af084e0e8212ac6b504a90096098802487cf0f142ee83c287430e8435a83e6858b019c98c8843058a067c680425189f609420b6c16d0f1d10ce15092bb014201240c342558d6e07b20f5c05b04aa07ac041443180b6023c95f92d323a649e417282d523be480410d80f2885b1b0c83b442b805a18fc0e74425a3ea3c62081d2710962040a035c06b11e22802211d12f24b244dc892937e883b14fc237441b85ee320220cd23f2785105e3ee875726d1105639482d2882704c4707812b1ed510460b2945086870d8c1a1440f9122)) (q (ReplayFast.packedGroup 6 0x3afc2a18e6e8323199c258416d8b7a168c2d48acd233a1c7c2f0416b8b7a17fc8ce93ae82bf496462a40fb872e3eca07cd45b036207b206dc541045a09ec3a240a58c5a488a030c08d0b7a07b440082a1257612048819311001e066423b85ff233a1c8428e405f81220b741144021849211ec02385bd26ee0a6c877872d0cca0c3c2a78337228e03ec16783ef221e07fa00bc22719c9001600b806100be001401080a4800b005c0028269014b005c0d9402180a605b200bc01700c2008402980a481ab16f49ad91c10e5900860b58017800a16f403080170042023471e847f03da027c23d806b0a46144c39693db07b21782035c5bd011a07b437583390a4a21e49ed402188fe001400b806b0a46008423d8189134e035426e85bd01f217849bb872d298e145c10688a9115a138445d4021800a16f4030806b08f600840af83130e5a146c28b805d01aa16f49ad82df053e01ec988884522bd0086002806100d611ec0228fd100420352051c5bd0a2a146c0f688d325d900862de935b053e440c39683130a36145c106805d0042211499e8be5061101ae00280a3002e06ac06d81890a4a11fc23d80d50b7a01ac0fe85e106724ed439681ed228e471a0afc5bd22060ff42f0414b8b7a0ae41a982a52621036e002825101ab02ec0ea4061802e018406a805f017237a48328ddc81ab035406d8017000a42c40c340db80be018400280d524ea49e40b640d580c206ca043c4bf1f11018600285bd00c202340f6801701aa021c0c382a92206036c289859f0bfd036e9889241220616f404681ed26b6144c2ff81991002012c18a83d0810f001403080d5098a005c05192790276052c29180db24ea49e42de808d11320a640f680a30a26057c88182a905a6098c8c5808681b749d42919279027649dc2de808d11320a640f6935b2622178415485512382498c05382630692036c34c8d310a260e0a0a5d279027649d493b85bd011a07b4262829904b6148c0c885130bfe066488182a905a6098c8c5814a83331994296855e832349e493a927704b604ec2de93110bc20aa493180a704c6052e0a580db09221eac7b68131045e28b206ac00500c2005c0cd85250146001403080d508fe04ec2628017035616f404681ed236a06440cc89190a0212cc0ed8a0d1562138c55741db802e0af20ccc00500c2035423f813b236a06640c8c0d508fe005c0c840d5800a018400b80d5033709fc0c340d5898a028c00b81ab000a16f4030808d03da49dc93c9275067204ec12d91030bc20aa40fc85011ece03540c8c0b90921035639580d4810f036c05d80868297096c09d8a15157e04b42278ddb02950186030847f02d5057e2de935b107e177c8e082d3293901860b58005002e061411f80610a46057c0c88005220613742de847b01f20a9414f81db0b7a028c10692ed111202ec05a832f1d2503e61ec93db0a36145c10691c701f20eba0c8c005002e018411f81850b7a17840b5815f898a16f423d872d041a22a405a92a080c3018429240d5873a0cbc49240618146005c0d584c5047e061406a815f0276018439581fa80c3001403085bd2472057c09d80d505b61c1c05180170356131411f81850e560e740c8819b0aa63d147cd8345266907ee1ce81910336154c0608fb481ab018400285bd0bc2057c09d80a3002e06ac262823f030a16a406a839c8333028c00b81ab098a0b2a0afc47f00c3028c00b81ab098a0614002806100d6028c00b81ab047e061409d80d50e560e7206ac1910336057a035c5bd08f61cbc39091c715b217fc19181ec80c30b6c38380a3002e06ac262823f030a00142de93110bc2066414b81fb0a9e07a40ed81ed00c21204035820508e600b425b850101aa1ac41ad847d25d901860f6847b0e5a0c4c3788501096e00b49bc8061063906662de85e10b9207f49318339079607b445088bf1152223444e8653032206641db935e85b7028c00b81ab098a08fc0c280050b7a21bc8b386d3054a178414b847f02760b2e2d4839d057b06440cd8fca852f005c00285bd06720a5a15cc72d06264c3a14bc1ed03b702ec3b14017802e076c02f80b91c5d05b605d816c83b700140ed801704d34d3405d805f20f1076e00b81b380be02d476141298b7a02440f684ff0422033c0bd836f0251029605d8372802f06cc00b80050b7a02440f684ef0422028c052800503b602ec05c809f06e637646fa82a1000614ec88141db800a11fc9a6924108f60a9c0ed8f8321720c1480941db8d1a02ec83341b3800a08442de809103da13bc0d9816a82533d4c1d28128802f02ec00b826903b509fe8da852484d32a8c6a9837283b7005c5518005042200142de81db03a9005e00285bd012207b4277821103664d3400b906284a316f40edc86f0a49075605a8e8e836702d423d8ebd0d1a3a9a002c0bb0009029e29184528113161c05340878172375202cd139249d008e26880868017150413d81b2800b001405a8e8f20ee126c05c8e1124f211fc0b290750a7e002c96c91f31f66418c0c8902b0ece216c011852308f6149c8334023a0ea41dc83d837104c610b438e400b88fe41d40728f6d08f6117c09690670f9a103c3f7907309da0c1a002c31b016a017c0ed800521863b0c4008ad1057100160ed800500a601bc00582db10022b4423f901721220c1485e400b9002) (q (ReplayFast.packedGroup 6 0x1401b85f705de17ac01c8e4320be525c24e847b1e3e159c00a82ed247a150c3e787c70e761f4c9398f2f0a463cdc3068598802b17dc00a4039800a17dc400934d15a20afc7994037800a01c471480391c5a00dc70f802b1c220bbc2688201093636d402994311bb101c601c8e2d0b6a00ac70885231c6218241008db500a620047018dd91bea00fc5fd4039800a37240158e11007236d402992bb1bb2003c055818d00e2123c177927f1bc901c60028dc90056384401c8db500a604ec6ec80371c3e38a41778295098a134425f812d14ed00e603880051c5202146e4802b1c2200dc70f84a305de0a5408988c31bea00e424e81a9003601444f48e030faa16e413c874b0f1a1f7c3b9809909de13d41c9816502c237920d4c0051b9200ac708849d0b0600dc70f84d10b92128c0cb8cd519b2334c66b912901560adc701818d1a0616e413c8d4b09e213d427992250a8e14f46f2878f0f2218943f092130fae1fe4411878706ce094c235850f0c3e21845df4113800a00dc70f802b1c220bbc2688dc90946065c66a8cd90bd60b8c2bf856724e6329c3ec860d0fde38c45eb8de5022602ac909844b18e2070c2758a870d0606a2089c4d1011e003c00e805100c6202463881c300462a1c341811303530e2c5de4071848e014403880051c0616e40158e1105de372401b819719aa33644618df50072072413c8251244a47b415b8393015e3dd494f8de5061606a2128c005093a00dc70f8dc90f1e1e4c3e587d70ea2493c9cd80991bb2133c15194c8848f00140158e111b924b7c01b8cd519b23fec97093e31c06379403888c321a237d436f81a985023862038c481006f00140158e111b92065c04785eb00ce210c23c81a91b6a00dc0388e28835300146e482ef08f20b8c421818d1002014c6fa8dd90a86000c93f82511c3100de00285031b9200ac70881a91c5a380c0338ffb1086065c66a85eb006e09f413c8e1905da4b049d9852508ee39ec84b4037800a37240158e11035238b401d849d094e140c23c82e31c0616e498c82b71086335466c878b05da0a6c0ef8de527da00dc24587490f8e376470c84110131077e0cb9213033e14941238e64835300146e4802b1c22380c98c82b7040251346da880105d900ae0d4802b05be03ac02a8e2d0c16148c718843b287237d49e4914327964f3470c86db0ac106a601581a91c3e128c16f80eb1c46015471685b51c52134424d945d24ba376496c8de4835311e4002802b1b924c6415b80551c5a38ac4fe8e02821f13446d389e880ab00ac16f80eb013e37d40878e1f08f238ac701826f0392426c02a410f800a00ac6e482df01d6027c6fa808f1c46380c02a878f0f221d7c3f287f9021e376471e92d91c32379407c8437072a1fa471485231c62114c3088c46821f00146e484bf035204b46f284e9091e1344714402b84d200ac087847b2145043e01582970bd611ec16f80c1051e3a9a015c02b052e016c7fd91d305be17ac08781df051e0ae2087c2df021d077e14b85eb0e7e17ac14b91d308fe11a4a4181df05be095c14c82cb0ace480413f8185047e0b6a13fc2970bd6474c134847f08d2520c01581df05be095c14c82cb2402131402d8083008e267c95885670c1e09fc7fd808f028a034c16a8285069a0b3c16d815703da1704934930b0c8e0b740c581550daa300c6008bdd07521b8c25442dd85be510420d8bc885b7183c59542cf8c1e0b3c1ee85430456101c82142cfa97239ba165c2df00b63fec8e9899f201a2af40d682bd28120b5215ec05b1ff6474c1b5821b2569095e02d8ffb04ae474a13fc05b1ff6474c16f80c11d7a095e021873f05aa095c13f808283bf00ac14b847f0bd6039c14c81df050d0ae60608cf28533030475f41df852e00ac2f580e723a611fc23494830c1e159c06085231d8a10ec3428c81226632da015c29723a609a423f85eb08d2520c4cf818d05be00ac85e856701823b04854829921764d447e7927f1f0e47cc84881df20a50a66234850309a24ac46534297800a09a4799806d013e11ec7818ef51e3e0f74929426988fe001414c80c10572172416f8269052e11ec15e85232182202c85242bd8bd60af496c8256857b0af47c2880b1ef10af624d803f2966429c85c945d21410a5e2e4826908f60a5a14cc7070a4a11fc00280c105320ae60368f31248211ec136880b1e3d0a6638385c905be17ac047805b133e09a49bd851508f60a5c021924124f24f340f6873f046a020c8978382852f3a9c4058ebe851f016c02191d30e7e3fec9e8808305aa039c1b6827fa5b25022134c26d2482084c76042519aa62b446f242499a8a0f1211ac4c303f24c7a117d3b7066a0df4187420589f21abc0f641fd83fa203c88e41ff8a524b1a0fec53f0ba502ee8d081f90b8d0246048842081730a3c7e440b58b92257c8564005816a0012035c47f013e01aa002c0b90176001409941fb87a2440a05bc317016d04a60d89102813738f4024809b054e04a20edd103107e4c420aec29b05b902e605c815c83630664988415d82ba02d40028e23000a02ec758934d20d5057605c81b1016a057400280bb20d5057600281db100211fc56890871efa001494e90a9007e126c23187cf0efa40240ae904283b7001475841d58f6e08d20d9c479293d06c60028e228357380c8918e2a8337) (ReplayFast.packedGroup 6 0x423c116806f0a8635cc6b885bf0542014c0cb92bb273e10cc09d8f731fc6003c09580ab075e484c181838d098a421c29284bf0e66176453c41238026015423c814f25b2123c29284c5052a034c23f920520c60a846b88d730245053e23f8013086606e2073d30b0e0a005621780ae8027015403585bf0b7a124c71e93ab22f205fc009800f225202ac00a836d06ae0d8c09093d11fc611dc07386810905039e8588480802b01ac02a9179001e02ac89485bf0b7a005423c9333006f146423b401580d601548bc800f01564eac0bf91291c2e004c8588e3d0b7a124c00a80e705be0c6c28c84c5090212e46ce8482802b01548bc800f225201ac2df85bd21b202ac0c693ab02fe385c7fd90b11c7a0aa40b585230a36146409d848105be0054129831b25c234d4694927f1b1100562c184c50b921b7c18783f5263617a42d4801505be08bc1d781db006e085c54f8a53153a1a840a742178c3e17b44118a9b1f4a294201bc3af042e00da117c13102563e4469292e0842f076c2f6870f1535076e8958aa51492464c52c403783b601cc01b8aa083b72f445e68709179d05ae02a9179001e16f4073c1bb06c20d54073805522f2003c05580131c7a0aa42f485190daa13146bd40e780aa16f48bc800f03760d340558e3d0552027c2ec91730a4646dc200406b811a01ac44c816b01cd076624c91288137019c04d41b78376018c0d6821682d70aa49ac85e481cf01ac046805503da13f47dd8899211a027c843819524fe3dcc024913f06d205940a6908480d702340f6806b02d6039c70c81b7086606d20dbc05501ce06dc055800f257606e69029062836f039c70c815724ea06d6061906281cf01544cd9279269a016c8e980e702ae12620ccc469090105ae02a93ab22f205fc00785010a2a02aa0a4c02b1c5d031e02a809ba21211da035c08d00aa07b4286806b275645e40bf800f0a02028c055406b80aa143404681ed20c601ac28080a313364812035c0550a1a418c0db920480c304ec6a281ef015a14349ad80610902149436787210ade1912030c4791086096c29292130e561cbc1c84055818e02342de81ed013613fc035805505424c440ed87210e5e018424685fe80ab0c7402a80c3059d026e03580550136035c0c3927505960154167809b00d6035c0c392750292030c1834149813605d402a80c700d6035c04685bd030e07b493b927505b613bc0da875d0eca43fc1ca80c304f901ae06382a922064c4436a85bd011a07b403581ff047214b428985fe80d7027c06382a92622440c0b5859f0331015602a827f24f2490415482a70136035c9a6808d0b7a07b40a4852500d6055c0eb8415060a035c26281d9045e309460f8b530372039452582fb01022e62117c4370639076618f824683af16f415482a71a8a498c2f041498136035c10882e48137023404d80c70b7a07b40ec9241269a11fc15382a905c611ec14b831104d207fc12381d7060a083429181490a860aec44c83cb0646035413183951889076618881d9059d01869a68060829316f422982d30e4605249b2409b818e0c44281809b03b201ac16741d980a60e5a063c05504fd01ae23d806a80ab01549a682cf03b2015402988010542031c117934d0256091c18282e3063e09dc09d8a3c83b3031c02a934d00a620041508257057a0c2c13c8277098a04ec135828102862902063c05500a60c4402a934d059e01544008053269a354c123927502ca0a840958323098a04ec14c814324fe031c52081bd0a76076453585e907de293202ac39700a90ebe51d8a350bda28da1b9c4bf14d5015602a831c85b70dcc16d42cba0c6030c16543a5862e200415f439d818600aa1c9c39300560e5e061831c8727014c40083931aa6091c1888323082e0a621c9c80100a600ac123830505220c421b9c0c3057d06060c0927880471284011428982fa04120ceca1d0512351419e9263143e28843238a1b065e1a242e5819c86d70d843a94005800a3bb21adc005084909ae002826a85df001417742e7800a0b9a176c00505d9050e002814286a700146e54343800a3cca191c0051dd50c760028f0a862f00146e14315800a390a188c0051dc50c2e0028ede860f00147734305800a3c62171c0051e050b760028f1e85b7001477740c5800a0312167c0051b910b2e0028dc4857f00146df42bd800a3b62151c0051b590a660028f22852f0014798428f800a3cda140c0051dc109fe0028f3484fb001477e4279800a3b6a137c0051e1909a60028f2e84af00146de4251800a3702123c0051de907fe0028d12835306a45218bf709ce2fba0d4c1a9148213945f841a989c6138452341a5823a10ac26d416198ea29b42738c6282270ec41db8a4a810b109c057407b8036003c0804071815a0b3498693bf25d202bc8cf8533061a4a7c129857c806f2a7c3848a9c805700ac01b8015000a41ac7858d6900e241dc23f907523a60adc4cf85eb08f6419c1478e8f00f6127440a88170f1a1f243eb923d2752152c93990cf1fda039429d90730012011c0d2902b0e7e05bc2dc928280f7001423d906720d63c2c6b4807b0bd63a3c24e80850a4641cc268945d17ae3db47d9873f05790216002847b20ce128c785847f0bd651b48e99075056e41ec30685f50b7240aa038c0051e16474c15b847f08f641d40ff9066802b))))) (q (q (q (ReplayFast.packedGroup 6 0x28fa00ec01d001e04fc991824f224a0e0c5b8406d80820f5c060806c811f394c002406d826209c202ec3e924a1015602a8005281e016202ac05500b34f8c0024055800a13ec0d189831096006c0318163045e4344a658016807f51240024039853a4b2a018c0050a1a028c4cf4021811e0016002847f00b1001601c8055062a00140f9806f0475001601c8055062a046401f8469007212042de935b00aa0c5401882df06360084002812f053e4c4488181290e5a0c4ca638601041a146c28b82c7235201744dc400580da00e402a83151fd200141a3824680db01b401c4095894213443e987e305860d02036c055222e0c5202cc041050200e201fc03900aa0c5416e847b298500e614c8343007201041cb803100a6080418a4039807211fc14b40398072016401f831480b300e40188053063900fea4b831c807301b41a186150186010416f8031007249e496c8165060a0c8c23d843705ba05341348523014e1b6c1ad8c8880730604018c03100720c44020803f062a01541a182990936511c19181ef018616cc171831d0a4620046a9824706b611743ad403f83e600e60188311053211fc14b8039062a127402c8523051d00e614c847f052e00c418880550686148c24d8059051d00c601c83150062445a01cc031052e09a4188829900aa11fc1a180410a921f1c3e9946308f20b72018c27d062200fc14c81430062010404a816b062a015401c82d882d700c4020858303fe05ac18e8021292d05ae018804105be11ec0b582dc812b0a640a1831104fa00c40208583048e025418a849d068a0c14128812fa92e11ec14f81b4812b0a640a18311007e150c23287c70fa61f3c3be8031008209a402a803908f60d0c18e82dd2846102a018c03f025e0b9c1238543045a11943e787cd0fa21df43b0874700ea002400381dd006209b40b2809501420c52173c03f017a0c5402a880105b30d0c18e89a305c509fe23d804084fb08ec13e805504fe0e4c1a142cf88fe01020b5c49d28ba05aa02cc4bf025a0162005c5410996002a15fd27907e24902130c26115220a0e547858b152509862b884e709c63292128c31d1f5a0b8a11dc02b04fd07ce05e804083db3fec0f99128810b1b8c5464041808202120adc42902b606b20edc629263d01060608e110082000c71641ab8a46065c16680af1df2146c46b415184aa0e9a001c003040236d2046c1970da60a7c4378449299e50342e0825d071a470a020c2cf011a01020a4cc87279a2cba06ac08f03d9024e2de83ea80830104042c0031b6901060608e10802f0e840d080848007010470880170006023628681488007000c716406184ee0982001c1490082384400b800300820184049880106320bb2001c041002e01840498dfd00a620046e98deb0a8a000c7004061802e01040468dfd10a2003c03040939056418a046c01700824f2c0468ded10a20a749dd408d802e01840078d3a80c30104890829d1c21005e020805506a60c5c1d2825104f6072424d85450632513472b82e7056e005a020c061013e01046fa406180c247cc96c8e23009244841368de509220b7c0468e2d1c3210dc07c8e030b6e0e5404985231c5213d428581511c3e204c23c81aa8127386471684530db638c43618c4a80c304ec04980d51c4601848a1826d0a4638a471682cf1bb23864096843703b60a5470f84d114da2a2417d8b3515d628c20edce030b6e11e4a298e2a81ab010406a416d898a285a049c041012603569e58df4812704ec16f823b08a6388c2628dd9025a0dca030c041057e37e46f98dd1089e37ac13a85b728a6126c80a84bf007e11e4a2387ed1be2377c26884391bed01060308e2d0082126c88987cf2896380a030c2df0126076c7018e230082004c14181d1086e0c1c06a85231c5205b403084bf1bb24b640248de506d2142c70f4061875205242de91ff0742086466a84650a76440c2f0806103221cbc6f28395188505b60a4821909de335466c81c905060ea43e787c70efa0b6487d8de51c5611e40b64307802605940ba913f1bb1035600983a908a6024c71181c903b602340a48cd5043216f427785250576084405184f70a2208341b78de5108603542ff839505b212042f08c450b46169c3db86bb067e0f542ae42eb8902023c03388430a32145423b8ecb26110b6e8dc802a85a72ea45cf83ab176d03c69b380f0839f0bdc17d8c6681a318fc06881ce8597197436b42bd883e0f6c1d042a7825604c47c042a3a16e27f4826428180aa09f605e831484f3023c24985fb040a1482137c27b084509ae263921482db08642de84fd09fe12040b68467238214942f0872f0e42018429c82ea84af0d7c03181ba847328940de8a6a845f069c9fd421791321d320edc055054506e6029829d030d06de8f9804900a62e0a030c21909fa13fc2de850d05564b6403040158dfe069c00a41b5a2ce052c881416b818209ba091c34d0375043e250810e81eb16f41bc40a9a7a202a41b681bb02a6086c01640b1885e03d2009c08d002617040fc85e100261704046805503da1ac427f81f9013e0aec9da85e50b52167c15085ff03b214940328733166a06da035ce17074e10a4058401380d616f40098123029e418c1ce9092829f015424784328247048c009805500d616f407385bd212600ac0da85bd212600ac02a809f1ff2) (ReplayFast.packedGroup 6 0xf6010800523d2148c03b823f25be438c59a82bb007e114c8fb8451007a17dc2869087070a0e24020809306120e7c452883f07b202e41978fe30b623ad2049c005166a148c2288389070a114c0cb8077060202bc98c851501aa176c049832f0b62023c75a4077a75649d4229401f8042001401f812900ee123c00983a901f2061c0a7809d0142003c00f83c303ae048c19a401f875205d400f407780ee007600e818480ef008400281290576148c01f91e9047e04bc06284c5008200c400a807716422c7c587870d01ba41ea09cd06301823a72097c021000a47a415d8523045e14341d38015025e17a42f2837724c60f9c843412f800a17dc09d804105be0a7c84383c315da0cd43a7836707060a9c0ce41298042001415d852325be00fc09781290bee01540cb822f027606141d38139053e17746a286d901aa189c317865d0a2a0d9405782ff072104e61878139295e0ffa09cc249210d04be002848f00260ea40c3809d0142003c2ee80ab0a2a0352094c005007e131429180c50082267c9a8803108fe2f2c11f81851f4e01dc5908b0f163a04a406ec0c10649031606180bd1d19017602e80bb810e001401f80c1018601049a88eb124f249041fe818680bb0014262805d25be00fc04380c1018601049a880bb047e06141908b0e817700148e982b724f249040c383f7073211fc05d8f5f1e9e51347bf40bb898a42a4804949f18ca308c06e8a6f027a0e2c5d7822b05f608c48234087807e41aa02ec03f00ba0e64043804081130bf45dd4087818641aa03bc00501ca030406183210082010c264405d800a00fc0de81c3098a01dc02e80e5010e030c8e9804080ef01dc061804108fe4a72043c2b7007e0394061843b008211fc29182a32165017600292df14f22ddc09e838f0716148c28d8bb907060bdc83d403f8042001401f805b023a11ec02192df003a49e40c393cb0bee132405681a50a460b941cc847f098a49041fe81eb23a6267c281805d0106133428d851501aa0e0c2fc907b010e022480a90cb1fae105c7c7408984c20ecc2a186152045021e0e182fd098244ac54c8a9d01122a4202ec021000a047401f801d24f2061c92083fd07ee13149e582e500860e642fb84c90a46016c23d92df015a06940f5808708fe05944cf91d300de017409e838f071602ec062851b0a2a035417085f920f61aa417e92451785031626282f7018a03943ac87a506e230a46508b09193102ee262855d017631a407282fb029102ee2708c1f167a3192043c005008611fc93c92410bee07ac4cf92df010e04f41c7838b017631d45d68c21167a31ba05dc51b070641ec17e92dc810f00144cf805b0bee020c26681610a36070c1c18a8905fa41ea01fc005023a0074020813b007e02ac007809d2242061c1f881b90262131406180e5047100fe0208131000a04bc08e808727564d2c04e800f0142146428d8523098a4f2409d80bb0aee46dc1be93ad007e28bc1a68367071229342608a7f150629f49ba81bb0c9e1c2417d823681770084002811d025e021c9d5801d034e054428c851b0a46131405d813b027244ac0a181c114d504e60108c61080607e416540878042001400e811d034e04bc04e800f2252028428a80d502a2146c291826d098a02ec9e4813b25be140c35f813908660bfc18088511072058c0ed833d07221a542d4915102d64cd47fc8c6d0846021a0b5c3b50d5636a209cc005034e114c15680a30026477c0a681751ed904be002811d003a061c1d48013034e04ec02092df098a148c28d851501aa04bc06180e5053a04e40b54143800a047428a80d50a320ea400981a725be050c01f829d02d74484007885126e6058e002819722ee171c3198641243900fe01f8040829b053453882f7146d053617e82fb1459050e291811d279604ec0a1813901ca15dc2668a9d05fa29ca09cc005004204741d480132796007414e81512242003c8948851141208d40ed81390801050e00280210a4604741d48013279604ec00e850309c22a24387814305be0a740a8912114be003c465912910a2216450482350e8229b40a68a8a828704ec072857705fa29b2097ca830a46050c1d48013279629f4266812f14fe058c83d857705fa29aa0b1c00500420ea4009850305be0a740a8912114ba003c465912910a2216450482350e8229ac540814d86ea16520a1c3a900264f2c5178a7d05f604bc83d829d14820c3c1f683f5149a2a040e985cf204504be3858713031e2a0205dc13b000a008408e809d001e44a4050816d034e007428185230a32145450c80d509c2287c0a88c61099a287450782fb01ca4d2c1668433060202ec50a83c314421c6499a411d80ba4a84002811d0a464b7c00e8185047e01742628119027604f4871838f071617dc4cf8b0f163a2b0428d82f7164204a6388907a823b0014291801d030a08fc02e8131008217dc4cf851b0a3213149508b1509ca2c7423f84cd22663e9c45b8c6d20f5046626292a1142d029e21c8004811f0014036c5f703e5017600280bd008217dc02e80c11ed9017600293510bee127406094471f65007602a801d2376001201fc0c301c900760108005011e00fc16893510082148c108805509f6068c4c1884b01aa081c13c811d1ac6058c02e82bd074233240bf83e507c204ec03692df27c64a8c00e8a23037a)) (q (ReplayFast.packedGroup 6 0x200409d80b88017008c00590a708f24272005c49b004642740028023011a42ac045800b090a16d430382df063617dc0208067263201dc15b84770aca43cc2fa408b8116410a046c00500464efc84e400b85be0c6c2f5800500460154303800b011a019c84e400b800a17dc02090450016402c10088011d6502360029129056e16d43038023094e427403b92e508ed021600285f7227a23d4186404f810a013c51a8593151d021654c8a370b122a42027c5850b1a28ca017ca19142e138450f4023800a0154049802300ce11e4017925b0c6e11da017c0050046005c02e8055007a024c23c931910864fe4033803f032e20241b2807708ee3f8c91a862b0c72039c017838d23360bfc39980d5011a1b72017c0050046019c4219319002e017402a803d012611e403b8477246a065c9fc88091cf63f8c31c8623061e03540ac8563092a00bc0ad815704da18ac15b85f70082013c0298d53100204ec36e833d010a527c047808705a601cc54a408f9ff2513481e94b32071021e1e183c9079e0ef460c4085804a3ff48488a4d14ba0edc540404f800a008c03388432632005c02e8055007a024c23c807708ee48d40cb93f9101200fc1b28e7b1fc60c3c06a81590ac61254017815b02ae13bc13682b7009e03b4159832908061aec46c80851d82430c85d9053202e12742538d02810b0804a3285b51d85013e00280210046019c4219319002e017402a803d012611e403b8477246a065c9fc88091fc618e418780d502b2056c0ab826d0c5617dc020804f03ce00345a086dd0786424c04382db212101de002805d27f2005c02a84d908e218b431f80850121008e00285f700ee008c029813a8047001403b8127012600f4383805500ba005c2fb804111ea0504225830f061a09b415b808f1d4e3af4268946300461f643f784e91d861934a3187dd0e8e1f543e4878d0ce6128402b8035097a01d47608cf105b63a0449a849b0b6a092c133883508c614ac3a14077800a01542fb804100ee014c06880bd1d79034600285f7008202f40028017007a01dc02985f7008204c402e803f032e0b7c18d8ea700ae518c01187d50fba1a0c3e48747000a17dc020803500ea06bc760822710120d948898391065639ba03bc0050bee01040988076816b13447fe8a7680ef001402a803d00ee17dc00b84810126017401f8197016a354c40080b922ee0d9431985070482171c1818aeb01aa02bc0ab80a08173112c12985c2816b131416f808f06364a8467a880906ca43445358693061e0e440e0811907ee062a049c005007a017401f81970bee4efc166816900ee20242a68480810b00140338eff08ed008e02b802280bb0014031819f015500f602a8524802f001401f803d00aa01740cf8017010a1492046c15702b60ffa030c5f70331005e02a80170a49013e00280210bee0b140274017800a01740cf803f007a14340cb85f700821204a0793f92632005c06a81570a3e49d423b8e7b0c6e178c2f0880902ba0bfc3958061011a05dc75f8e6f033608b40e08bae811b00142fb8041017a3a7a030c32f0119005e00285f7007e00f424093f9281e005c02e819f00aa14340cb84930b7e3b2c23b925b11e2136440481f10c5a024c162855f016a014c00982a1067a0c3c89380050bee04ec02080c501723e1480a90a700c24142062c131048902e623080b9017716142c88a9a8173291452783bf14dd02d600280210c5a16fc2af85f7281e065c2868ecb0b82039c020818b01a203cc07e808f03363ac47618e9f0262118454b85ed151d024e002805d00aa0a6c0ef408d800a17dc0208087817a3afa042c0050a1a17dc0468125299e1b4c224810d04790176002803f007a210c0bc403f800a0b240d080ae807b001402a8479052a14342fb8041007a02ac0cf803f06a219f40a080871aa601742d694cf011e33bc6758cf91a0a341c26881310109021e0478005010e00f4055819f0bee00fc1a8814100aa11e414a895b052619ec67a8d551a7e0a846b982770351021e6c4803f800a17dc0208087003e0014043803d0156067c0cb847912b601dc1b290d10dbe44a415b80550a1a17dc01f8040810f001401e80ab033e065c03b80550542125c292407785be0c6a01ec2df00ee0c6c01e4077800a17dc00792bb035d017614f93a30a4900f60028063032e0d9486886df001e4aec02a895b08f214342fb80410a4a202418682b7007a00fe05e8ebd1d023a9c7378e9f1d8616e45148e7c807b0014036800f25763ac200ec2af027e2ae2001c003003a4f2401f8eb1017a0304177906a803b001400e84390d65000e01f80030a4642b200fc0bd1d61000e01f801f00ba42a43838003016a01dc020803d017a4d2c7584077800a00fc02e85f724f20a1c0434003800a00fc00f805d23d242a48048545098a3f0c7be81670e0e01dc0018b270732010409d812b1441000e002803f003e0174854870701761b6c2fb8003269602f41904077963e463458b405d807e148c856803f003e42a4002803f003a10e402e8187053a448400788512156410c137900880bb001400e8439030e007c02e82bf008200f60618086803f001400f801d091e004c018c3a9030d007e002801f166a148c01f8077007a024c062845500820d348e98031274d024e0028b3525be17dc0cb8445008202f46778ced06c9) (q (ReplayFast.packedGroup 6 0x8407c40fb800e03ea0f6c509000907ae003842c83cf0084003821e83cb001c1eb41e380420fe20efc0070809077601082f083b70824002411f8042047a0ebc36d0009074e00382628393001c17441098042042206cc00701b102ce00380b28033001c00c4029800e00a206fc00701bd0036010800c838b001c8ef41bd83ee00120dcc00715fd06d6010822882230084088413f800e04fa0d7c00715cd06ae59a80048353008444c41a7804208920d2c0210445068e01082208343001c41840b7800e02da0b8c00702e1067e003828481d7001c075419d800e1da20cdc21900090666010938e8197001c0654197800e418a0cac0071e21064e003907a81cb001c072418fa01a00120c0cffb000905e696f800482eb0be4002416fa54600120b6cd81000905ae909800482d3082c0024167a81e00120b1c021040d0586003935282bb0084101415b804207e2056c0ad000905668ff800482a300840f2406580ca0012031c0630009053e00390768293001c83f4147800e41ba0a1c00720e504be003902a8257001c8354129800e35aa093c0071ad104960038d648247001c83c411d800e3db2079c02101e504660038f6e822f001c16a410d800e3eca07ec007089903c6003845281df001c22a40ed800e41d2073c02103c5038e00382b081bb001c15540db800e0ab2068c0070569031600382ae8177001c81640b9800e3f6205ac00720cd02c60038258815f001c12f405b80b60012055c00704b5024e0038ff08123001c7f6402d804200b2047c0af000902360558004811744a4002408783460012042c0071cf1019e033800480f7001403d810128aa02aa038c007008204ec1eb804e80a70014003805280db001c9b380f120fd01a61c7881c80c3001401081ec80a705bc8f581ba807300140038256806700140328215225100c6003834d06b21152012c021000a0f0405880ae803f0d8c1ae81ac801f003c54c8a9d0b0e2a42007c0bb0505002e7478007800a01b40038005003e21440078038800f0014012801f059a02bc0c6885100a214349df8169000e065c0058eb71cc633fc755929f08ea3b22012c005003e2144031800f059a02bc2868169000e002c1a4834b007e01c4043854d032600e49c58eb7011a047200fc00500c2007c034803100a6001c00585f70082009409d8039098a003c89480ab06da04840198477214602d485d406980a6000a00fc0071d82001403481970bee007c17584791d4d007e00f8cf50042001416f831b00d20184042822f0a460aec37f800b02a24b7c0cb836521a21b7c04583d90db220fc7f18690811706244d3808f01163b12047c189134e49641c483c31d3d022e1608911051a2cba02ac055000901a6030806908f23a9c75e8005001617dc02094630fb21fe43f48e5c80d300142fb8481000a002c02a403180a6002c018406180163ac402980610063004c018927480c3001c854405580ce210c98c803308ee04841b6401f80c20012003c005000e007c16f831b00aa08bc96f85c90016148c034811d0116021415b808f1d8a3b0c7408609289a39bc9608189134e1b6c74f86c31661023e00282df0636065c67a8364810b001408e82df063608bc96f8197015e02140468cf5253d02360029129032e002c1a8825303260c340c4947f00f5022e002822f25be065c00582cd02d221442a68085028e51fc222818900f501a60038eb0803f001c75f8005011a015496f808b27f2019c00382df0636487498c82b70936021c03485f7008207f400f8e810d86513474f92c11cdd023629180548117001c75f80050116015404380690bee356c020408b800e3a9a043c005277e06aa034c0071d85015602a80071d790156002800b0a0601540038ea7000a17dc020800700ae01a427a819524423ac2034c00700163972003c00700d101de0398a5714d20eac53a4069800a200402985c9032e002c2fb800300ee3fe414e8039001e44a442880ab06da00cc01f812100d2021c045901508ae038a045c0050016014c001880100ee3fe414e8039001e0db40558121225221440198069010e00fc2fb813b0082160c292870708920c9c2d6808b08b6023c70e808c8117001419d91b10c52022a047ca93148e173454e408d947a293c2e68a52810f00142fb80ef090216bc18740778042001400583a901f217dc029813b1002172402080770072061c00780a12252214405582ff060200fc19a84810a4a116c019808d0b521cac043816b14e9023600285b1022e2bd4045c0e70e6500ce0028fe30a6600ca03bc005001601560cb806708f24efc421931906da04840348fe31d9600ce37580d4800f001c0298003006500e6029800b00724482019c00504f60724005944d26de0adc1139129061a02bc0318182800f014c7b080050bee010400580530256000c0198801032e126c88982910f9a1f443ba8747206a4d2c14e81652242003c055818d007e071421a830f044e097403a8479000e015c954903e807f0d3c948403d90860012011d3190009007e1008ec4802f0ca4144400b802e008c8548005004617dc020800b00ae00f4821801f000a17dc02080531002031422c80db201100f601190a7000a0b7c18d803d00ba00fc0cb8055059a05a4404854c80ab001416f8023063600f402a805d007e065c2fb8d8906ca080475881331aa6) (ReplayFast.packedGroup 6 0x19e03f804080bf01f4020404380860102022c0450081011e023804080b7016c0204057a50e077202ac5df00bd014605385248037033c00d4015802a078a027c67b00d100f6061800c80730ae418d403782d2068201ac5d9015100a604f81f48047016c0414019870a03ba00bc00b02e60472006c00d0032005c02b803c802f00d400c8029001a019c0c08023007a01bc01b8121035a11e409084d9014a18fc31d862d095e02ac99980ed00e21aa41fd925f0d360e248f78017020a065c36e83a301ba0e6a01bc00d0032026a01ac00d006a11e4011803d00ce14642048050806b003400c805500de00a423c80ab007a019c065812b017a002c06392d9095e039409d879e8033003401182b70052019c23c8035007a11dc28f819b007201bc01b812109b2029405580190d5100e680a8149289a02ea00cc00d00ce00d423b806f08f200dc01e812109b218b45d58181015a0c6c9d983890052147c0cd8019014a02ac027806d045a070c5d74019801a11e400c4035807200d4036c029012100d601a8013001a008c2fc81990aea01bc0148479015600dc01e806d0abe2ce4336865f067247bc0ab81e5027603949ba811901c2429a036c06d001a019c0c08073006a0aa41d08013004617e40cc80290a6a01bc23c80ab260e06440658bb91742039407d8049043901b60068479005202442a180ec806b003423c8029006a00660d98018806b00a400681b708f2008c2fc819909de11c42fe806f006e079409d845700de02ac01a8a9714662a14059806d0a0a126c23187c725b602ec11680b880e7003401185f900de11e401b8029007a01d422b8073036e02840cc815704d64e840f280e511b229e203ac1b10bc501ce006806f005211e40558457027e01cca4f8b87017a02da039c45700de02ac0a4809300da1e6200cc0190125018e0058177032d015e28c809a805300a404f80388053003423c8029015a00340338181004600f4037831b006e015c24985f908ee4ecc09088f1248613645838063009a0cac7928107155a23d49d092991abe07e2031c06f0276003401e806708ee048401b924303ca039453e8a7b14f216140764057801a00f40cc805702ae018a02bc00d033213bc0318057279600e202bc00d00460adc01e818d00ad018e9e4803880af065c0e881650312450c0e4812f021a09b424d8488806f00dc028c03d0a2a066201bc023007a019c2fc8036807301bc0754029801a00f404d851f03323bc4585400d80de0034240401b803603340eb400d83fe035c8f9819725b202f40068523005100360ff80d723e64b6402491210b06003401c84ef01aa516c0cb80bd00de03c429286bf02f2005402893290266074c09880fb14b501461c18192802b07cc00a4039801a07fc06b8049224209b489f816523e6065c96c80bd00de00e407c80b50266043409780fb0052048c02b81310a1616e429184ad01e2074c3ee8a5b273645040a0838f09a6310c1b387eb189100360ff80d700924484136913f02ca47cc0cb92d9017a2cfc006802903364d742de81970636148c0de80a303ee023c35d82b7021a04bc0e9948b03a900a605a81330286142c086400d83fe035c024912125b201bc0db815f0052003400d806300a244f40d581af020d014603780d703fe4b640249121167e06dc0af8029001a006c0f78525015a47cc18d824100a201cc9c38159020e124c199810a80e7018c00d831b03b60d940ba91f102b62bca006c08d03020032028c02903fe035c0af8525036e012489092d9017a01bc37b8051011a00369d09455001a041a028c6e100a2018c0d6808f02c613bc05a8133021e050a014c1ff01ae057c29292d9226a4854014807702c61bdc045808f00c606b2014c1ff02be44d406b92d9242a03542d98293097606dc024912104da44fc0b291f3032e00d421a802903562bac0eb81750a7611943e787b900e60f4ca32848680e707fc59f84bb006a035c024912123e606ac5758293036e4b640af802903ae05d429d84650fa21d1c89a921501aa44fc0c1808f0bf202b418d836506ce01443ca80ff01ee149438381d10b0603e42f5819700e600d403a80c90c3a208c8cc8785096a08cc1078a9a819329941db8a5280e707fc06b8049224247cc0d58aeb167e0a4c0db92d902be00a40eb81750a7602b418d836506ce1e5489a921501aa16cc89f80ff225a149438381ef0b0603e42f5826d032e00d403983b90c9203245df882d09ca051a03bc0d703fe44fc59f80ff23e644d489680f702be14940db81d10b064b6407c85eb032e47c4399928f116216a403b8113026204aa089c461022629845318a2b0ca2172ca2b407780ee0b4a0afc1ff01ae06dc59f91f325b203e40cb8049063605e4291819303d61b6c07882010706057c458876d24b20b4c0398a9f154e1c4c53a42018a26146c0b1808e82bf0e0c33d85a90b46057c92c860527320e3c0b741ff817a002a06bc11d03fe035c001814283ff02d406b812b01ca110209cc19b037502a62978b54803b06ac1c480fc800f001c00e4021800e04e2002c007000a008405441d9800e0764002409b800e026c00241fd8042095200ac0150009031e00380c68377001c0dd800481ab035400241f9800e4832035c06b000907de010821683e7008410241f1804208d20f7c2950009028e00380a281f3)))) (q (q (ReplayFast.packedGroup 6 0xda003c08b000609fc0f784350092001c0e0807c800f016c0468007006a00bc0c0806f086a06140ab819b02720714a0481c30299012601a80c1005f005c0174035800609fc179800b012e050c05a812b28ba0472003c0351bc6001a01ac08b098a070c0e0803500b602340248a17031606140aa814500960fdc0428a408097070c52e8435149a014400683a90386070450b83fd0e42290454182f3245e45f43e24007838200d402d808d00de00e421a8abd000e063c09e838100b602340018181216a131401a8049086a062c0ab815300be012a028c0c50801012e02d808d007200b413f81ef01a603149d8894f0a6e0352020c6d10ce100d6001805b011a06040378049007210d40e882cf008e13140e081c30116010413f81ef0096063c85a80b7027a013c034838100a2062c0ab815502a600d401686290da2015c0f4840080a300340e08b1d15822bec17b864f00f22c6a01ac0030092011c02d808d00de09fc0f784c5086a062c0ab815502a6047c3658401006a00c2025c04700b6023401c806d0046285c019816b0309010604584c50cfe189c319867b033a378c2ac8a7f14f6161c53c4035815a011c02d808d00de00e41fe80e70046013c0b187328063016c0c081bb038a02dc0114029801a03040c94011859e0012006c00d00221c1c1368085262200f402d81bb006202ec03a8383002300341368051010a00a40328361015a00cc01a81cb0022014a01ac051007a011a008c15b007200442ab82d7036900a6025800d010a028413680512286010401a854f005201549ad857b0cf607b46828d751d610156006808502b61c1c13680510096010401a80390aae015404781a90139010688180410375023e01c808f0a49028601e8051059e003413680390e0e030400c8127010a09fc881808f02b6052c41f4051801a067c052800c803300ac0914015806e038a006c00d0e0e031c02880190486005435f80d50a2a0096061808c802b090c0018707002a00f4383802507050146063800d0142090c01e805b011a146c383802500b602340378179007201441c180a3008a02a406280ab02dd0146383802500a20e0a012c045059e0092028c05b011a1c1c28a805103e20352054c6270c621b5a050c7070091022e07280c1064100661548036801b1c1c01e800d015200641c38023008a01260018524801b030c046800d0a36090a012c69d071e0e34011400d817a2fb400681c115c5003605e8bed001a030c0468243000605e428c8bf9004a303438c8c08804b00f40618181011600940e18a48804b011401c918300e22dcc0748c0b03462fcc27080b8801b030c04680bd0e0e44840508043009200340018025019203c40dc817f030503265f682fd181102f605e80c78e0e02a400c8387007a090c01180450005030e01e805a817b1c1c05e80c3018e19740658b8b17ce0bdc06440cb817a031c32e80c30e0e1c4c5c282fb01931a5400682ce818f1b84603870b0e262faa061c0bd0e0e133205ecbe907e502ee01280158402005205cceb10182049205bc21b043a5022059c05b08ae05440238022815f01140114075859e01d4037409d82ce076203ac0750d390106032805b264647ac1bf8040800b022c0468043013a448400280890336055c0eb40a9835603ba00cc1ab0031029e01590be813f172401b8ebf25a2002a047c1fb033500e6047805b02ba010c01c408f81860c6a028c5dd01a900de01b804b807a0b3a01bc037036e027c001803d015100de01e93c90096016c037808d030200dc00281bb038a02cc0014037a286012c02d808d0112060413f93c9014e00dc29181ad25b2054c01680e7022207a40119357071e1aa4853849b214242e4a2e8f84806f450c025805b011a0224037803727964f2407886db00a2061c055816f0d3a19f41c1808e8153016c021808d0302027489080891ea9027e06d809e814f00f4053805b00de010c0468181013a44840ae80db059e02240548003015602bc0dd81c50167086c0798022815f366c0b740ab80e201b603680228153016c046804322420b3c044809d015205ec0eb40a980864484053809d01b60b3c037805b011a061c0ab815301aa039c0169235004607a49ab838f0d5242f2053d3cb23e600f402d8043011a02740bf8003087a075c1f181a6810b0214052c26d013f448401e8042810b02140b8808520a609cc0a74085810a3b0204dc05b00e20182042c08504ea002a042c2130109024e0fe806a811f448402d806f059e0adc0288089010e064c86089fd20ad02261a7811b022a069c01181e103cd021e0eb80a32189020e02e80ad06c902065a084c50006005c0e081bf0186030413f8eb1064207bc0408a6b088e1492040c38f070e073c044855c80ff0e1c45b80e5005f0eec0054007898a031409f800715ae2b5417b80e4803b016c0468b410316021c0c082cf04fe131429281ef00fe03f400e8385032a1cbc394834d004604e4023849327fe077c1ef826d0a761dc4853802f08de04b4728407f80b60234043827f03de13145a0818b00fa01fc06080e480ff01bc5878b1b05fa065c1dd83c7075a2c7c9288b0480fb13141908b0f162a2c6c17e816080ef39742988e9e80eb0d341a5811680df016c045404180de02ba011c023008101ce09a804080e304dc020406d849a0102034c0810081) (ReplayFast.packedGroup 5 0xc002c001006d000e000805b007a3b04167809e8003030c02f800d00b600f4167852304fe00140f780151d6200ac67a8ebd00163a9c76184d1033616f474084ef01ea0254898922100061ddc3fa800900020bec17a878d000e009c011826500ce037403b80c3001a015401e805d059e148c00280190022007200cc00d007a015c02a85230156006c0254015801a009401e80c1093a09fc291812b0286006405a812728ba4d0c0cd811d021a011400d81570042040a008c04900610036014800d006e0042006c02f007a009406182cf000a0164021912101121724006803d0056005202fc18d0049016e15b805480af030c0c04055807a01ba01cc03900a9014601c8050801b0034043404f8072013a029c0390211013601c881c809700e40d140358072253a001c00318e5009e0018bac8047000c5f14015801a431a009c0390c89003e5f08003800600d4007803d059e004c21b8015006e000c01a803d002610dc022805b024e008c01685230035008e0138003007a01140078021015e012c01181008097000c01e8027004202bc037821b006a003c1678013086e005402d808d0302011401c818902aa01740b5919b00da041c0689135225a0dea019c02700f6008e9388c9e80430114039809a802b016c046804500de00e4291827f00360014088802d00c6086c09c8fa3020601cc04d8069009e1dc40944013807a016c0468003008a01bc0078035086a065c00a80130a46006c016821b02723e8c0818073013601a43b788b6802b00dc01e800f006a09fc84881970a4620ec84681ef002a0bf40cb8bf5004203042688e9a801f00f4167805b011a06040018045001e00d4029804d02fa00cc02b80228067016c0468033009602c2029c06f00720ca4029805f015e00cc058405f80b602340c08056809b013402d808d0302000c022806f001e00d401c80bf00e2014c02bc5232169014e022805b043a0dac02a404d800601143138331009a033c0be805d01360402026c003066200d4368862900b60234022843500d61004044852303ad003e01e800e8097148c01f400f800647cc0298435006a012c026803900de0b3c055801f04fe015475f805b011a060401a80030a46006c85a8111016602bc5a881c3001d015602d8181010600c200fc05b011a0a4c9ef8523003d014e01e8003059e10d401a804b010a070406080ed083a053a028c2b71b26014405381c7015a0692025c28b02ce012a028c08520a24b3c85e404b865a1b4c55d817d01263eaa024c2a522cd00d600181d323e600be0148011801a3b12003c6d322ce4c1c13682a50a764bcc7374003807a016c00180070022)) (q (ReplayFast.packedGroup 3 0xc02380cf0156012c02986270c6219ec00f86dd01be1cca001c01502ca006400180050182005a00dc003000e12746c4816d1b1e51746944019807a00240618045043a0dac0048011018600f402b8007008a0874067802100c202bc99d8032802b000c0608001010a000c000805b093a00ec04c87510f26053c048941d025d004602e8009807a0b3c0128057007a00140008009000e00fc21e90b5016202bc11f80850006000446c846e801300140018055007a0004012803b0012127c0058011231202643a88793008e0144003803e8023000c20e80c101b1002e0008084801300040a780c10005001e291800c8007) (q (ReplayFast.packedGroup 2 0x5400884c5016e013c02686cd070200c400b80010116003a000c03d000e00240028001001a000c0e68011098a005413f81ef01a607a40718041006a004c19b8732802f01540618025007a00140048003008e005405b804d00d2002c008802d02a6020403f40158036004602b80110012015401e8001001a) (ReplayFast.packedGroup 1 0x3d0006011c00a8005000201b2002c055001200f401c4001818600940048055007a00140058003008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34686 : (runProg 6 (evenMask 217) (s34686,get4 s34686 0) p34686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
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
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h34 h46 h80 h85 h98 h102 h103 h104 h108 h110 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u100 := (R (R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104) u120 120)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s34686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3780,(R (R Z7533 u46 46) u110 110),(R u1 Z3 1)⟩,⟨Z931,(R Z4718 u120 120),Z931,Z931⟩,⟨Z1548,Z5501,Z1548,Z1548⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6811 u85 85) u108 108),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u100 Z187 100),Z4110,Z7683,(R u100 Z187 100)⟩,⟨Z1105,Z5027,Z1105,Z1105⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R Z5743 u120 120),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z6965 u46 46) u85 85) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z506,Z4264,Z506,Z506⟩,⟨Z1229,Z5125,Z1229,Z1229⟩,⟨(R Z2325 u110 110),Z6092,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3260,(R (R Z7100 u85 85) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z714,Z4468,Z714,Z714⟩,⟨(R u91 Z1423 91),(R Z5308 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2646,(R (R Z6580 u46 46) u110 110),Z2646,Z2646⟩,⟨Z3508,(R Z7277 u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,Z7564,(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4919,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u91 Z1584 91),Z5600,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2915 57),Z6855,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4142,(R (R Z7783 u46 46) u110 110),(R (R Z297 u72 72) u102 102)⟩,⟨Z1137,(R Z5053 u120 120),Z1137,Z1137⟩,⟨(R u37 Z1969 37),Z5814,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z3106 57),Z6988,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4314,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1329,Z5164,Z1329,Z1329⟩,⟨(R Z2434 u103 103),Z6198,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R u112 Z3293 112),Z7144,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z764,Z4520,Z764,Z764⟩,⟨(R Z1495 u85 85),Z5357,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2677,Z6678,Z2677,Z2677⟩,⟨Z3563,Z7319,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3864,(R (R (R Z7599 u46 46) u85 85) u110 110),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1019,Z4957,Z1019,Z1019⟩,⟨Z1636,Z5652,Z1636,Z1636⟩,⟨(R u121 Z2943 121),(R Z6894 u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4184,(R (R Z7839 u46 46) u110 110),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1172,Z5079,Z1172,Z1172⟩,⟨(R Z2140 u46 46),Z5954,(R Z2140 u46 46),(R Z2140 u46 46)⟩,⟨Z3171,(R (R Z7024 u46 46) u110 110),Z3171,Z3171⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4360,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u27 Z1364 27),(R Z5204 u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2554,Z6382,Z2554,Z2554⟩,⟨Z3339,(R Z7181 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4604,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1512,Z5403,Z1512,Z1512⟩,⟨(R u101 Z2734 101),(R Z6735 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3616,(R (R Z7364 u46 46) u110 110),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4054,(R Z7636 u108 108),(R u65 Z118 65)⟩,⟨Z1041,Z4996,Z1041,Z1041⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),Z5707,(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨(R u121 Z2975 121),Z6928,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z480,Z4224,Z480,Z480⟩,⟨Z1202,Z5100,Z1202,Z1202⟩,⟨Z2226,Z6048,Z2226,Z2226⟩,⟨Z3211,(R Z7046 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z669,(R Z4408 u120 120),Z669,Z669⟩,⟨(R u91 Z1391 91),Z5252,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2592 u98 98),(R Z6442 u85 85),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3417,(R (R (R Z7221 u46 46) u85 85) u110 110),Z3417,Z3417⟩⟩,⟨⟨Z910,Z4684,Z910,Z910⟩,⟨Z1532,Z5455,Z1532,Z1532⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6766 u85 85),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3663,(R (R (R Z7495 u46 46) u85 85) u110 110),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3799,(R (R (R Z7546 u46 46) u108 108) u110 110),(R u1 Z10 1)⟩,⟨Z935,Z4730,Z935,Z935⟩,⟨Z1552,(R Z5505 u120 120),Z1552,Z1552⟩,⟨Z2861,(R Z6815 u85 85),Z2861,Z2861⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4118,(R Z7714 u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1109,(R Z5032 u120 120),Z1109,Z1109⟩,⟨(R u37 Z1881 37),(R Z5748 u120 120),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z3074,(R Z6970 u85 85),Z3074,Z3074⟩⟩,⟨⟨Z510,Z4280,Z510,Z510⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5134 u120 120),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2403 u48 48),Z6102,(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3265,(R Z7111 u108 108),Z3265,Z3265⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4484,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u91 Z1427 91),Z5322,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2651,(R (R (R Z6632 u46 46) u108 108) u110 110),Z2651,Z2651⟩,⟨Z3515,(R (R Z7281 u46 46) u110 110),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R (R Z7571 u85 85) u108 108),(R u65 Z32 65)⟩,⟨Z1001,Z4935,Z1001,Z1001⟩,⟨(R u91 Z1591 91),Z5622,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2931 121),(R (R Z6869 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z343,Z4154,(R (R (R Z7820 u46 46) u108 108) u110 110),Z343⟩,⟨Z1141,Z5057,Z1141,Z1141⟩,⟨(R u37 Z1973 37),Z5829,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3136 121),Z7005,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z574,Z4322,Z574,Z574⟩,⟨Z1345,Z5182,Z1345,Z1345⟩,⟨(R u57 Z2490 57),(R (R Z6212 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u112 Z3300 112),(R Z7155 u108 108),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R Z771 u80 80),Z4532,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1500,Z5361,Z1500,Z1500⟩,⟨(R u100 Z2687 100),Z6704,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3572,(R (R (R Z7326 u46 46) u85 85) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R Z7615 u85 85) u108 108),(R u65 Z66 65)⟩,⟨Z1027,Z4965,Z1027,Z1027⟩,⟨Z1647,Z5660,Z1647,Z1647⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4192,Z7849,(R u1 Z417 1)⟩,⟨Z1182,Z5085,Z1182,Z1182⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5980 u85 85),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨Z3186,Z7028,Z3186,Z3186⟩⟩,⟨⟨Z637,Z4368,Z637,Z637⟩,⟨(R u91 Z1378 91),Z5224,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2563,Z6392,Z2563,Z2563⟩,⟨Z3372,(R Z7202 u85 85),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z836 1),Z4620,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1516,(R Z5408 u120 120),Z1516,Z1516⟩,⟨Z2753,(R (R Z6742 u46 46) u110 110),Z2753,Z2753⟩,⟨Z3633,(R Z7381 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4068,Z7658,(R u65 Z129 65)⟩,⟨Z1066,Z5000,Z1066,Z1066⟩,⟨Z1765,Z5722,Z1765,Z1765⟩,⟨(R u121 Z2979 121),Z6947,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z486,(R Z4238 u120 120),Z486,Z486⟩,⟨Z1208,Z5107,Z1208,Z1208⟩,⟨(R (R Z2245 u36 36) u48 48),Z6066,(R (R Z2245 u36 36) u48 48),(R (R Z2245 u36 36) u48 48)⟩,⟨Z3232,(R Z7061 u108 108),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z673 16),Z4418,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1395 27),Z5257,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2606,(R (R Z6472 u46 46) u110 110),Z2606,Z2606⟩,⟨Z3445,(R Z7226 u85 85),Z3445,Z3445⟩⟩,⟨⟨Z916,Z4690,Z916,Z916⟩,⟨Z1536,Z5461,Z1536,Z1536⟩,⟨(R (R Z2805 u102 102) u120 120),Z6777,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,⟨Z3708,(R Z7500 u85 85),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3816,(R Z7550 u108 108),(R u65 Z20 65)⟩,⟨(R u27 Z954 27),Z4906,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u27 Z1559 27),Z5518,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2868,(R (R Z6823 u46 46) u110 110),Z2868,Z2868⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4126,(R (R Z7720 u46 46) u110 110),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1113,(R Z5043 u120 120),Z1113,Z1113⟩,⟨(R u101 Z1899 101),Z5752,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z3093,Z6977,Z3093,Z3093⟩⟩,⟨⟨(R u27 Z531 27),Z4294,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5144 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u112 Z2409 112),(R Z6142 u108 108),(R u112 Z2409 112),(R u112 Z2409 112)⟩,⟨Z3271,Z7115,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z726 16),(R Z4500 u120 120),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1446,Z5334,Z1446,Z1446⟩,⟨Z2658,(R (R Z6658 u46 46) u110 110),Z2658,Z2658⟩,⟨Z3522,Z7290,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3839,(R Z7579 u85 85),(R u1 Z37 1)⟩,⟨Z1010,Z4944,Z1010,Z1010⟩,⟨(R u91 Z1598 91),Z5641,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2935 121),(R (R Z6873 u46 46) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4166,(R Z7828 u108 108),(R Z352 u103 103)⟩,⟨(R Z1145 u85 85),Z5065,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2096 121),(R Z5857 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z3143 121),(R (R (R Z7016 u46 46) u108 108) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z583 16),Z4336,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1352,(R Z5188 u120 120),Z1352,Z1352⟩,⟨(R u121 Z2523 121),Z6230,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u112 Z3309 112),(R (R Z7159 u46 46) u110 110),(R u112 Z3309 112),(R u112 Z3309 112)⟩⟩,⟨⟨(R Z775 u80 80),Z4542,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1504,Z5368,Z1504,Z1504⟩,⟨(R Z2695 u120 120),(R Z6718 u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3579,(R Z7336 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R (R (R Z7619 u46 46) u85 85) u110 110),Z88⟩,⟨Z1032,Z4986,Z1032,Z1032⟩,⟨(R Z1655 u80 80),(R Z5694 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u57 Z2951 57),Z6913,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4200,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1194,Z5089,Z1194,Z1194⟩,⟨Z2175,(R Z6002 u108 108),Z2175,Z2175⟩,⟨Z3197,Z7033,Z3197,Z3197⟩⟩,⟨⟨Z643,Z4380,Z643,Z643⟩,⟨(R u91 Z1382 91),Z5234,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2578,(R (R Z6424 u85 85) u108 108),Z2578,Z2578⟩,⟨Z3378,(R (R Z7209 u46 46) u110 110),Z3378,Z3378⟩⟩,⟨⟨Z883,(R Z4636 u120 120),Z883,Z883⟩,⟨Z1520,(R Z5414 u120 120),Z1520,Z1520⟩,⟨Z2771,Z6750,Z2771,Z2771⟩,⟨Z3641,(R (R Z7386 u46 46) u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z4078,(R Z7671 u108 108),(R u8 Z153 8)⟩,⟨Z1097,(R Z5008 u120 120),Z1097,Z1097⟩,⟨(R u100 Z1799 100),Z5727,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2998,Z6955,Z2998,Z2998⟩⟩,⟨⟨Z495,Z4246,Z495,Z495⟩,⟨Z1214,Z5112,Z1214,Z1214⟩,⟨(R u37 Z2287 37),(R (R Z6077 u46 46) u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3239,Z7084,Z3239,Z3239⟩⟩,⟨⟨Z679,Z4436,Z679,Z679⟩,⟨(R u27 Z1399 27),Z5265,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2624,(R (R Z6510 u46 46) u110 110),Z2624,Z2624⟩,⟨Z3469,(R Z7241 u108 108),Z3469,Z3469⟩⟩,⟨⟨Z922,Z4698,Z922,Z922⟩,⟨Z1540,Z5478,Z1540,Z1540⟩,⟨Z2815,Z6797,Z2815,Z2815⟩,⟨Z3729,Z7509,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3822,(R (R Z7555 u46 46) u110 110),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z4913,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1566 27),Z5587,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2880 u40 40),(R (R Z6833 u46 46) u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z272,Z4134,Z7728,Z272⟩,⟨Z1133,(R Z5047 u120 120),Z1133,Z1133⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5804,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R Z3101 u108 108),Z6981,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z548 91),Z4302,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5160,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u112 Z2415 112),Z6156,(R u112 Z2415 112),(R u112 Z2415 112)⟩,⟨Z3279,(R (R Z7122 u46 46) u110 110),Z3279,Z3279⟩⟩,⟨⟨(R u16 Z732 16),Z4508,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1470,Z5341,Z1470,Z1470⟩,⟨(R Z2668 u36 36),(R (R Z6663 u46 46) u110 110),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3538,(R (R Z7314 u46 46) u110 110),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7584 u85 85),(R u1 Z41 1)⟩,⟨Z1014,Z4950,Z1014,Z1014⟩,⟨(R u16 Z1622 16),(R Z5648 u120 120),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u121 Z2939 121),Z6885,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4176 u120 120),(R (R Z7833 u46 46) u110 110),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1152,Z5073,Z1152,Z1152⟩,⟨Z2112,(R Z5869 u120 120),Z2112,Z2112⟩,⟨Z3155,(R Z7020 u108 108),Z3155,Z3155⟩⟩,⟨⟨(R Z612 u80 80),Z4352,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1356,Z5192,Z1356,Z1356⟩,⟨Z2537,Z6366,Z2537,Z2537⟩,⟨Z3325,Z7167,Z3325,Z3325⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4550,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1508,Z5384,Z1508,Z1508⟩,⟨(R u37 Z2716 37),Z6728,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3603,Z7341,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R Z7627 u85 85),(R u1 Z101 1)⟩,⟨Z1037,Z4990,Z1037,Z1037⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5700,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2955 57),Z6920,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z471,Z4208,Z471,Z471⟩,⟨(R Z1198 u85 85),Z5096,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2219 u108 108),(R (R Z6008 u46 46) u110 110),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z3207 u110 110),Z7039,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z657,Z4400,Z657,Z657⟩,⟨(R u91 Z1387 91),Z5244,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2588 u98 98),(R Z6434 u85 85),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3394,Z7213,Z3394,Z3394⟩⟩,⟨⟨Z901,Z4676,Z901,Z901⟩,⟨Z1528,Z5441,Z1528,Z1528⟩,⟨Z2784,(R (R Z6758 u46 46) u110 110),Z2784,Z2784⟩,⟨Z3647,(R Z7489 u85 85),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4098,(R (R Z7676 u46 46) u110 110),(R u100 Z176 100)⟩,⟨Z1101,Z5023,Z1101,Z1101⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5738,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6959 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z499,Z4254,Z499,Z499⟩,⟨Z1219,Z5116,Z1219,Z1219⟩,⟨(R u101 Z2316 101),Z6084,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3247,Z7092,Z3247,Z3247⟩⟩,⟨⟨Z688,Z4452,Z688,Z688⟩,⟨(R u27 Z1403 27),Z5282,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2641,Z6524,Z2641,Z2641⟩,⟨Z3489,(R (R Z7259 u46 46) u110 110),Z3489,Z3489⟩⟩,⟨⟨Z927,(R Z4710 u120 120),Z927,Z927⟩,⟨Z1544,Z5487,Z1544,Z1544⟩,⟨Z2845,Z6803,Z2845,Z2845⟩,⟨Z3754,(R (R Z7516 u46 46) u110 110),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,Z7535,(R u1 Z5 1)⟩,⟨Z932,(R Z4720 u120 120),Z932,Z932⟩,⟨Z1549,Z5502,Z1549,Z1549⟩,⟨(R (R Z2856 u103 103) u120 120),(R (R (R Z6812 u46 46) u85 85) u110 110),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R Z188 u72 72),Z4112,Z7685,(R Z188 u72 72)⟩,⟨Z1106,Z5028,Z1106,Z1106⟩,⟨(R u37 Z1875 37),Z5744,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z3052,(R Z6967 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z507,Z4266,Z507,Z507⟩,⟨Z1232,Z5127,Z1232,Z1232⟩,⟨Z2382,Z6094,Z2382,Z2382⟩,⟨Z3262,(R (R (R Z7101 u46 46) u85 85) u110 110),Z3262,Z3262⟩⟩,⟨⟨(R Z718 u80 80),Z4470,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1424 91),Z5310,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2647,Z6582,Z2647,Z2647⟩,⟨Z3509,(R (R Z7278 u46 46) u110 110),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,Z7565,(R u65 Z29 65)⟩,⟨(R u91 Z982 91),Z4922,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u91 Z1585 91),Z5602,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2916 57),(R (R (R Z6863 u46 46) u108 108) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z300,Z4144,(R (R Z7784 u46 46) u110 110),Z300⟩,⟨Z1138,Z5054,Z1138,Z1138⟩,⟨(R u37 Z1970 37),Z5816,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z3112 57),Z6990,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4316,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1330,(R Z5179 u120 120),Z1330,Z1330⟩,⟨(R u112 (R u104 Z2469 104) 112),(R Z6206 u108 108),(R u112 (R u104 Z2469 104) 112),(R u112 (R u104 Z2469 104) 112)⟩,⟨Z3294,(R (R (R Z7152 u46 46) u108 108) u110 110),Z3294,Z3294⟩⟩,⟨⟨Z765,Z4522,Z765,Z765⟩,⟨Z1496,Z5358,Z1496,Z1496⟩,⟨(R u100 Z2681 100),Z6690,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3564,(R Z7321 u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R (R (R (R Z7612 u46 46) u85 85) u108 108) u110 110),(R u65 Z62 65)⟩,⟨Z1021,Z4958,Z1021,Z1021⟩,⟨Z1641,Z5654,Z1641,Z1641⟩,⟨(R u121 Z2944 121),(R (R Z6895 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4186,(R (R Z7840 u46 46) u110 110),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1173,Z5082,Z1173,Z1173⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z5962,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨Z3173,(R (R Z7025 u46 46) u110 110),Z3173,Z3173⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4362,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u27 Z1371 27),Z5206,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u34 Z2557 34),Z6386,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3341,(R (R Z7182 u46 46) u110 110),Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4608 u120 120),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1513,(R Z5404 u120 120),Z1513,Z1513⟩,⟨(R u101 Z2738 101),Z6736,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3619,(R (R (R Z7377 u46 46) u108 108) u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R (R Z7637 u46 46) u110 110),(R u65 Z125 65)⟩,⟨Z1044,Z4997,Z1044,Z1044⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),Z5717,(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨(R u121 Z2976 121),Z6929,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z481,Z4230,Z481,Z481⟩,⟨(R u8 Z1204 8),Z5101,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2227,(R Z6050 u85 85),Z2227,Z2227⟩,⟨Z3219,(R (R Z7047 u46 46) u110 110),Z3219,Z3219⟩⟩,⟨⟨Z670,Z4410,Z670,Z670⟩,⟨(R u91 Z1392 91),(R Z5254 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2593 u98 98),(R Z6444 u85 85),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3437,(R Z7223 u85 85),Z3437,Z3437⟩⟩,⟨⟨Z911,Z4685,Z911,Z911⟩,⟨Z1533,Z5456,Z1533,Z1533⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6772 u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,⟨Z3666,(R Z7497 u85 85),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3810,(R Z7547 u108 108),(R u1 Z15 1)⟩,⟨Z936,Z4732,Z936,Z936⟩,⟨Z1553,Z5507,Z1553,Z1553⟩,⟨Z2863,(R Z6816 u85 85),Z2863,Z2863⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4120,(R Z7716 u108 108),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1110,Z5034,Z1110,Z1110⟩,⟨(R u37 Z1885 37),(R Z5749 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z3075,Z6973,Z3075,Z3075⟩⟩,⟨⟨Z511,Z4284,Z511,Z511⟩,⟨(R (R Z1251 u72 72) u120 120),Z5135,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2404 u48 48),Z6114,(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨Z3266,(R (R Z7112 u46 46) u110 110),Z3266,Z3266⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4490,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u91 Z1428 91),(R Z5323 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2652,(R Z6640 u108 108),Z2652,Z2652⟩,⟨Z3517,(R (R Z7282 u46 46) u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R (R (R Z7572 u46 46) u85 85) u110 110),(R u65 Z33 65)⟩,⟨Z1002,Z4940,Z1002,Z1002⟩,⟨(R u91 Z1592 91),Z5623,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2932 121),(R (R Z6870 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4156,(R (R (R Z7821 u46 46) u108 108) u110 110),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1142 u85 85),Z5059,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1974 37),(R Z5853 u120 120),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3137 121),Z7006,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4324,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1347,(R Z5183 u120 120),Z1347,Z1347⟩,⟨(R u57 Z2497 57),Z6214,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R u112 Z3302 112),(R Z7156 u108 108),(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R Z772 u80 80),Z4536,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1501,Z5364,Z1501,Z1501⟩,⟨Z2688,Z6706,Z2688,Z2688⟩,⟨Z3574,(R Z7328 u85 85),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R (R Z7616 u85 85) u108 108),(R u65 Z67 65)⟩,⟨Z1028,Z4980,Z1028,Z1028⟩,⟨Z1650,Z5661,Z1650,Z1650⟩,⟨(R u57 Z2948 57),Z6908,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4194,Z7850,(R u1 Z424 1)⟩,⟨Z1183,Z5086,Z1183,Z1183⟩,⟨(R (R Z2168 u98 98) u110 110),Z5984,(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨Z3188,Z7029,Z3188,Z3188⟩⟩,⟨⟨Z639,Z4372,Z639,Z639⟩,⟨(R u91 Z1379 91),Z5230,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2568,(R Z6406 u85 85),Z2568,Z2568⟩,⟨Z3373,Z7204,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z859 65),Z4626,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1517,Z5409,Z1517,Z1517⟩,⟨Z2764,Z6745,Z2764,Z2764⟩,⟨Z3635,(R (R Z7383 u46 46) u110 110),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R (R (R Z7667 u46 46) u108 108) u110 110),(R u65 Z130 65)⟩,⟨Z1067,Z5003,Z1067,Z1067⟩,⟨(R (R Z1786 u33 33) u36 36),Z5723,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u121 Z2980 121),Z6948,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z488,(R Z4240 u120 120),Z488,Z488⟩,⟨(R u8 Z1209 8),Z5109,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2248 u36 36) u48 48),Z6068,(R (R Z2248 u36 36) u48 48),(R (R Z2248 u36 36) u48 48)⟩,⟨Z3233,(R (R Z7062 u46 46) u110 110),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z674 16),Z4420,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1396 27),Z5262,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2613,Z6480,Z2613,Z2613⟩,⟨Z3446,(R Z7231 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z918,Z4692,Z918,Z918⟩,⟨Z1537,Z5462,Z1537,Z1537⟩,⟨Z2806,(R Z6793 u85 85),Z2806,Z2806⟩,⟨Z3716,(R Z7505 u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R (R Z7552 u46 46) u110 110),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4908,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u27 Z1560 27),Z5526,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2870,Z6826,Z2870,Z2870⟩⟩,⟨⟨Z247,Z4128,(R (R Z7721 u46 46) u110 110),Z247⟩,⟨Z1114,Z5044,Z1114,Z1114⟩,⟨(R u101 Z1901 101),Z5790,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z3096,Z6978,Z3096,Z3096⟩⟩,⟨⟨(R u91 Z541 91),Z4296,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5146,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u112 Z2411 112),(R (R Z6146 u46 46) u110 110),(R u112 Z2411 112),(R u112 Z2411 112)⟩,⟨Z3273,Z7116,Z3273,Z3273⟩⟩,⟨⟨(R u16 Z727 16),Z4502,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1447,Z5337,Z1447,Z1447⟩,⟨Z2660,(R (R Z6660 u46 46) u110 110),Z2660,Z2660⟩,⟨Z3524,Z7291,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R (R Z7581 u85 85) u108 108),(R u1 Z38 1)⟩,⟨Z1011,Z4946,Z1011,Z1011⟩,⟨Z1603,Z5642,Z1603,Z1603⟩,⟨(R u121 Z2936 121),Z6878,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u8 Z354 8),Z4168,(R Z7829 u108 108),(R u8 Z354 8)⟩,⟨(R Z1146 u85 85),Z5067,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5858 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z3144 121),(R Z7017 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z589,Z4340,Z589,Z589⟩,⟨Z1353,(R Z5189 u120 120),Z1353,Z1353⟩,⟨(R u121 Z2525 121),(R Z6268 u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3312 u120 120),(R (R Z7160 u46 46) u110 110),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z776,Z4544,Z776,Z776⟩,⟨Z1505,(R Z5369 u120 120),Z1505,Z1505⟩,⟨Z2700,Z6719,Z2700,Z2700⟩,⟨Z3589,(R (R Z7337 u46 46) u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R (R (R Z7620 u46 46) u85 85) u110 110),(R u1 Z90 1)⟩,⟨Z1033,(R Z4987 u120 120),Z1033,Z1033⟩,⟨(R Z1656 u80 80),Z5696,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2952 57),Z6914,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4202,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1195 u85 85),Z5090,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2179,(R (R Z6005 u46 46) u110 110),Z2179,Z2179⟩,⟨Z3199,Z7034,Z3199,Z3199⟩⟩,⟨⟨Z645,Z4388,Z645,Z645⟩,⟨(R u91 Z1383 91),Z5236,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2580,(R (R (R Z6426 u46 46) u85 85) u110 110),Z2580,Z2580⟩,⟨Z3380,Z7210,Z3380,Z3380⟩⟩,⟨⟨Z894,Z4640,Z894,Z894⟩,⟨Z1524,Z5415,Z1524,Z1524⟩,⟨Z2774,(R Z6751 u85 85),Z2774,Z2774⟩,⟨Z3642,(R (R Z7387 u46 46) u110 110),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4080,(R (R Z7673 u46 46) u110 110),(R u8 Z158 8)⟩,⟨Z1098,Z5009,Z1098,Z1098⟩,⟨(R u100 Z1801 100),(R Z5728 u120 120),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6956,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z496,Z4248,Z496,Z496⟩,⟨(R u8 Z1215 8),Z5113,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u37 Z2290 37),(R (R Z6078 u46 46) u110 110),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3241,(R Z7088 u108 108),Z3241,Z3241⟩⟩,⟨⟨(R u16 Z682 16),Z4440,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u27 Z1400 27),Z5266,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2627,(R (R Z6512 u46 46) u110 110),Z2627,Z2627⟩,⟨Z3470,(R (R Z7242 u46 46) u110 110),Z3470,Z3470⟩⟩,⟨⟨Z924,Z4700,Z924,Z924⟩,⟨Z1541,Z5480,Z1541,Z1541⟩,⟨Z2824,(R Z6799 u108 108),Z2824,Z2824⟩,⟨Z3750,Z7510,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R (R Z7556 u46 46) u110 110),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4915,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1571 27),(R Z5594 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2881,Z6837,Z2881,Z2881⟩⟩,⟨⟨(R Z294 u72 72),Z4136,Z7729,(R Z294 u72 72)⟩,⟨Z1134,Z5048,Z1134,Z1134⟩,⟨(R u37 (R u34 Z1911 34) 37),Z5805,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨(R Z3102 u108 108),Z6983,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z550 91),Z4304,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5161 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u112 Z2418 112),Z6158,(R u112 Z2418 112),(R u112 Z2418 112)⟩,⟨Z3282,Z7126,Z3282,Z3282⟩⟩,⟨⟨(R u16 Z733 16),Z4510,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1473,(R Z5348 u120 120),Z1473,Z1473⟩,⟨(R Z2670 u36 36),(R (R Z6664 u46 46) u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3539,Z7315,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3861,(R Z7585 u85 85),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1015,Z4951,Z1015,Z1015⟩,⟨(R u16 Z1626 16),(R Z5649 u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u121 Z2940 121),Z6887,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4178,(R (R Z7834 u46 46) u110 110),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1160,Z5074,Z1160,Z1160⟩,⟨Z2117,(R Z5870 u120 120),Z2117,Z2117⟩,⟨Z3158,(R Z7021 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4354 u120 120),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1357,Z5194,Z1357,Z1357⟩,⟨Z2541,Z6368,Z2541,Z2541⟩,⟨Z3326,Z7168,Z3326,Z3326⟩⟩,⟨⟨(R u16 Z783 16),Z4552,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1509,(R Z5386 u120 120),Z1509,Z1509⟩,⟨(R u37 Z2720 37),Z6730,(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3613,(R (R Z7347 u46 46) u110 110),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3888,(R Z7629 u85 85),(R u65 Z115 65)⟩,⟨Z1038,Z4991,Z1038,Z1038⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5702 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2956 57),(R Z6925 u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z472,Z4210,Z472,Z472⟩,⟨Z1199,Z5097,Z1199,Z1199⟩,⟨(R Z2220 u108 108),Z6018,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3208 u110 110),(R Z7040 u85 85),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z660,Z4402,Z660,Z660⟩,⟨(R u91 Z1388 91),Z5245,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2589,(R Z6436 u85 85),Z2589,Z2589⟩,⟨Z3395,Z7214,Z3395,Z3395⟩⟩,⟨⟨Z904,(R Z4678 u120 120),Z904,Z904⟩,⟨Z1529,Z5443,Z1529,Z1529⟩,⟨Z2786,Z6760,Z2786,Z2786⟩,⟨Z3649,(R Z7490 u85 85),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4100,(R (R Z7677 u46 46) u110 110),(R u100 Z177 100)⟩,⟨Z1102,Z5024,Z1102,Z1102⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5739 u120 120),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6960 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z501,Z4256,Z501,Z501⟩,⟨(R u8 Z1220 8),Z5118,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u101 Z2317 101),Z6086,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3251,Z7094,Z3251,Z3251⟩⟩,⟨⟨Z702,(R Z4456 u120 120),Z702,Z702⟩,⟨(R u27 Z1404 27),Z5283,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2642,Z6526,Z2642,Z2642⟩,⟨Z3491,Z7264,Z3491,Z3491⟩⟩,⟨⟨Z928,(R Z4712 u120 120),Z928,Z928⟩,⟨Z1545,Z5494,Z1545,Z1545⟩,⟨Z2847,Z6805,Z2847,Z2847⟩,⟨Z3756,Z7518,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,Z7536,(R u1 Z6 1)⟩,⟨Z933,Z4724,Z933,Z933⟩,⟨Z1550,(R Z5503 u120 120),Z1550,Z1550⟩,⟨(R (R Z2857 u103 103) u120 120),(R Z6813 u85 85),(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4114,(R (R Z7699 u46 46) u110 110),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1107,Z5030,Z1107,Z1107⟩,⟨(R u37 Z1879 37),Z5745,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z3069,(R Z6968 u85 85),Z3069,Z3069⟩⟩,⟨⟨Z508,Z4268,Z508,Z508⟩,⟨Z1238,Z5129,Z1238,Z1238⟩,⟨Z2399,Z6096,Z2399,Z2399⟩,⟨Z3263,(R Z7105 u85 85),Z3263,Z3263⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4472,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u91 Z1425 91),Z5316,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2648,Z6590,Z2648,Z2648⟩,⟨Z3510,(R (R Z7279 u46 46) u110 110),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,Z7566,(R u65 Z30 65)⟩,⟨Z985,Z4928,Z985,Z985⟩,⟨(R u91 Z1586 91),(R Z5604 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2929 57),(R Z6866 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u8 Z308 8),Z4146,(R (R Z7786 u46 46) u110 110),(R u8 Z308 8)⟩,⟨Z1139,Z5055,Z1139,Z1139⟩,⟨(R u37 Z1971 37),Z5825,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z3118 57),Z6991,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z560,Z4318,Z560,Z560⟩,⟨Z1331,Z5180,Z1331,Z1331⟩,⟨(R u112 (R (R (R Z2484 u80 80) u108 108) u110 110) 112),(R Z6208 u108 108),(R u112 (R (R (R Z2484 u80 80) u108 108) u110 110) 112),(R u112 (R (R (R Z2484 u80 80) u108 108) u110 110) 112)⟩,⟨(R u112 Z3296 112),(R Z7153 u108 108),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨Z768,Z4524,Z768,Z768⟩,⟨(R Z1498 u85 85),(R Z5359 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2682,Z6696,Z2682,Z2682⟩,⟨Z3566,(R Z7323 u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R (R Z7613 u85 85) u108 108),(R u65 Z63 65)⟩,⟨Z1022,Z4960,Z1022,Z1022⟩,⟨Z1643,Z5657,Z1643,Z1643⟩,⟨(R u121 Z2945 121),Z6897,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z4188,(R (R Z7841 u46 46) u110 110),(R (R u8 Z376 8) u40 40)⟩,⟨Z1180,Z5083,Z1180,Z1180⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),Z5974,(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨Z3180,(R (R Z7026 u46 46) u110 110),Z3180,Z3180⟩⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨(R u27 Z1374 27),Z5222,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u34 Z2560 34),Z6388,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3352,Z7183,Z3352,Z3352⟩⟩,⟨⟨(R (R u16 Z800 16) u48 48),Z4612,(R (R u16 Z800 16) u48 48),(R (R u16 Z800 16) u48 48)⟩,⟨Z1514,Z5405,Z1514,Z1514⟩,⟨(R u101 Z2740 101),Z6737,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3620,(R Z7378 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,Z7640,(R u65 Z126 65)⟩,⟨Z1063,(R Z4998 u120 120),Z1063,Z1063⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z5719,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R u121 Z2977 121),Z6930,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z482,Z4232,Z482,Z482⟩,⟨Z1205,Z5103,Z1205,Z1205⟩,⟨Z2233,(R Z6052 u85 85),Z2233,Z2233⟩,⟨Z3220,Z7049,Z3220,Z3220⟩⟩,⟨⟨Z671,Z4412,Z671,Z671⟩,⟨(R u91 Z1393 91),Z5255,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2594,(R Z6468 u108 108),Z2594,Z2594⟩,⟨Z3441,(R Z7224 u85 85),Z3441,Z3441⟩⟩,⟨⟨Z913,Z4686,Z913,Z913⟩,⟨Z1534,Z5458,Z1534,Z1534⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6773 u46 46) u110 110),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,⟨Z3668,(R Z7498 u85 85),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3811,(R Z7548 u108 108),(R (R u1 Z18 1) u33 33)⟩,⟨(R u27 Z941 27),Z4904,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u27 Z1554 27),Z5508,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2864,(R Z6817 u85 85),Z2864,Z2864⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4122,(R (R Z7718 u46 46) u110 110),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1111,Z5035,Z1111,Z1111⟩,⟨(R u37 (R Z1888 u33 33) 37),Z5750,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨Z3076,(R Z6975 u108 108),Z3076,Z3076⟩⟩,⟨⟨Z512,Z4290,Z512,Z512⟩,⟨(R (R Z1252 u72 72) u120 120),Z5136,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2406 u48 48),(R Z6118 u85 85),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨Z3268,Z7113,Z3268,Z3268⟩⟩,⟨⟨Z724,Z4492,Z724,Z724⟩,⟨(R u91 Z1429 91),Z5328,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2654,(R Z6642 u108 108),Z2654,Z2654⟩,⟨Z3519,Z7287,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R Z7574 u85 85),(R u65 Z34 65)⟩,⟨Z1005,Z4941,Z1005,Z1005⟩,⟨(R u91 Z1596 91),(R Z5639 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2933 121),(R (R Z6871 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4158,(R (R (R Z7822 u46 46) u108 108) u110 110),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1143 u85 85),Z5061,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u57 Z2067 57),Z5854,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z3138 121),Z7007,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u16 Z578 16),Z4326,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1350,Z5184,Z1350,Z1350⟩,⟨(R u121 Z2516 121),Z6218,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3303,(R Z7157 u108 108),Z3303,Z3303⟩⟩,⟨⟨(R Z773 u80 80),(R Z4538 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1502,Z5365,Z1502,Z1502⟩,⟨(R u100 Z2689 100),Z6713,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3575,(R Z7330 u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R (R Z7617 u85 85) u108 108),(R u65 Z69 65)⟩,⟨Z1029,Z4982,Z1029,Z1029⟩,⟨(R Z1653 u80 80),Z5678,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u57 Z2949 57),(R Z6910 u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1184,Z5087,Z1184,Z1184⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),Z5986,(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨Z3193,Z7031,Z3193,Z3193⟩⟩,⟨⟨Z640,Z4376,Z640,Z640⟩,⟨(R u91 Z1380 91),(R Z5231 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2571,(R Z6408 u85 85),Z2571,Z2571⟩,⟨Z3375,Z7206,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z866 65),Z4628,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1518,(R Z5412 u120 120),Z1518,Z1518⟩,⟨Z2766,Z6746,Z2766,Z2766⟩,⟨Z3637,(R (R Z7384 u46 46) u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,Z4074,(R Z7669 u108 108),Z139⟩,⟨Z1095,Z5004,Z1095,Z1095⟩,⟨(R (R Z1787 u33 33) u36 36),Z5724,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u121 Z2981 121),Z6950,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z491,Z4242,Z491,Z491⟩,⟨(R u8 Z1211 8),Z5110,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R Z2249 u36 36) u48 48),(R Z6074 u108 108),(R (R Z2249 u36 36) u48 48),(R (R Z2249 u36 36) u48 48)⟩,⟨Z3234,(R Z7082 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z676,Z4424,Z676,Z676⟩,⟨(R u27 Z1397 27),Z5263,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2616,Z6488,Z2616,Z2616⟩,⟨Z3447,(R (R Z7232 u46 46) u110 110),Z3447,Z3447⟩⟩,⟨⟨Z920,(R Z4694 u120 120),Z920,Z920⟩,⟨Z1538,Z5463,Z1538,Z1538⟩,⟨Z2811,Z6794,Z2811,Z2811⟩,⟨Z3726,(R (R Z7506 u46 46) u110 110),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R (R Z7553 u46 46) u110 110),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4910,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1564 27),(R Z5538 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2872,Z6827,Z2872,Z2872⟩⟩,⟨⟨(R u8 Z261 8),Z4130,(R (R Z7722 u46 46) u110 110),(R u8 Z261 8)⟩,⟨Z1115,Z5045,Z1115,Z1115⟩,⟨(R u101 Z1902 101),Z5802,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z3099 u108 108),Z6979,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4298 u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5157,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u112 Z2412 112),Z6150,(R u112 Z2412 112),(R u112 Z2412 112)⟩,⟨Z3275,Z7117,Z3275,Z3275⟩⟩,⟨⟨(R u16 Z728 16),Z4504,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1455,Z5338,Z1455,Z1455⟩,⟨Z2662,(R (R Z6661 u46 46) u110 110),Z2662,Z2662⟩,⟨Z3525,Z7292,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3858,(R (R (R Z7582 u46 46) u85 85) u110 110),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1012,Z4947,Z1012,Z1012⟩,⟨Z1606,Z5644,Z1606,Z1606⟩,⟨(R u121 Z2937 121),Z6880,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4172,(R Z7830 u108 108),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1147,(R Z5069 u120 120),Z1147,Z1147⟩,⟨(R u121 Z2106 121),Z5860,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3149 121),(R Z7018 u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z593,Z4346,Z593,Z593⟩,⟨Z1354,Z5190,Z1354,Z1354⟩,⟨(R u121 Z2529 121),(R (R Z6272 u46 46) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3317,(R (R Z7161 u46 46) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z778 16),Z4546,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1506,Z5370,Z1506,Z1506⟩,⟨(R u37 Z2703 37),(R (R Z6725 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3591,Z7338,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R (R (R Z7621 u46 46) u85 85) u110 110),(R u1 Z91 1)⟩,⟨Z1034,Z4988,Z1034,Z1034⟩,⟨(R Z1657 u80 80),Z5697,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u57 Z2953 57),Z6915,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z455,Z4204,Z455,Z455⟩,⟨(R Z1196 u85 85),Z5091,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2193,(R (R Z6006 u46 46) u110 110),Z2193,Z2193⟩,⟨Z3202,Z7035,Z3202,Z3202⟩⟩,⟨⟨Z647,Z4392,Z647,Z647⟩,⟨(R u91 Z1384 91),Z5241,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2582,(R (R (R Z6428 u46 46) u85 85) u110 110),Z2582,Z2582⟩,⟨Z3384,Z7211,Z3384,Z3384⟩⟩,⟨⟨Z896,Z4644,Z896,Z896⟩,⟨Z1526,Z5431,Z1526,Z1526⟩,⟨Z2776,Z6752,Z2776,Z2776⟩,⟨Z3644,Z7388,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4088,(R (R Z7674 u46 46) u110 110),(R Z165 u36 36)⟩,⟨Z1099,Z5010,Z1099,Z1099⟩,⟨Z1811,Z5729,Z1811,Z1811⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6957,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z497,Z4250,Z497,Z497⟩,⟨(R u8 Z1217 8),Z5114,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u37 Z2291 37),(R (R Z6080 u46 46) u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3245,(R (R Z7089 u46 46) u110 110),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z683 16),Z4446,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u27 Z1401 27),Z5267,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2632,Z6518,Z2632,Z2632⟩,⟨Z3472,Z7244,Z3472,Z3472⟩⟩,⟨⟨Z925,Z4704,Z925,Z925⟩,⟨Z1542,(R Z5484 u120 120),Z1542,Z1542⟩,⟨Z2829,(R (R Z6800 u46 46) u110 110),Z2829,Z2829⟩,⟨Z3752,Z7513,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,Z7557,(R u65 Z26 65)⟩,⟨(R u91 Z977 91),(R Z4917 u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1572 27),Z5596,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2884 u40 40),Z6838,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4138,(R (R (R Z7776 u46 46) u108 108) u110 110),(R (R Z295 u72 72) u102 102)⟩,⟨Z1135,(R Z5051 u120 120),Z1135,Z1135⟩,⟨(R u37 (R u34 Z1912 34) 37),(R Z5812 u120 120),(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨(R Z3103 u108 108),(R Z6985 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z554 91),Z4308,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1307,Z5162,Z1307,Z1307⟩,⟨Z2420,Z6162,Z2420,Z2420⟩,⟨(R Z3290 u48 48),Z7127,(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨Z739,Z4512,Z739,Z739⟩,⟨Z1483,Z5349,Z1483,Z1483⟩,⟨Z2675,(R (R Z6668 u46 46) u110 110),Z2675,Z2675⟩,⟨Z3540,Z7316,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R Z7586 u85 85),(R u1 Z43 1)⟩,⟨Z1016,Z4953,Z1016,Z1016⟩,⟨Z1628,Z5650,Z1628,Z1628⟩,⟨(R u121 Z2941 121),(R Z6888 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z4180,(R (R Z7837 u46 46) u110 110),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1164,Z5076,Z1164,Z1164⟩,⟨(R u34 Z2119 34),(R Z5871 u120 120),(R u34 Z2119 34),(R u34 Z2119 34)⟩,⟨Z3160,(R (R Z7022 u46 46) u110 110),Z3160,Z3160⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4356 u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1358,Z5196,Z1358,Z1358⟩,⟨(R u34 Z2551 34),(R (R Z6378 u46 46) u110 110),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3327,Z7169,Z3327,Z3327⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4598,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1510,Z5392,Z1510,Z1510⟩,⟨(R u101 Z2729 101),Z6731,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3614,Z7349,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,(R Z7631 u85 85),(R u65 Z116 65)⟩,⟨Z1039,Z4993,Z1039,Z1039⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5703 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2973 121),(R (R Z6926 u46 46) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z475,Z4212,Z475,Z475⟩,⟨(R Z1200 u85 85),(R Z5098 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2221 u108 108),Z6030,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z3209 u110 110),Z7041,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z665,Z4404,Z665,Z665⟩,⟨(R u91 Z1389 91),Z5246,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2590 u98 98),(R Z6438 u85 85),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3412,(R Z7216 u85 85),Z3412,Z3412⟩⟩,⟨⟨Z906,(R Z4680 u120 120),Z906,Z906⟩,⟨Z1530,Z5449,Z1530,Z1530⟩,⟨Z2788,Z6762,Z2788,Z2788⟩,⟨Z3651,(R Z7492 u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4104,Z7678,(R u100 Z182 100)⟩,⟨Z1103,(R Z5025 u120 120),Z1103,Z1103⟩,⟨(R u100 Z1854 100),Z5740,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6962 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z502,Z4258,Z502,Z502⟩,⟨(R u8 Z1221 8),(R Z5123 u120 120),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u101 Z2320 101),Z6088,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3258,(R Z7095 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z703,Z4460,Z703,Z703⟩,⟨(R u91 Z1421 91),Z5286,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2644,Z6528,Z2644,Z2644⟩,⟨Z3495,(R (R (R Z7272 u46 46) u108 108) u110 110),Z3495,Z3495⟩⟩,⟨⟨Z929,(R Z4714 u120 120),Z929,Z929⟩,⟨Z1546,(R Z5495 u120 120),Z1546,Z1546⟩,⟨Z2850,(R Z6806 u85 85),Z2850,Z2850⟩,⟨Z3775,Z7519,Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,Z7538,(R u1 Z9 1)⟩,⟨Z934,Z4728,Z934,Z934⟩,⟨Z1551,(R Z5504 u120 120),Z1551,Z1551⟩,⟨Z2860,(R Z6814 u85 85),Z2860,Z2860⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4116,(R (R (R Z7712 u46 46) u108 108) u110 110),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1108,Z5031,Z1108,Z1108⟩,⟨(R u37 Z1880 37),(R Z5747 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z3073,(R Z6969 u85 85),Z3073,Z3073⟩⟩,⟨⟨Z509,Z4272,Z509,Z509⟩,⟨(R Z1248 u72 72),Z5132,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2401,Z6100,Z2401,Z2401⟩,⟨Z3264,Z7109,Z3264,Z3264⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4480,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u91 Z1426 91),Z5321,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2649,(R (R (R Z6630 u46 46) u108 108) u110 110),Z2649,Z2649⟩,⟨Z3512,(R (R Z7280 u46 46) u110 110),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z7567 u85 85),(R u65 Z31 65)⟩,⟨Z989,Z4934,Z989,Z989⟩,⟨(R u91 Z1590 91),Z5606,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2930 121),(R Z6867 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z326,Z4148,(R (R (R Z7819 u46 46) u108 108) u110 110),Z326⟩,⟨Z1140,Z5056,Z1140,Z1140⟩,⟨(R u37 Z1972 37),(R Z5828 u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z3132 121),(R (R Z7003 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨Z1344,Z5181,Z1344,Z1344⟩,⟨Z2488,(R (R Z6210 u46 46) u110 110),Z2488,Z2488⟩,⟨Z3297,(R Z7154 u108 108),Z3297,Z3297⟩⟩,⟨⟨Z770,Z4530,Z770,Z770⟩,⟨(R Z1499 u85 85),Z5360,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u100 Z2683 100),Z6702,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3568,(R (R Z7325 u85 85) u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R (R Z7614 u85 85) u108 108),(R u65 Z64 65)⟩,⟨Z1026,Z4963,Z1026,Z1026⟩,⟨Z1645,(R Z5659 u120 120),Z1645,Z1645⟩,⟨Z2946,Z6898,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z411 1),Z4190,(R (R Z7842 u46 46) u110 110),(R u1 Z411 1)⟩,⟨Z1181,(R Z5084 u120 120),Z1181,Z1181⟩,⟨(R (R Z2166 u108 108) u110 110),(R Z5978 u85 85),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R Z3181 u46 46),Z7027,(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z621,Z4366,Z621,Z621⟩,⟨(R u27 Z1377 27),Z5223,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u34 Z2561 34),Z6390,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3359,Z7186,Z3359,Z3359⟩⟩,⟨⟨Z830,Z4616,Z830,Z830⟩,⟨Z1515,Z5406,Z1515,Z1515⟩,⟨(R Z2748 u85 85),(R Z6741 u108 108),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3632,(R Z7379 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R (R Z7654 u46 46) u110 110),(R u65 Z127 65)⟩,⟨Z1065,Z4999,Z1065,Z1065⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5721 u120 120),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u121 Z2978 121),(R Z6946 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z485,Z4236,Z485,Z485⟩,⟨(R u8 Z1207 8),Z5106,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2239,Z6060,Z2239,Z2239⟩,⟨Z3231,Z7056,Z3231,Z3231⟩⟩,⟨⟨(R u16 Z672 16),Z4416,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1394,Z5256,Z1394,Z1394⟩,⟨Z2600,(R (R Z6470 u46 46) u110 110),Z2600,Z2600⟩,⟨Z3443,(R Z7225 u85 85),Z3443,Z3443⟩⟩,⟨⟨Z914,Z4688,Z914,Z914⟩,⟨Z1535,(R Z5460 u120 120),Z1535,Z1535⟩,⟨(R Z2804 u102 102),Z6774,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3670,(R Z7499 u85 85),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3813,(R Z7549 u108 108),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),Z4905,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u27 Z1558 27),Z5515,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2866,(R Z6822 u108 108),Z2866,Z2866⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4124,(R (R Z7719 u46 46) u110 110),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1112,Z5042,Z1112,Z1112⟩,⟨(R u101 Z1898 101),Z5751,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z3089,(R (R Z6976 u46 46) u110 110),Z3089,Z3089⟩⟩,⟨⟨(R u27 Z522 27),Z4292,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5139,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2407 u48 48),Z6134,(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨Z3269,Z7114,Z3269,Z3269⟩⟩,⟨⟨(R u16 Z725 16),Z4496,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1430 91),Z5331,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2656,(R (R Z6656 u46 46) u110 110),Z2656,Z2656⟩,⟨Z3521,Z7289,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3837,(R Z7575 u85 85),Z35⟩,⟨Z1008,Z4943,Z1008,Z1008⟩,⟨(R u91 Z1597 91),Z5640,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2934 121),(R (R Z6872 u46 46) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4160,(R Z7827 u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1144 u85 85),Z5064,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2093 121),Z5855,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z3142 121),Z7008,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z580,Z4328,Z580,Z580⟩,⟨Z1351,(R Z5187 u120 120),Z1351,Z1351⟩,⟨(R u121 Z2519 121),Z6222,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u112 Z3306 112),(R (R Z7158 u46 46) u110 110),(R u112 Z3306 112),(R u112 Z3306 112)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4540 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1503,Z5367,Z1503,Z1503⟩,⟨(R u100 Z2693 100),Z6717,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3577,Z7334,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3880,(R (R (R Z7618 u46 46) u85 85) u110 110),(R Z87 u98 98)⟩,⟨Z1030,Z4985,Z1030,Z1030⟩,⟨Z1654,Z5693,Z1654,Z1654⟩,⟨(R u57 Z2950 57),(R (R Z6911 u46 46) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4198,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1193,Z5088,Z1193,Z1193⟩,⟨Z2170,Z5988,Z2170,Z2170⟩,⟨Z3195,Z7032,Z3195,Z3195⟩⟩,⟨⟨Z642,Z4378,Z642,Z642⟩,⟨(R u91 Z1381 91),Z5233,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2574,(R Z6414 u85 85),Z2574,Z2574⟩,⟨Z3376,(R Z7208 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z878 u85 85),Z4632,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1519,(R Z5413 u120 120),Z1519,Z1519⟩,⟨Z2768,Z6747,Z2768,Z2768⟩,⟨Z3639,(R (R Z7385 u46 46) u110 110),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,Z4076,(R Z7670 u108 108),Z141⟩,⟨Z1096,Z5006,Z1096,Z1096⟩,⟨(R (R Z1788 u33 33) u36 36),Z5726,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u121 Z2982 121),(R (R Z6953 u46 46) u110 110),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z492,Z4244,Z492,Z492⟩,⟨(R u8 Z1213 8),(R Z5111 u120 120),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2276,(R Z6076 u108 108),Z2276,Z2276⟩,⟨Z3236,Z7083,Z3236,Z3236⟩⟩,⟨⟨Z677,Z4428,Z677,Z677⟩,⟨(R u27 Z1398 27),(R Z5264 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2621,(R Z6508 u108 108),Z2621,Z2621⟩,⟨Z3449,Z7234,Z3449,Z3449⟩⟩,⟨⟨Z921,(R Z4696 u120 120),Z921,Z921⟩,⟨Z1539,Z5473,Z1539,Z1539⟩,⟨Z2813,Z6795,Z2813,Z2813⟩,⟨Z3727,Z7507,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R (R Z7554 u46 46) u110 110),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z4912,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1565 27),Z5539,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2877,(R Z6832 u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u8 Z263 8),Z4132,Z7727,(R u8 Z263 8)⟩,⟨Z1132,Z5046,Z1132,Z1132⟩,⟨(R u101 Z1903 101),(R Z5803 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z3100,Z6980,Z3100,Z3100⟩⟩,⟨⟨(R u91 Z546 91),(R Z4300 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5159,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u112 Z2414 112),Z6154,(R u112 Z2414 112),(R u112 Z2414 112)⟩,⟨Z3277,(R Z7121 u108 108),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z731 16),Z4506,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1469,Z5339,Z1469,Z1469⟩,⟨Z2665,(R (R Z6662 u46 46) u110 110),Z2665,Z2665⟩,⟨Z3536,(R Z7313 u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R Z7583 u85 85),(R u1 Z40 1)⟩,⟨Z1013,(R Z4948 u120 120),Z1013,Z1013⟩,⟨(R u16 Z1620 16),(R Z5647 u120 120),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u121 Z2938 121),Z6882,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4174 u120 120),(R Z7831 u108 108),(R u8 Z356 8)⟩,⟨Z1148,Z5070,Z1148,Z1148⟩,⟨(R u121 Z2109 121),(R Z5863 u120 120),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3150 121),(R Z7019 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z605,Z4348,Z605,Z605⟩,⟨Z1355,Z5191,Z1355,Z1355⟩,⟨(R u121 Z2532 121),(R Z6350 u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3321,(R (R Z7162 u46 46) u110 110),Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4548,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1507,Z5371,Z1507,Z1507⟩,⟨(R u37 Z2710 37),Z6727,(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3598,Z7340,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R (R (R Z7622 u46 46) u85 85) u110 110),(R u1 Z92 1)⟩,⟨Z1036,Z4989,Z1036,Z1036⟩,⟨(R Z1658 u80 80),(R Z5698 u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2954 57),Z6918,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z459,Z4206,Z459,Z459⟩,⟨(R Z1197 u85 85),Z5093,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2217 u108 108),(R (R Z6007 u46 46) u110 110),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3205 u110 110),Z7036,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z648,Z4398,Z648,Z648⟩,⟨(R u91 Z1385 91),Z5242,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2585,(R Z6430 u85 85),Z2585,Z2585⟩,⟨Z3390,Z7212,Z3390,Z3390⟩⟩,⟨⟨Z898,Z4648,Z898,Z898⟩,⟨Z1527,Z5432,Z1527,Z1527⟩,⟨Z2778,Z6753,Z2778,Z2778⟩,⟨Z3645,Z7394,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z175,Z4092,(R (R Z7675 u46 46) u110 110),Z175⟩,⟨Z1100,Z5021,Z1100,Z1100⟩,⟨(R Z1817 u103 103),Z5730,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6958,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z498,Z4252,Z498,Z498⟩,⟨(R u8 Z1218 8),Z5115,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z2313 101),Z6082,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3246,Z7091,Z3246,Z3246⟩⟩,⟨⟨(R u16 Z685 16),Z4448,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1402 27),Z5279,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2639,Z6520,Z2639,Z2639⟩,⟨Z3488,Z7246,Z3488,Z3488⟩⟩,⟨⟨Z926,Z4708,Z926,Z926⟩,⟨Z1543,Z5485,Z1543,Z1543⟩,⟨Z2830,Z6801,Z2830,Z2830⟩,⟨Z3753,(R Z7515 u108 108),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,Z7563,(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4918,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1580 91),Z5599,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2885 u40 40),(R (R Z6850 u46 46) u110 110),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4140,(R (R Z7782 u46 46) u110 110),(R (R Z296 u72 72) u102 102)⟩,⟨Z1136,(R Z5052 u120 120),Z1136,Z1136⟩,⟨(R u37 Z1915 37),(R Z5813 u120 120),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z3105,(R (R Z6986 u46 46) u110 110),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z555 91),Z4312,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1324,Z5163,Z1324,Z1324⟩,⟨Z2421,Z6178,Z2421,Z2421⟩,⟨Z3291,(R (R Z7139 u46 46) u110 110),Z3291,Z3291⟩⟩,⟨⟨Z761,Z4518,Z761,Z761⟩,⟨(R Z1494 u85 85),Z5350,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u100 Z2676 100),(R (R Z6670 u46 46) u110 110),(R u100 Z2676 100),(R u100 Z2676 100)⟩,⟨Z3543,Z7318,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3863,(R (R Z7598 u85 85) u108 108),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1018,Z4955,Z1018,Z1018⟩,⟨Z1634,Z5651,Z1634,Z1634⟩,⟨(R u121 Z2942 121),Z6889,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u8 Z365 8),Z4182,(R (R Z7838 u46 46) u110 110),(R u8 Z365 8)⟩,⟨Z1170,Z5077,Z1170,Z1170⟩,⟨(R u34 Z2132 34),Z5872,(R u34 Z2132 34),(R u34 Z2132 34)⟩,⟨Z3162,(R (R Z7023 u46 46) u110 110),Z3162,Z3162⟩⟩,⟨⟨(R Z615 u108 108),Z4358,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u27 Z1363 27),Z5197,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u34 Z2553 34),(R (R Z6380 u46 46) u110 110),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3337,Z7170,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4600,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1511,(R Z5393 u120 120),Z1511,Z1511⟩,⟨(R u101 Z2732 101),Z6734,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3615,Z7351,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R Z7632 u85 85),(R u65 Z117 65)⟩,⟨Z1040,Z4994,Z1040,Z1040⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),Z5705,(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,⟨(R u121 Z2974 121),Z6927,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z478,Z4218,Z478,Z478⟩,⟨Z1201,Z5099,Z1201,Z1201⟩,⟨Z2222,Z6046,Z2222,Z2222⟩,⟨(R Z3210 u110 110),Z7042,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z666,(R Z4406 u120 120),Z666,Z666⟩,⟨(R u91 Z1390 91),Z5247,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2591 u98 98),(R Z6440 u85 85),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3415,(R (R Z7220 u85 85) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z908,Z4682,Z908,Z908⟩,⟨Z1531,Z5452,Z1531,Z1531⟩,⟨Z2797,Z6765,Z2797,Z2797⟩,⟨Z3661,(R (R Z7494 u85 85) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4108 u120 120),Z7682,(R u100 Z183 100)⟩,⟨Z1104,Z5026,Z1104,Z1104⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5741,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6964 u85 85) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z504,Z4260,Z504,Z504⟩,⟨Z1228,Z5124,Z1228,Z1228⟩,⟨(R u101 Z2322 101),Z6090,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3259,(R Z7096 u85 85),Z3259,Z3259⟩⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨(R u91 Z1422 91),Z5301,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2645,(R Z6574 u108 108),Z2645,Z2645⟩,⟨Z3496,(R Z7275 u108 108),Z3496,Z3496⟩⟩,⟨⟨Z930,(R Z4716 u120 120),Z930,Z930⟩,⟨Z1547,(R Z5499 u120 120),Z1547,Z1547⟩,⟨(R (R Z2853 u103 103) u120 120),(R Z6807 u85 85),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,⟨Z3776,Z7520,Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34686 ok34686)
