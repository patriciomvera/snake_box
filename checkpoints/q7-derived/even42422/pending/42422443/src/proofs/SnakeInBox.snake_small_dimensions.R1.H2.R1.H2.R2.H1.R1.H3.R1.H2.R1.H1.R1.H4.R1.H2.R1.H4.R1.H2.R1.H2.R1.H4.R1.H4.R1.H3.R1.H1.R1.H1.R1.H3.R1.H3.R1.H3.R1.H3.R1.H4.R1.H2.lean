import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s33423 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244381) (lf 57349) (lf 57349)) (node (lf 1333096279248805926) (lf 9297996768450533867548) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 9445602263833815416992) (lf 7231844329804901122060) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1958123) (lf 9445732861622180626480) (lf 1958123) (lf 1958123))) (node (node (lf 113261375774854) (lf 1116999920173121560) (lf 113261375774854) (lf 113261375774854)) (node (lf 12819226767) (lf 8412679184486756958292) (lf 12819226767) (lf 12819226767)) (node (lf 7449731087) (lf 8781370833098833657870) (lf 7449731087) (lf 7449731087)) (lf 16712114405)) (node (node (lf 51131384569883) (lf 1135043458626453624) (lf 51131384569883) (lf 51131384569883)) (node (lf 3825639449) (lf 135800021450778) (lf 3825639449) (lf 3825639449)) (node (lf 14967070875) (lf 7231916395095520575514) (lf 14967070875) (lf 14967070875)) (lf 141304358985951)) (node (node (lf 10625756950164884652056) (lf 117660629778496) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138589) (lf 990895284127760444) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313249) (lf 1153009474127659040) (lf 70925010313249) (lf 70925010313249)) (lf 3490079))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 11745468579) (lf 9372080982320913285148) (lf 11745468579) (lf 11745468579)) (node (lf 1026937276964839618) (lf 7305703363693911605260) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8523735087) (lf 1153024867290447932) (lf 8523735087) (lf 8523735087))) (node (node (lf 14295670941) (lf 878300894926897196) (lf 14295670941) (lf 14295670941)) (node (lf 106114751783081) (lf 1112473779751305228) (lf 106114751783081) (lf 106114751783081)) (node (lf 5704933445) (lf 8191147080333092323342) (lf 5704933445) (lf 5704933445)) (lf 2039929)) (node (node (lf 12684894365) (lf 116558702215196) (lf 12684894365) (lf 12684894365)) (node (lf 9150449853405299277976) (lf 990890335050367008) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053766813) (lf 9445615755937240875034) (lf 139103053766813) (lf 139103053766813)) (lf 70927023808577)) (node (node (lf 1335331) (lf 139652339056726) (lf 1335331) (lf 1335331)) (node (lf 4362592287) (lf 1153029268759904324) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 8117414159328276348964) (lf 15504007331) (lf 15504007331)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 33538124849165) (lf 7084360466799689891884) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646789) (lf 8191237151226128269324) (lf 1646789) (lf 1646789)) (node (lf 1657395038999150640) (lf 8191345268403510935620) (lf 1657395038999150640) (lf 1657395038999150640))) (node (node (lf 7895918115861830975622) (lf 1116999922454822970) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286629) (lf 990890333708189708) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631495) (lf 891790796914212878) (lf 122609976631495) (lf 122609976631495)) (lf 16846250171)) (node (node (lf 52229017165839) (lf 136350046027806) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026805) (lf 135800692539428) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 8191093047033168429088) (lf 69825498701855) (lf 69825498701855)) (lf 141304358969569)) (node (node (lf 125905424130211) (lf 7896161310237346398232) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325151) (lf 135805658841168) (lf 17114325151) (lf 17114325151)) (node (lf 61029808365639) (lf 1071946878650286116) (lf 61029808365639) (lf 61029808365639)) (lf 3375425))) (node (node (node (lf 9887652997285959254020) (lf 13087653934) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941189316623) (lf 8265006138411358617658) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925339) (lf 9445732841830971326476) (lf 1925339) (lf 1925339)) (node (lf 1859795) (lf 1153042459476590672) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 1117009268907638868) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515687) (lf 78070694699022) (lf 1515687) (lf 1515687)) (node (lf 8120967193) (lf 7231844337501482516506) (lf 8120967193) (lf 8120967193)) (lf 141304224719037)) (node (node (lf 105014032031887) (lf 139649520484396) (lf 105014032031887) (lf 105014032031887)) (node (lf 95507501207548606221221916) (lf 1112510066051481648) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918370892693662) (lf 8781496943784004911136) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3178765)) (node (node (lf 6912532487) (lf 6420241642551826022428) (lf 6912532487) (lf 6912532487)) (node (lf 141300197744817) (lf 8781289767206029213708) (lf 141300197744817) (lf 141300197744817)) (node (lf 15503794345) (lf 8191237171017337569328) (lf 15503794345) (lf 15503794345)) (lf 3162443)))) (node (node (node (node (lf 286727) (lf 3162463) (lf 286727) (lf 286727)) (node (lf 11879653543) (lf 1135017067730141212) (lf 11879653543) (lf 11879653543)) (node (lf 1630403) (lf 8191075021639542636556) (lf 1630403) (lf 1630403)) (node (lf 1024107) (lf 8117450201319434911804) (lf 1024107) (lf 1024107))) (node (node (lf 1237139) (lf 1008913529384468508) (lf 1237139) (lf 1237139)) (node (lf 131404458745999) (lf 9298276022413756923988) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 7231862345302922264590) (lf 16040845519) (lf 16040845519)) (lf 16980549845)) (node (node (lf 51131384569869) (lf 94568200896536) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120705081) (lf 806234503990509600) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605853) (lf 8191147086930162090010) (lf 68725718605853) (lf 68725718605853)) (lf 141304358756543)) (node (node (lf 88521357631641) (lf 14228717652) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472861) (lf 891820483057057843) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490653) (lf 9445804910420125663264) (lf 141302345490653) (lf 141302345490653)) (lf 3326241))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 12550791331) (lf 1008916278297755678) (lf 12550791331) (lf 12550791331)) (node (lf 12027736546106338197510) (lf 8781442889593360089100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1144045712696983726) (lf 8781650081564498575420) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 116560313417874) (lf 1116999921515298860) (lf 116560313417874) (lf 116560313417874)) (node (lf 97318457409704) (lf 806241099718197260) (lf 97318457409704) (lf 97318457409704)) (node (lf 121510330785989) (lf 7305757407988951777294) (lf 121510330785989) (lf 121510330785989)) (lf 1153058410315284664)) (node (node (lf 121508719763613) (lf 136349911810076) (lf 121508719763613) (lf 121508719763613)) (node (lf 94905178124558541550665754) (lf 1071955128343183392) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 990876586591518746) (lf 139103322218653) (lf 139103322218653)) (lf 8658067577)) (node (node (lf 15235063971) (lf 139653010145376) (lf 15235063971) (lf 15235063971)) (node (lf 8523341883) (lf 1112519963132674118) (lf 8523341883) (lf 8523341883)) (node (lf 6778806309) (lf 882795692287361060) (lf 6778806309) (lf 6778806309)) (lf 3424567))) (node (node (node (lf 11275534470) (lf 3473789) (lf 11275534470) (lf 11275534470)) (node (lf 11879686309) (lf 1008916279237279788) (lf 11879686309) (lf 11879686309)) (node (lf 647179) (lf 8117459182130410602508) (lf 647179) (lf 647179)) (node (lf 2023669) (lf 9445804930211334963268) (lf 2023669) (lf 2023669))) (node (node (lf 10805780631) (lf 1008913531800387648) (lf 10805780631) (lf 10805780631)) (node (lf 11363716797751741530148) (lf 1071955127001006092) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1108003719927611542) (lf 9445624756539425865742) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389615709)) (node (node (lf 86441664369572614550798358) (lf 105564391079976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 1112492473865175088) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664121374) (lf 7231916398394055458848) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224751809)) (node (node (lf 125905692598437) (lf 8412679151501408124952) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010401) (lf 1071977669606621276) (lf 35738222010401) (lf 35738222010401)) (node (lf 15504007335) (lf 9445732855025110859812) (lf 15504007335) (lf 15504007335)) (lf 3547567))) (node (node (node (lf 13691617421) (lf 1638595) (lf 13691617421) (lf 13691617421)) (node (lf 11142328850567662002214) (lf 9298113878533520130106) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14832738445) (lf 6493947546356924235790) (lf 14832738445) (lf 14832738445)) (node (lf 2007157) (lf 8781650099156684619868) (lf 2007157) (lf 2007157))) (node (node (lf 120409073901723) (lf 1008923977362178134) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466535) (lf 1112510063769780238) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 8781370839695903424538) (lf 1794139) (lf 1794139)) (lf 1153060609606975676)) (node (node (lf 122608365592719) (lf 105565196386356) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899516968988) (lf 1071953476324278320) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051153) (lf 8117450185926272122912) (lf 53332690051153) (lf 53332690051153)) (lf 3293453)) (node (node (lf 15503532199) (lf 900814493943431196) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 6493947545257412608012) (lf 106115557105825) (lf 106115557105825)) (node (lf 16711753897) (lf 8117459201921619902512) (lf 16711753897) (lf 16711753897)) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 9371909845535072895004) (lf 11879653541) (lf 11879653541)) (node (lf 1459221260487139394) (lf 6936714439023520940044) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1024101) (lf 891816085681651772) (lf 1024101) (lf 1024101))) (node (node (lf 14161240211) (lf 1116999920575774750) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 9298167937122211463254) (lf 35737416622121) (lf 35737416622121)) (node (lf 184724396580942) (lf 8191093037137563779086) (lf 184724396580942) (lf 184724396580942)) (lf 16443416757)) (node (node (lf 121506840682651) (lf 86871887822876) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622745) (lf 1112492472791433248) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 846761397710192666) (lf 68725718556701) (lf 68725718556701)) (lf 9445881521099734106302)) (node (node (lf 106113677893785) (lf 16913072252) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100905906333) (lf 107757508788275) (lf 139100905906333) (lf 139100905906333)) (node (lf 140752589668572) (lf 792723699739787300) (lf 140752589668572) (lf 140752589668572)) (lf 3408169))) (node (node (node (lf 1171591) (lf 3506547) (lf 1171591) (lf 1171591)) (node (lf 128655344107682) (lf 7822194198753371848744) (lf 128655344107682) (lf 128655344107682)) (node (lf 8486466157489772093634) (lf 846753701128798220) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9372022478413690945710) (lf 8117459212916736180292) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671562903) (lf 878307492533633076) (lf 10671562903) (lf 10671562903)) (node (lf 483379) (lf 1112496869495832588) (lf 483379) (lf 483379)) (node (lf 14832804037) (lf 8781496933888400261134) (lf 14832804037) (lf 14832804037)) (lf 8389615675)) (node (node (lf 121508719730829) (lf 94568603549726) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001528627387) (lf 846775147242684452) (lf 138001528627387) (lf 138001528627387)) (node (lf 8265136760400524181660) (lf 8781641055673546145818) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8658067521)) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 120958292295760) (lf 12953575599) (lf 12953575599)) (node (lf 15369789605) (lf 9445615761434799013924) (lf 15369789605) (lf 15369789605)) (lf 3391803))) (node (node (node (lf 13423149208) (lf 3441023) (lf 13423149208) (lf 13423149208)) (node (lf 11611185293) (lf 9371900847131911159852) (lf 11611185293) (lf 11611185293)) (node (lf 1679555) (lf 990868890010124300) (lf 1679555) (lf 1679555)) (node (lf 2007219) (lf 1153030364848586822) (lf 2007219) (lf 2007219))) (node (node (lf 12416458905) (lf 1135014321366990912) (lf 12416458905) (lf 12416458905)) (node (lf 12685058213) (lf 806232303759261710) (lf 12685058213) (lf 12685058213)) (node (lf 8120885333) (lf 1152999578523009038) (lf 8120885333) (lf 8120885333)) (lf 70926889361469)) (node (node (lf 122606352326811) (lf 102266124582956) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860077) (lf 891811144321777712) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025162911) (lf 8191147090228696973344) (lf 123710025162911) (lf 123710025162911)) (lf 1157564759124410560)) (node (node (lf 1026915284316102818) (lf 7895918118056491204636) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 35737953509409) (lf 6051171644292049518604) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407143526599) (lf 846773492338098224) (lf 131407143526599) (lf 131407143526599)) (lf 3260741))) (node (node (node (lf 9961448981879698046982) (lf 15302418532) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16040468655) (lf 9372080998813587701818) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 8781343811501069385742) (lf 6376005711) (lf 6376005711)) (lf 8121131061)) (node (node (lf 981886983818403986) (lf 1026943873429831776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 2023615) (lf 806234503587856410) (lf 2023615) (lf 2023615)) (node (lf 8255135771) (lf 7231862351899992031258) (lf 8255135771) (lf 8255135771)) (lf 1153060609204125884)) (node (node (lf 8191210140627843104910) (lf 136351522422836) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139101174472891) (lf 1153018270221000752) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838175) (lf 891800692518862880) (lf 8657838175) (lf 8657838175)) (lf 3244303)) (node (node (lf 15503581351) (lf 9297933718055750565916) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 693631313797922828) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117019166727536808) (lf 990888681219424304) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3260753)))) (node (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 9298185919634883772444) (lf 12416589993) (lf 12416589993)) (node (lf 125908377215173) (lf 8191093036038052151308) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639378441198141484) (lf 9445624781828193304636) (lf 1639378441198141484) (lf 1639378441198141484))) (node (node (lf 14295474323) (lf 954870334661230632) (lf 14295474323) (lf 14295474323)) (node (lf 4362477613) (lf 9372081032898448162936) (lf 4362477613) (lf 4362477613)) (node (lf 14430134419) (lf 7231916388498450808846) (lf 14430134419) (lf 14430134419)) (lf 2040055)) (node (node (lf 103914386186381) (lf 98966515908636) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 87966299349024) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 7305793443383040573466) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023841401)) (node (node (lf 1008894837821505688) (lf 138552693194836) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808193998979228) (lf 1112510067393658948) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913040483) (lf 9445525689442251440164) (lf 6913040483) (lf 6913040483)) (lf 3440943))) (node (node (node (lf 10134610055) (lf 3408249) (lf 10134610055) (lf 10134610055)) (node (lf 3288703013) (lf 7896071247040891846696) (lf 3288703013) (lf 3288703013)) (node (lf 8486466157489704943750) (lf 9445579719443640451084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449747505) (lf 990899676335702084) (lf 7449747505) (lf 7449747505))) (node (node (lf 14429642899) (lf 1135014320561684532) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 76971183071244) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 8117450176030667472910) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 34636831121435) (lf 116558836432926) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819325083) (lf 891811143516471332) (lf 12819325083) (lf 12819325083)) (node (lf 9298167940976408625308) (lf 7231862355198526914592) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8657838145)) (node (node (lf 55528894341157) (lf 900814493674995736) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 135804584968272) (lf 12819325087) (lf 12819325087)) (node (lf 15369543845) (lf 8781541981979301953572) (lf 15369543845) (lf 15369543845)) (lf 3277117))) (node (node (node (lf 1155085) (lf 10603749406) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 7084387492795500675124) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794255) (lf 8191345237617185357836) (lf 1794255) (lf 1794255)) (node (lf 2023603) (lf 8781650087062056714310) (lf 2023603) (lf 2023603))) (node (node (lf 32437673631771) (lf 138551888470140) (lf 32437673631771) (lf 32437673631771)) (node (lf 516135) (lf 1112485874513608718) (lf 516135) (lf 516135)) (node (lf 8120885273) (lf 9445804900524521013262) (lf 8120885273) (lf 8120885273)) (lf 141304224768221)) (node (node (lf 122606352326799) (lf 117659287601196) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311925) (lf 98418102501424) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 7305757417884556427296) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3162371)) (node (node (lf 1368103) (lf 9371657643955939688476) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 7305550241306580729868) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504023753) (lf 9445579739234849751088) (lf 15504023753) (lf 15504023753)) (lf 3211591))) (node (node (node (lf 81605370723245044522893318) (lf 17047249022) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458762415) (lf 1117010368754810966) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 7231844330904412749838) (lf 7449731143) (lf 7449731143)) (lf 7852564565)) (node (node (lf 33537319477275) (lf 1117018065000661092) (lf 33537319477275) (lf 33537319477275)) (node (lf 9076653869361316282518) (lf 1112492472388780058) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846135515) (lf 8191093043734633545754) (lf 16846135515) (lf 16846135515)) (lf 115457138711704186634747966)) (node (node (lf 35736342749213) (lf 123157785346106) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399599773) (lf 103359462211635) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838173) (lf 9445624766435030515744) (lf 8657838173) (lf 8657838173)) (lf 3195163)) (node (node (lf 26940786663461) (lf 6862999529118679597084) (lf 26940786663461) (lf 26940786663461)) (node (lf 9445602264933595545776) (lf 9445426597056309575692) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 909419) (lf 8191345257408394657840) (lf 909419) (lf 909419)) (lf 3227993))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (node (lf 1333096279248805924) (lf 9298023790048298139676) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 565315) (lf 7305631306099873546252) (lf 565315) (lf 565315)) (node (lf 1925347) (lf 9445804919216218685488) (lf 1925347) (lf 1925347))) (node (node (lf 113261375897743) (lf 954870333855924252) (lf 113261375897743) (lf 113261375897743)) (node (lf 16040583343) (lf 9150548947436481200212) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 9445453619753585475598) (lf 14966972615) (lf 14966972615)) (lf 16712114389)) (node (node (lf 33537319477261) (lf 1144050657881211000) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639541) (lf 990890334647713818) (lf 8120639541) (lf 8120639541)) (node (lf 14698569883) (lf 7305703371390492999706) (lf 14698569883) (lf 14698569883)) (lf 141304358985919)) (node (node (lf 10625756967207516225564) (lf 123158187999296) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472885) (lf 1112510066856788028) (lf 139101174472885) (lf 139101174472885)) (node (lf 8657838161) (lf 8191345248612301635616) (lf 8657838161) (lf 8657838161)) (lf 3178785))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 12550791341) (lf 8264916051025648255006) (lf 12550791341) (lf 12550791341)) (node (lf 1630279) (lf 792710505600253964) (lf 1630279) (lf 1630279)) (node (lf 131407411994799) (lf 8191345264005464424508) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 98966516727954) (lf 878304193461829676) (lf 98966516727954) (lf 98966516727954)) (node (lf 106114751766697) (lf 806232303625043980) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241820741) (lf 8781442890692871716878) (lf 6241820741) (lf 6241820741)) (lf 13872528070710259515448)) (node (node (lf 14832378013) (lf 117658213859356) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 1112510064977739808) (lf 1531963) (lf 1531963)) (node (lf 123709890928845) (lf 891797393983979546) (lf 123709890928845) (lf 123709890928845)) (lf 8658083937)) (node (node (lf 6644080675) (lf 125359358771296) (lf 6644080675) (lf 6644080675)) (node (lf 8523358271) (lf 1153057307447263300) (lf 8523358271) (lf 8523358271)) (node (lf 8634112179769926238370) (lf 8191201135623248773156) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473717))) (node (node (node (lf 11342651527) (lf 3219847) (lf 11342651527) (lf 11342651527)) (node (lf 4094009381) (lf 7084387488397454164012) (lf 4094009381) (lf 4094009381)) (node (lf 647235) (lf 8781532961585907662860) (lf 647235) (lf 647235)) (node (lf 1007733) (lf 8781641078763290329156) (lf 1007733) (lf 1007733))) (node (node (lf 1253401) (lf 1144021520219095098) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782372) (lf 1112510063635562508) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609976533143) (lf 8117459183229922230286) (lf 122609976533143) (lf 122609976533143)) (lf 16846119099)) (node (node (lf 52228882915351) (lf 138549069316126) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738222026797) (lf 1112510065246175268) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364418591) (lf 8781388857392947822624) (lf 69825364418591) (lf 69825364418591)) (lf 141304358969537)) (node (node (lf 99517413499043) (lf 8265096191712208519192) (lf 99517413499043) (lf 99517413499043)) (node (lf 9371810785588751483038) (lf 140749501890640) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208400242012121219110) (lf 1153011673150914596) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408193))) (node (node (node (lf 112711552966797) (lf 13087703092) (lf 112711552966797) (lf 112711552966797)) (node (lf 34637904994319) (lf 954873084648259642) (lf 34637904994319) (lf 34637904994319)) (node (lf 1053962173398220994) (lf 9445804899425009385484) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1859763) (lf 1071978764487606352) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957988797898440714) (lf 1135023667417153620) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515671) (lf 98415820800014) (lf 1515671) (lf 1515671)) (node (lf 1549291054145634328) (lf 720660608143589402) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304224522429)) (node (node (lf 122606218076303) (lf 105564793733166) (lf 122606218076303) (lf 122606218076303)) (node (lf 95509714830349899919687724) (lf 999897535378866224) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9371950412022486253726) (lf 9445579730438756728864) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195149)) (node (node (lf 11342766243) (lf 6641602571436743295004) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744801) (lf 9445372553860781031436) (lf 141300197744801) (lf 141300197744801)) (node (lf 16711983305) (lf 8781532981377116962864) (lf 16711983305) (lf 16711983305)) (lf 3195211)))) (node (node (node (node (lf 548871) (lf 3211615) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 8412670146501176623132) (lf 11879653543) (lf 11879653543)) (node (lf 1728707) (lf 8781370831999322030092) (lf 1728707) (lf 1728707)) (node (lf 876589) (lf 8191237177614407335996) (lf 876589) (lf 876589))) (node (node (lf 1269907) (lf 1116999920441557020) (lf 1269907) (lf 1269907)) (node (lf 8781505959783715618958) (lf 9372081013107238862932) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972559) (lf 7305649321597894688782) (lf 14966972559) (lf 14966972559)) (lf 16980549813)) (node (node (lf 10805813403) (lf 105563317338136) (lf 10805813403) (lf 10805813403)) (node (lf 8120639529) (lf 806241101060374560) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 8781442897289941483546) (lf 68725987057749) (lf 68725987057749)) (lf 140204578824415)) (node (node (lf 106113677910169) (lf 14362935382) (lf 106113677910169) (lf 106113677910169)) (node (lf 103915996946589) (lf 891820490371940420) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025212065) (lf 6936768495413189017636) (lf 123710025212065) (lf 123710025212065)) (lf 3227941))) (node (node (node (lf 2617368583) (lf 3359091) (lf 2617368583) (lf 2617368583)) (node (lf 102266259734690) (lf 9298113863140357341214) (lf 102266259734690) (lf 102266259734690)) (node (lf 12027736550504384708614) (lf 9445525676248111906828) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1076488969238724782) (lf 9445732868219250393148) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 116560313417880) (lf 1135014320024813612) (lf 116560313417880) (lf 116560313417880)) (node (lf 105564995961000) (lf 1112485874379390988) (lf 105564995961000) (lf 105564995961000)) (node (lf 14832804051) (lf 846754800640425998) (lf 14832804051) (lf 14832804051)) (lf 2056315)) (node (node (lf 12684861581) (lf 138548935098396) (lf 12684861581) (lf 12684861581)) (node (lf 11585104751532957909018) (lf 1112519960582537248) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053717661) (lf 999883785980477466) (lf 139103053717661) (lf 139103053717661)) (lf 70926889590881)) (node (node (lf 1368227) (lf 136354743648356) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 1153030368271532102) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 8117450188125295378468) (lf 7852564549) (lf 7852564549)) (lf 3473719))) (node (node (node (lf 13423018118) (lf 3359103) (lf 13423018118) (lf 13423018118)) (node (lf 12685025453) (lf 8486457131592242069548) (lf 12685025453) (lf 12685025453)) (node (lf 876635) (lf 8191246158425383026700) (lf 876635) (lf 876635)) (node (lf 2056437) (lf 990900775847329862) (lf 2056437) (lf 2056437))) (node (node (lf 1253527) (lf 1026927930309902400) (lf 1253527) (lf 1253527)) (node (lf 103916265447589) (lf 1112519959240359948) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553853078) (lf 990869989521752078) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389615677)) (node (node (lf 88521357615255) (lf 123156577386536) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504349) (lf 882803945067020336) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424395685918) (lf 7305703374689027883040) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224555201)) (node (node (lf 125906229469349) (lf 9150548914451132366872) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221944865) (lf 1112519964743286878) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040911047) (lf 9445804912619148918820) (lf 16040911047) (lf 16040911047)) (lf 3178821))) (node (node (node (lf 112161730035853) (lf 14228676692) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879702695) (lf 9298167921729048674362) (lf 11879702695) (lf 11879702695)) (node (lf 120960037978252) (lf 6936669404126758780942) (lf 120960037978252) (lf 120960037978252)) (node (lf 8389599349) (lf 9445732885811436437596) (lf 8389599349) (lf 8389599349))) (node (node (lf 837756402579759250) (lf 1117010368419266646) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466519) (lf 1071955127135223822) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 9445453626350655242266) (lf 6376104027) (lf 6376104027)) (lf 9445872513900345000124)) (node (node (lf 7010483411371519295630) (lf 13423247412) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557187765) (lf 1112519961656279088) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 8191237162221244547104) (lf 70925010329693) (lf 70925010329693)) (lf 3326221)) (node (node (lf 11745419427) (lf 8412490002516081475612) (lf 11745419427) (lf 11745419427)) (node (lf 141300197728433) (lf 6936669403027247153164) (lf 141300197728433) (lf 141300197728433)) (node (lf 136354878750920) (lf 8191246178216592326704) (lf 136354878750920) (lf 136354878750920)) (lf 3178833)))) (node (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 9298167905236374257692) (lf 12416524453) (lf 12416524453)) (node (lf 1459212463387459588) (lf 7305649320498383061004) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 827437) (lf 8117459208518689669180) (lf 827437) (lf 827437))) (node (node (lf 10537345171) (lf 1144021518340046878) (lf 10537345171) (lf 10537345171)) (node (lf 3288719401) (lf 9150611998930776129622) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 8781388847497343172622) (lf 14430150867) (lf 14430150867)) (lf 991351)) (node (node (lf 10537361549) (lf 92369446043676) (lf 10537361549) (lf 10537361549)) (node (lf 16711622837) (lf 882803943993278496) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 8117414153830718210074) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445881521099733975230)) (node (node (lf 123708011454621) (lf 123159530176596) (lf 123708011454621) (lf 123708011454621)) (node (lf 7084401006900703232156) (lf 107764152664132) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 123709958095008) (lf 8117360116132747804708) (lf 123709958095008) (lf 123709958095008)) (lf 3424553))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (node (lf 128655344124066) (lf 9297942731852075089960) (lf 128655344124066) (lf 128655344124066)) (node (lf 7896134315035445444742) (lf 8117414146134136815628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1056879) (lf 8191246189211708604484) (lf 1056879) (lf 1056879))) (node (node (lf 10268893319) (lf 1008913530995081268) (lf 10268893319) (lf 10268893319)) (node (lf 417827) (lf 891789696731340812) (lf 417827) (lf 417827)) (node (lf 16443482325) (lf 9445579720543152078862) (lf 16443482325) (lf 16443482325)) (lf 8523833435)) (node (node (lf 8117414157133615939724) (lf 98966650126366) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107355) (lf 1112492473059868708) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976811344028) (lf 8781650062872800903194) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658034785)) (node (node (lf 29140078370853) (lf 139654889193596) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 120954265763920) (lf 12953575583) (lf 12953575583)) (node (lf 125909316706469) (lf 891802891542118436) (lf 125909316706469) (lf 125909316706469)) (lf 3440955))) (node (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 12684992653) (lf 8265105209906579554348) (lf 12684992653) (lf 12684992653)) (node (lf 1794253) (lf 999876089399083020) (lf 1794253) (lf 1794253)) (node (lf 2056439) (lf 8191345269503022563398) (lf 2056439) (lf 2056439))) (node (node (lf 1515673) (lf 1144021520621748288) (lf 1515673) (lf 1515673)) (node (lf 16443220149) (lf 806234502782550030) (lf 16443220149) (lf 16443220149)) (node (lf 5839167513) (lf 8191345238716696985614) (lf 5839167513) (lf 5839167513)) (lf 8389566525)) (node (node (lf 88521357582479) (lf 105564659515436) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860061) (lf 891809491229130800) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025097375) (lf 8781442900588476366880) (lf 123710025097375) (lf 123710025097375)) (lf 1157564759124213952)) (node (node (lf 1026919682362613922) (lf 8264852999531353325596) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 70922862469153) (lf 6493893502061884063756) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143297191) (lf 8117414165925346115632) (lf 131407143297191) (lf 131407143297191)) (lf 3293509))) (node (node (node (lf 9961593097067773902854) (lf 15436636262) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318524477583) (lf 9298167925027583557696) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747535) (lf 9445426598155821203470) (lf 7449747535) (lf 7449747535)) (lf 8389566565)) (node (node (lf 981886983952621714) (lf 1117015865977405536) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1368215) (lf 806241100657721370) (lf 1368215) (lf 1368215)) (node (lf 104576584825608357357961242) (lf 7305649328194964455450) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2089087)) (node (node (lf 8191210140627843072142) (lf 139650057355316) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399665325) (lf 1153057306105086000) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338081) (lf 8117459193125526880288) (lf 6510338081) (lf 6510338081)) (lf 3260687)) (node (node (lf 15503515783) (lf 9371720694350722990108) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695649) (lf 8117261023746805940236) (lf 141300197695649) (lf 141300197695649)) (node (lf 136354878521512) (lf 999895880608383024) (lf 136354878521512) (lf 136354878521512)) (lf 3342673)))) (node (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 9371972895929856196636) (lf 12416589993) (lf 12416589993)) (node (lf 954875284611965122) (lf 8781388846397831544844) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1957999) (lf 990895278289190972) (lf 1957999) (lf 1957999))) (node (node (lf 12147990681) (lf 963877533915988008) (lf 12147990681) (lf 12147990681)) (node (lf 4362477609) (lf 806222408020246540) (lf 4362477609) (lf 4362477609)) (node (lf 8043744303020015894674) (lf 7305703364793423233038) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2089207)) (node (node (lf 121506572230797) (lf 102265050841116) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416524441) (lf 98417028759584) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 882790194729222170) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8658083965)) (node (node (lf 8265006124671624773784) (lf 139652204838996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1564735) (lf 1112511166905303108) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 7231970443788607258660) (lf 15504023779) (lf 15504023779)) (lf 3506479))) (node (node (node (lf 11208351879) (lf 3424633) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 9298113868637915480104) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512069) (lf 7305793435686459179020) (lf 13490512069) (lf 13490512069)) (node (lf 1056849) (lf 999906875724660804) (lf 1056849) (lf 1056849))) (node (node (lf 10671546503) (lf 1144021519816441908) (lf 10671546503) (lf 10671546503)) (node (lf 1466531) (lf 98415686582284) (lf 1466531) (lf 1466531)) (node (lf 5839151175) (lf 8191237152325639897102) (lf 5839151175) (lf 5839151175)) (lf 16980599003)) (node (node (lf 52229017165851) (lf 117658348077086) (lf 52229017165851) (lf 52229017165851)) (node (lf 16845856923) (lf 90165322604580) (lf 16845856923) (lf 16845856923)) (node (lf 1826911) (lf 7305649331493499338784) (lf 1826911) (lf 1826911)) (lf 141304359002361)) (node (node (lf 88253503491431971867082756) (lf 963880281621315608) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 130849266335795) (lf 17114325179) (lf 17114325179)) (node (lf 134705543946405) (lf 9445624768634053771300) (lf 134705543946405) (lf 134705543946405)) (lf 3309885))) (node (node (node (lf 1206980094170578948) (lf 13087522846) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103915460010125) (lf 8264979113515059462196) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925327) (lf 8781641047976964751372) (lf 1925327) (lf 1925327)) (node (lf 2056419) (lf 9445804931310846591046) (lf 2056419) (lf 2056419))) (node (node (lf 50031738740763) (lf 963886881576763476) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123072213014) (lf 846775145766289422) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967253) (lf 6051252716781923729434) (lf 8120967253) (lf 8120967253)) (lf 141304224768189)) (node (node (lf 122608365609119) (lf 123156845821996) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221912093) (lf 96765009854512) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265145767599913156766) (lf 846764696245076000) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3252619)) (node (node (lf 3154452519) (lf 6346436651858344083484) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421857) (lf 639588118269378572) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504023721) (lf 7305793455477668479024) (lf 15504023721) (lf 15504023721)) (lf 3227975))) (node (node (node (lf 96217938911367) (lf 954870333587488792) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221903) (lf 1117015866312949856) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 720654011073822734) (lf 5302181903) (lf 5302181903)) (lf 7852564533)) (node (node (lf 51129505521691) (lf 1135032463510175844) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 882803943590625306) (lf 1515577) (lf 1515577)) (node (lf 14832853147) (lf 8781388854094412939290) (lf 14832853147) (lf 14832853147)) (lf 115457138711704186634616894)) (node (node (lf 53330676293663) (lf 136351925076026) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021037) (lf 103366106153020) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321697) (lf 990879885126402080) (lf 6510321697) (lf 6510321697)) (lf 3277083)) (node (node (lf 10920724719606218145828) (lf 7084360458003596869660) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602264933595545760) (lf 6051252709085342334988) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1007723) (lf 8781641067768174051376) (lf 1007723) (lf 1007723)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3293533) (lf 548869) (lf 548869)) (node (lf 11342766245) (lf 1008916278163537948) (lf 11342766245) (lf 11342766245)) (node (lf 581699) (lf 720652911562194956) (lf 581699) (lf 581699)) (node (lf 2056427) (lf 7305793462074738245692) (lf 2056427) (lf 2056427))) (node (node (lf 927837191354310790) (lf 963877533110681628) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 16040452239) (lf 9150593983432754987092) (lf 16040452239) (lf 16040452239)) (node (lf 16040714439) (lf 6493992582353198022670) (lf 16040714439) (lf 16040714439)) (lf 16712114357)) (node (node (lf 51129505521677) (lf 1144052856904466556) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543145) (lf 1112510064575086618) (lf 4362543145) (lf 4362543145)) (node (lf 16846119067) (lf 792718202181648410) (lf 16846119067) (lf 16846119067)) (lf 141304358887647)) (node (node (lf 10625756967207516225560) (lf 138551351017536) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557073053) (lf 1153024870713393212) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510223393) (lf 8781641058972081029152) (lf 6510223393) (lf 6510223393)) (lf 3211553))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 15772016813) (lf 8412490003615593103390) (lf 15772016813) (lf 15772016813)) (node (lf 12027736550504854511682) (lf 8117360102938608271372) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 140203773452463) (lf 8781641074365243818044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 116558702772370) (lf 878307491996762156) (lf 116558702772370) (lf 116558702772370)) (node (lf 864788446912544936) (lf 1112477078286237708) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7852499029) (lf 9445525677347623534606) (lf 7852499029) (lf 7852499029)) (lf 17249018101)) (node (node (lf 103914654638221) (lf 123155772080156) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638710399003) (lf 999897534305124384) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103322218709) (lf 8191246166121964421146) (lf 139103322218709) (lf 139103322218709)) (lf 8658083905)) (node (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 108863664291910) (lf 4228341807) (lf 4228341807)) (node (lf 1876069) (lf 9445579732637779984420) (lf 1876069) (lf 1876069)) (lf 3359031))) (node (node (node (lf 13490135175) (lf 3391869) (lf 13490135175) (lf 13490135175)) (node (lf 3020201997) (lf 7822257251347178405932) (lf 3020201997) (lf 3020201997)) (node (lf 745551) (lf 9445615748240659480588) (lf 745551) (lf 745551)) (node (lf 1007715) (lf 9445723865418042146884) (lf 1007715) (lf 1007715))) (node (node (lf 2214797335) (lf 109964250579008) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 999897532962947084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 8191246159524894654478) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9372081034554964132026)) (node (node (lf 52228882915343) (lf 139648580960286) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026781) (lf 1071955128611618852) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664186958) (lf 9445471644047699640352) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358772929)) (node (node (lf 125906229436579) (lf 9150539907251877609496) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581121) (lf 140754065293392) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 8191345250811324891172) (lf 16040911075) (lf 16040911075)) (lf 3440961))) (node (node (node (lf 11544002701) (lf 13087752250) (lf 11544002701) (lf 11544002701)) (node (lf 61026184060943) (lf 1008916280176803898) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738501) (lf 5903651735997144842254) (lf 14832738501) (lf 14832738501)) (node (lf 1728691) (lf 1153043558988234832) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 1144030866671910996) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 78073312182286) (lf 2023609) (lf 2023609)) (node (lf 12691900407449786155032) (lf 8117288053041151606810) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 139104664395965)) (node (node (lf 122608365592731) (lf 123156980039726) (lf 122608365592731) (lf 122608365592731)) (node (lf 95509714830349899919622172) (lf 1071953475719815216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1843297) (lf 7305793446681575456800) (lf 1843297) (lf 1843297)) (lf 3244301)) (node (node (lf 11745435815) (lf 6862963500321660567580) (lf 11745435815) (lf 11745435815)) (node (lf 106115557171377) (lf 5903651734897633214476) (lf 106115557171377) (lf 106115557171377)) (node (lf 16711983273) (lf 9445615768031868780592) (lf 16711983273) (lf 16711983273)) (lf 3244363)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 1384615) (lf 9298113862040845713436) (lf 1384615) (lf 1384615)) (node (lf 1859779) (lf 9445453618654073847820) (lf 1859779) (lf 1859779)) (node (lf 8389484645) (lf 8781532987974186729532) (lf 8389484645) (lf 8389484645))) (node (node (lf 1728659) (lf 878294296917508126) (lf 1728659) (lf 1728659)) (node (lf 1450033) (lf 8412724221582542372950) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 738668409583337486) (lf 16040714383) (lf 16040714383)) (lf 16443547861)) (node (node (lf 88521223397517) (lf 123155503644696) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 1112485875721568288) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 9445525683944693301274) (lf 53332555767837) (lf 53332555767837)) (lf 140204578824383)) (node (node (lf 123705863954585) (lf 15034024032) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905971885) (lf 891820486345408580) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490593) (lf 7231916400593078714404) (lf 141302345490593) (lf 141302345490593)) (lf 3309861))) (node (node (node (lf 4764852231) (lf 3391859) (lf 4764852231) (lf 4764852231)) (node (lf 128654538801314) (lf 9298194927933650157598) (lf 128654538801314) (lf 128654538801314)) (node (lf 98531217821735768159698950) (lf 7231970430594467725324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144045712696787118) (lf 9445804925813288452156) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5838725143) (lf 954870335063883822) (lf 5838725143) (lf 5838725143)) (node (lf 105564995944616) (lf 1112492471449255948) (lf 105564995944616) (lf 105564995944616)) (node (lf 14295916741) (lf 8117414147233648443406) (lf 14295916741) (lf 14295916741)) (lf 8523849851)) (node (node (lf 14832345229) (lf 139648446742556) (lf 14832345229) (lf 14832345229)) (node (lf 12819341499) (lf 1153019921635999776) (lf 12819341499) (lf 12819341499)) (node (lf 139103053652125) (lf 1071941381092147226) (lf 139103053652125) (lf 139103053652125)) (lf 70926889590849)) (node (node (lf 15235080355) (lf 138553901154406) (lf 15235080355) (lf 15235080355)) (node (lf 8523341871) (lf 1153057307581481030) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 8191237164420267802660) (lf 6778560549) (lf 6778560549)) (lf 3522871))) (node (node (node (lf 13423149190) (lf 3383707) (lf 13423149190) (lf 13423149190)) (node (lf 11879686285) (lf 9150539918246993887276) (lf 11879686285) (lf 11879686285)) (node (lf 12175328519692063621130) (lf 8781541968785162420236) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007267) (lf 999907975236288582) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 1035935129564659776) (lf 10805780631) (lf 10805780631)) (node (lf 12685090997) (lf 1153019920293822476) (lf 12685090997) (lf 12685090997)) (node (lf 9076798001593970114710) (lf 999877188910710798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067549)) (node (node (lf 88521357615247) (lf 95669054717996) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860085) (lf 1112496871911751728) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195679) (lf 792721500716531744) (lf 123710025195679) (lf 123710025195679)) (lf 141303956119745)) (node (node (lf 125906229502117) (lf 9150593950447406153752) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567473) (lf 5682236762817187397644) (lf 70922862567473) (lf 70922862567473)) (node (lf 16040911015) (lf 7231970450385677025328) (lf 16040911015) (lf 16040911015)) (lf 3195205))) (node (node (node (lf 112161730035853) (lf 14362894422) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819243183) (lf 9298194943326812946490) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 693632413309550606) (lf 1695823) (lf 1695823)) (node (lf 8121131109) (lf 9445804943405474496604) (lf 8121131109) (lf 8121131109))) (node (node (lf 981871590655615122) (lf 1135024766928781398) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564839) (lf 1112519959374577678) (lf 1564839) (lf 1564839)) (node (lf 6241869851) (lf 6493992588950267789338) (lf 6241869851) (lf 6241869851)) (lf 1153060609606779068)) (node (node (lf 8191075032088930599054) (lf 116560312827956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187757) (lf 1153018270220443696) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051105) (lf 8781532972581023940640) (lf 53332690051105) (lf 53332690051105)) (lf 3162383)) (node (node (lf 15503515811) (lf 8486276978811053899804) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728417) (lf 7231817308207136849932) (lf 141300197728417) (lf 141300197728417)) (node (lf 136354878750888) (lf 8781541988576371720240) (lf 136354878750888) (lf 136354878750888)) (lf 3211601)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 9371954881531346681884) (lf 12416524453) (lf 12416524453)) (node (lf 1459221259480481796) (lf 738667310071709708) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1024045) (lf 8191246184813662093372) (lf 1024045) (lf 1024045))) (node (node (lf 12147957907) (lf 878304193193394216) (lf 12147957907) (lf 12147957907)) (node (lf 4362477615) (lf 9372081014206750490710) (lf 4362477615) (lf 4362477615)) (node (lf 14698586323) (lf 9445471634152094990350) (lf 14698586323) (lf 14698586323)) (lf 1040503)) (node (node (lf 12684861595) (lf 94568469331996) (lf 12684861595) (lf 12684861595)) (node (lf 12953526441) (lf 1112496870838009888) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 8781496940485470027802) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9408965512754617893054)) (node (node (lf 123708011454617) (lf 125358553464916) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401697948) (lf 107760126132292) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140752589668512) (lf 8191147092427720228900) (lf 140752589668512) (lf 140752589668512)) (lf 3457321))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 900818892795314216) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 8191201122429109239820) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909393) (lf 8781541999571487998020) (lf 909393) (lf 909393))) (node (node (lf 14429659287) (lf 1026927929504596020) (lf 14429659287) (lf 14429659287)) (node (lf 417811) (lf 891789700019830796) (lf 417811) (lf 417811)) (node (lf 16443416773) (lf 7305793436785970806798) (lf 16443416773) (lf 16443416773)) (lf 8523833403)) (node (node (lf 1302559) (lf 102265185058846) (lf 1302559) (lf 1302559)) (node (lf 16845873339) (lf 882803944261713956) (lf 16845873339) (lf 16845873339)) (node (lf 9298167940976811278492) (lf 6493992592248802672672) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8658034753)) (node (node (lf 55528357437477) (lf 6346382606463792283672) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 135804450734160) (lf 17114341567) (lf 17114341567)) (node (lf 16443547845) (lf 8117459195324550135844) (lf 16443547845) (lf 16443547845)) (lf 3522875))) (node (node (node (lf 122891) (lf 13087473688) (lf 122891) (lf 122891)) (node (lf 103915728511141) (lf 9297996778346138517550) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925325) (lf 1071933684510752780) (lf 1925325) (lf 1925325)) (node (lf 2023651) (lf 8781641079862801956934) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 123158724870211) (lf 12416458905) (lf 12416458905)) (node (lf 16443154597) (lf 1112479277443743758) (lf 16443154597) (lf 16443154597)) (node (lf 8120967255) (lf 8781641049076476379150) (lf 8120967255) (lf 8120967255)) (lf 8389369917)) (node (node (lf 122606352326807) (lf 13423181868) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977645) (lf 1112497971423395888) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862815) (lf 9445525687243228184608) (lf 140202833862815) (lf 140202833862815)) (lf 1157564758855778496)) (node (node (lf 1026919682631049378) (lf 8412426952121298173980) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 96718788228421268288241712) (lf 6936615359831718608908) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870067985174806694) (lf 8191201142220318539824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342661))) (node (node (node (lf 9961593105863866925062) (lf 16644595832) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403519221927) (lf 9298276011418640646208) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465167) (lf 6051252710184853962766) (lf 5436465167) (lf 5436465167)) (lf 8389566549)) (node (node (lf 1286173) (lf 1135030264486920288) (lf 1286173) (lf 1286173)) (node (lf 2023591) (lf 1112485875318915098) (lf 2023591) (lf 2023591)) (node (lf 14967087323) (lf 738675006653104154) (lf 14967087323) (lf 14967087323)) (lf 70927023726687)) (node (node (lf 8191210140077751713934) (lf 105565599039546) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665309) (lf 882808893070671932) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332689952801) (lf 8191246169420499304480) (lf 53332689952801) (lf 53332689952801)) (lf 3326223)) (node (node (lf 8486285992611741450374) (lf 8412499009715336232988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197630113) (lf 8191048000041778364428) (lf 141300197630113) (lf 141300197630113)) (node (lf 136354744303784) (lf 1071953475720052784) (lf 136354744303784) (lf 136354744303784)) (lf 3178841)))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 1450153) (lf 9298194926834138529820) (lf 1450153) (lf 1450153)) (node (lf 1026932878649893058) (lf 6936768482219049484300) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8523735143) (lf 999902477678149692) (lf 8523735143) (lf 8523735143))) (node (node (lf 14295474329) (lf 1008913530189774888) (lf 14295474329) (lf 14295474329)) (node (lf 97318524526761) (lf 1112467182681440268) (lf 97318524526761) (lf 97318524526761)) (node (lf 1744981) (lf 792711605111881742) (lf 1744981) (lf 1744981)) (lf 2023655)) (node (node (lf 121508719730843) (lf 105563585773596) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622825) (lf 87968916832288) (lf 16711622825) (lf 16711622825)) (node (lf 123709890978005) (lf 8117450182627737239578) (lf 123709890978005) (lf 123709890978005)) (lf 8658083961)) (node (node (lf 1008911880453079196) (lf 123159664394326) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592315) (lf 1071964475467087940) (lf 4362592315) (lf 4362592315)) (node (lf 15772459235) (lf 7305757420083579682852) (lf 15772459235) (lf 15772459235)) (lf 3375413))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 4094042157) (lf 9298167911833444024360) (lf 4094042157) (lf 4094042157)) (node (lf 13490512069) (lf 882782498147827724) (lf 13490512069) (lf 13490512069)) (node (lf 1056817) (lf 1071964470836330564) (lf 1056817) (lf 1056817))) (node (node (lf 14429708439) (lf 878307492936286266) (lf 14429708439) (lf 14429708439)) (node (lf 1466515) (lf 76973800554508) (lf 1466515) (lf 1466515)) (node (lf 6376054855) (lf 8781532962685419290638) (lf 6376054855) (lf 6376054855)) (lf 16980598971)) (node (node (lf 18144022421519) (lf 123155906297886) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224227824150620029082) (lf 98417297195044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 738678305187987488) (lf 69825498701911) (lf 69825498701911)) (lf 141304359002337)) (node (node (lf 88255274378863047984037892) (lf 1008916277895102488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 130853897093200) (lf 12819226783) (lf 12819226783)) (node (lf 1099004218327990436) (lf 990882084149657636) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3326269))) (node (node (node (lf 1206988890263601156) (lf 13087604776) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 846773498580074636) (lf 8265006135112823734324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1794243) (lf 9445723834631716569100) (lf 1794243) (lf 1794243)) (node (lf 2056403) (lf 999920069864292432) (lf 2056403) (lf 2056403))) (node (node (lf 85231410240267290920763402) (lf 1008922877850550356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515699) (lf 1112492471583473678) (lf 1515699) (lf 1515699)) (node (lf 6510256153) (lf 6493974574551758274586) (lf 6510256153) (lf 6510256153)) (lf 139105067049149)) (node (node (lf 87421577519247) (lf 136350985551916) (lf 87421577519247) (lf 87421577519247)) (node (lf 33538661785629) (lf 135801497845808) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194654) (lf 8117414157129253093408) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3547567)) (node (node (lf 6912548903) (lf 8412471988117571960860) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744829) (lf 8117206980551277395980) (lf 141300197744829) (lf 141300197744829)) (node (lf 16711999689) (lf 882802289357127728) (lf 16711999689) (lf 16711999689)) (lf 3260743))) (node (node (node (lf 95668115988614) (lf 963877532842246168) (lf 95668115988614) (lf 95668115988614)) (node (lf 11745419407) (lf 1135030264822464608) (lf 11745419407) (lf 11745419407)) (node (lf 7449862223) (lf 8117288046444081840142) (lf 7449862223) (lf 7449862223)) (lf 7852433461)) (node (node (lf 33537051025421) (lf 1144039662764933220) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543157) (lf 891811142845382682) (lf 4362543157) (lf 4362543157)) (node (lf 14967070931) (lf 9445471640749164757018) (lf 14967070931) (lf 14967070931)) (lf 115457138711701987074490430)) (node (node (lf 53330676293657) (lf 139650460008506) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021021) (lf 103362079621180) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313297) (lf 999887084515360800) (lf 70925010313297) (lf 70925010313297)) (lf 3326235)) (node (node (lf 1333091880732508196) (lf 7084387479601361141788) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 9445602264933595480224) (lf 6493974566855176880140) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040943843) (lf 9445723854422925869104) (lf 16040943843) (lf 16040943843)) (lf 3178845))))) (node (node (node (node (node (lf 155655) (lf 3342685) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 1026930676673052700) (lf 11342766245) (lf 11342766245)) (node (lf 1614019) (lf 8117288045344570212364) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 882808886426894396) (lf 876645) (lf 876645))) (node (node (lf 1204243) (lf 1008892084880957468) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 9298194957620464107604) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 6936714440123032567822) (lf 13893165199) (lf 13893165199)) (lf 16980549861)) (node (node (lf 51131384602653) (lf 85772107743256) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543129) (lf 999897533902471194) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 8117360110635189665818) (lf 1810525) (lf 1810525)) (lf 141304358887615)) (node (node (lf 10625756967207516209176) (lf 139650862661696) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472877) (lf 1153057306910392380) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838113) (lf 8781650066171335786528) (lf 8657838113) (lf 8657838113)) (lf 3277089))) (node (node (node (lf 1105927) (lf 3441009) (lf 1105927) (lf 1105927)) (node (lf 12550774947) (lf 9297942726354516951070) (lf 12550774947) (lf 12550774947)) (node (lf 12027664488512300269574) (lf 8191147079233580695564) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1144045712696983758) (lf 9445723861019995635772) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 116560313385106) (lf 1026927928967725100) (lf 116560313385106) (lf 116560313385106)) (node (lf 864788446912544936) (lf 1112479277309526028) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7852433477) (lf 7231970431693979353102) (lf 7852433477) (lf 7852433477)) (lf 17249018041)) (node (node (lf 121506840682637) (lf 125354795368476) (lf 121506840682637) (lf 121506840682637)) (node (lf 11585104751533025091634) (lf 1112511164489383968) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 123709890928797) (lf 8781541976481743814682) (lf 123709890928797) (lf 123709890928797)) (lf 70927023611969)) (node (node (lf 1351843) (lf 138553498501216) (lf 1351843) (lf 1351843)) (node (lf 4228341791) (lf 135802974240838) (lf 4228341791) (lf 4228341791)) (node (lf 6778806341) (lf 7305793448880598712356) (lf 6778806341) (lf 6778806341)) (lf 3408183))) (node (node (node (lf 13490266265) (lf 3416479) (lf 13490266265) (lf 13490266265)) (node (lf 4094009357) (lf 9297996777246626889772) (lf 4094009357) (lf 4094009357)) (node (lf 876623) (lf 891789697402585100) (lf 876623) (lf 876623)) (node (lf 111830139851395718072385586) (lf 9445732872617296904260) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825475609) (lf 963877535526600768) (lf 3825475609) (lf 3825475609)) (node (lf 11363716799950966136882) (lf 1112511163147206668) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553951382) (lf 8781541969884674048014) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2072701)) (node (node (lf 52228882882575) (lf 95668786282536) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311931) (lf 846775148047990832) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 6936768493214165762080) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224751841)) (node (node (lf 99517413531813) (lf 8265105198911463276568) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356162593) (lf 1112511168515915868) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007367) (lf 8781641061171104284708) (lf 15504007367) (lf 15504007367)) (lf 3522881))) (node (node (node (lf 13691486349) (lf 13087801408) (lf 13691486349) (lf 13691486349)) (node (lf 61026049777679) (lf 1135017069743407162) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758931085) (lf 6051225688587089690638) (lf 13758931085) (lf 13758931085)) (node (lf 9224480056518695862450) (lf 1153052355081388112) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 102815008776339) (lf 1008923970718318603) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564851) (lf 135799216144398) (lf 1564851) (lf 1564851)) (node (lf 1549304248956272664) (lf 8191075029336124031002) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 1153060609606975708)) (node (node (lf 122606218043535) (lf 102266661453876) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714816837451367415836) (lf 1071955129416925232) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6510338141) (lf 882793493264105504) (lf 6510338141) (lf 6510338141)) (lf 3260685)) (node (node (lf 11342766215) (lf 7084324429206577840156) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728441) (lf 6051225687487578062860) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369576617) (lf 891809488611885104) (lf 15369576617) (lf 15369576617)) (lf 3260747)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 8265105201110486532124) (lf 11879653541) (lf 11879653541)) (node (lf 1613893) (lf 6493992581253686394892) (lf 1613893) (lf 1613893)) (node (lf 8389484589) (lf 9445615774628938547260) (lf 8389484589) (lf 8389484589))) (node (node (lf 10403111059) (lf 878296495940796446) (lf 10403111059) (lf 10403111059)) (node (lf 3288719405) (lf 9150593984532266614870) (lf 3288719405) (lf 3288719405)) (node (lf 1071978770998018190) (lf 8117306060842591354894) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16443547829)) (node (node (lf 103914654638235) (lf 125354526933016) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622761) (lf 846775146974248992) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 7231970438291049119770) (lf 68725987057693) (lf 68725987057693)) (lf 140203773386943)) (node (node (lf 123708011454623) (lf 15302459492) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905971869) (lf 1112497972765573188) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474209) (lf 7305703376888051138596) (lf 141302345474209) (lf 141302345474209)) (lf 3375401))) (node (node (node (lf 4764917767) (lf 3424627) (lf 4764917767) (lf 4764917767)) (node (lf 128655344124076) (lf 9372080983420424912926) (lf 128655344124076) (lf 128655344124076)) (node (lf 127008023044231) (lf 7305757406889440149516) (lf 127008023044231) (lf 127008023044231)) (node (lf 1144045712428351662) (lf 891820483728162884) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10268893331) (lf 963877534318641198) (lf 10268893331) (lf 10268893331)) (node (lf 434227) (lf 882803942651101196) (lf 434227) (lf 434227)) (node (lf 134705007206597) (lf 8191201123528620867598) (lf 134705007206597) (lf 134705007206597)) (lf 8389615707)) (node (node (lf 14832607389) (lf 92369580261406) (lf 14832607389) (lf 14832607389)) (node (lf 105016045559963) (lf 806241101328810020) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811344076) (lf 1153006175592775706) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 8658067553)) (node (node (lf 1859747) (lf 138555109113976) (lf 1859747) (lf 1859747)) (node (lf 12953575611) (lf 120952453726259) (lf 12953575611) (lf 12953575611)) (node (lf 15369789637) (lf 8781532974780047196196) (lf 15369789637) (lf 15369789637)) (lf 3359035))) (node (node (node (lf 109962438312070) (lf 3408255) (lf 109962438312070) (lf 109962438312070)) (node (lf 12684992677) (lf 9298113870836938735660) (lf 12684992677) (lf 12684992677)) (node (lf 1695949) (lf 9445624755439914237964) (lf 1695949) (lf 1695949)) (node (lf 2007251) (lf 1071965570347958342) (lf 2007251) (lf 2007251))) (node (node (lf 1319065) (lf 1116999922857476160) (lf 1319065) (lf 1319065)) (node (lf 12416622757) (lf 1153057303689166860) (lf 12416622757) (lf 12416622757)) (node (lf 6510272597) (lf 1071934784022380558) (lf 6510272597) (lf 6510272597)) (lf 8658067517)) (node (node (lf 105014166282395) (lf 98967589650476) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064438813) (lf 891809487940640816) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862871) (lf 8117360113933724549152) (lf 140202833862871) (lf 140202833862871)) (lf 1157564759124410592)) (node (node (lf 810742502202319010) (lf 6346391615862070296604) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 70922862567457) (lf 5903597691702104670220) (lf 70922862567457) (lf 70922862567457)) (node (lf 15503777959) (lf 7305757426680649449520) (lf 15503777959) (lf 15503777959)) (lf 3227973))) (node (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (node (lf 11879702671) (lf 9298276008120105762874) (lf 11879702671) (lf 11879702671)) (node (lf 5436465223) (lf 8117261024846317568014) (lf 5436465223) (lf 5436465223)) (lf 8121131093)) (node (node (lf 981886983952629915) (lf 1144031966183538774) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564823) (lf 1153057303823384590) (lf 1564823) (lf 1564823)) (node (lf 6376087579) (lf 6936714446720102334490) (lf 6376087579) (lf 6376087579)) (lf 1139548161054572732)) (node (node (lf 8191210140627843104918) (lf 123157382692916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187741) (lf 1153019922709741616) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338129) (lf 9445615759235775758368) (lf 6510338129) (lf 6510338129)) (lf 3211535)) (node (node (lf 11745419399) (lf 9150359765465805717532) (lf 11745419399) (lf 11745419399)) (node (lf 106115288670369) (lf 7305604284502109274124) (lf 106115288670369) (lf 106115288670369)) (node (lf 126459139653800) (lf 9445624775231123537968) (lf 126459139653800) (lf 126459139653800)) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 1384613) (lf 9150611967044938924060) (lf 1384613) (lf 1384613)) (node (lf 11953940565910645915652) (lf 8117306059743079727116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8389435437) (lf 8781541995173441486908) (lf 8389435437) (lf 8389435437))) (node (node (lf 12147990675) (lf 878307491728326696) (lf 12147990675) (lf 12147990675)) (node (lf 3288703017) (lf 9298276032309361573990) (lf 3288703017) (lf 3288703017)) (node (lf 14698602707) (lf 6936768483318561112078) (lf 14698602707) (lf 14698602707)) (lf 974951)) (node (node (lf 14832345243) (lf 95667980976156) (lf 14832345243) (lf 14832345243)) (node (lf 12953526425) (lf 891811143248035872) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 9445579727140221845530) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2105473)) (node (node (lf 864779649745649816) (lf 126458065109076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298023808194401632412) (lf 135802840023108) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140752589652128) (lf 8781442902787499622436) (lf 140752589652128) (lf 140752589652128)) (lf 3359023))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 9297996775047603634216) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 8781496932788888633356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909361) (lf 9445624786226239815748) (lf 909361) (lf 909361))) (node (node (lf 10671546515) (lf 1116999922052169780) (lf 10671546515) (lf 10671546515)) (node (lf 1482931) (lf 1112497969007476748) (lf 1482931) (lf 1482931)) (node (lf 1098999269653364932) (lf 882783597659455502) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17114833147)) (node (node (lf 18144022454287) (lf 105563719991326) (lf 18144022454287) (lf 18144022454287)) (node (lf 138001394393243) (lf 1112496871106445348) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298154428528259072156) (lf 6936714450018637217824) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926620958785)) (node (node (lf 55528894308389) (lf 8264843990133075312664) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 122057803939920) (lf 12819325103) (lf 12819325103)) (node (lf 16443547813) (lf 8191246171619522560036) (lf 16443547813) (lf 16443547813)) (lf 3178813))) (node (node (node (lf 221195) (lf 13087506460) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 9298276001523035996206) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695939) (lf 1152998479011381260) (lf 1695939) (lf 1695939)) (node (lf 2023635) (lf 9445723866517553774662) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 125357748936804) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 806241099852414990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510272537) (lf 8781650056275731136526) (lf 6510272537) (lf 6510272537)) (lf 114852675792889672658288700)) (node (node (lf 105014166282383) (lf 116559775957036) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977629) (lf 96762392371248) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 7231970441589584003104) (lf 140202699579551) (lf 140202699579551)) (lf 1157563659344150720)) (node (node (lf 1026919682631073957) (lf 9297870667660967264284) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 96718788228421268019740704) (lf 7231763265011608305676) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16711999717) (lf 8781496952580097933360) (lf 16711999717) (lf 16711999717)) (lf 3162439))) (node (node (node (lf 9961593105864873598986) (lf 16913031292) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 105015240155279) (lf 1008923977697722454) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989319) (lf 6493974567954688507918) (lf 6375989319) (lf 6375989319)) (lf 8389566517)) (node (node (lf 18143888236557) (lf 1144037463741677664) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023575) (lf 846775146571595802) (lf 2023575) (lf 2023575)) (node (lf 14832853203) (lf 8117306067439661121562) (lf 14832853203) (lf 14832853203)) (lf 115457138711704186634747998)) (node (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 1112496872717058108) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321745) (lf 8781541979780278698016) (lf 6510321745) (lf 6510321745)) (lf 3162395)) (node (node (lf 1384489) (lf 9297942725255005323292) (lf 1384489) (lf 1384489)) (node (lf 7121298999747529801888) (lf 8781343810401557757964) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 1153018270220681264) (lf 1925227) (lf 1925227)) (lf 3211609)))) (node (node (node (node (lf 106663500726406) (lf 3195245) (lf 106663500726406) (lf 106663500726406)) (node (lf 1515689) (lf 9298275991627431346204) (lf 1515689) (lf 1515689)) (node (lf 1026937276696404162) (lf 7231916387398939181068) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449927727) (lf 1071960072789819452) (lf 7449927727) (lf 7449927727))) (node (node (lf 14295670937) (lf 1135014319756378152) (lf 14295670937) (lf 14295670937)) (node (lf 106114751783085) (lf 806229005090111500) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820755) (lf 8117360104038119899150) (lf 6241820755) (lf 6241820755)) (lf 2023639)) (node (node (lf 10805813389) (lf 13423050780) (lf 10805813389) (lf 10805813389)) (node (lf 16711622809) (lf 135800424103968) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766869) (lf 8781532969282489057306) (lf 139103053766869) (lf 139103053766869)) (lf 70927023808609)) (node (node (lf 1008911880453062808) (lf 125358687682646) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4362592303) (lf 1112519962998456388) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 846766895268331556) (lf 15369789603) (lf 15369789603)) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3473785) (lf 13355901063) (lf 13355901063)) (node (lf 3288702989) (lf 6862999537914772619308) (lf 3288702989) (lf 3288702989)) (node (lf 1646791) (lf 8117450174931155845132) (lf 1646791) (lf 1646791)) (node (lf 663601) (lf 1153029265336959044) (lf 663601) (lf 663601))) (node (node (lf 14429642887) (lf 1008913531397734458) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 135799081926668) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 9445615749340171108366) (lf 5839052823) (lf 5839052823)) (lf 17114816699)) (node (node (lf 34636831121423) (lf 125354929586206) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548349) (lf 90167940087844) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 8117306070738196004896) (lf 53332690001951) (lf 53332690001951)) (lf 141304359002305)) (node (node (lf 88255274414894044026257412) (lf 1117002668952191000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 130849870561360) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 999889283538616356) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 1206988891270258698) (lf 13087637548) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1433647) (lf 9298167918430513791028) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 8781650055176219508748) (lf 1925315) (lf 1925315)) (node (lf 2056371) (lf 1071977664975962192) (lf 2056371) (lf 2056371))) (node (node (lf 85232590831888008332066826) (lf 1026937276360065108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564857) (lf 1112496869630050318) (lf 1564857) (lf 1564857)) (node (lf 8120868889) (lf 6936696432321592819738) (lf 8120868889) (lf 8120868889)) (lf 141304224719069)) (node (node (lf 122606218076311) (lf 138550008840236) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570810909) (lf 990890336124108848) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161129118) (lf 8191201133424225517600) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3383707)) (node (node (lf 6912598055) (lf 9297915703657241051164) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 8190993956846249820172) (lf 106115691323553) (lf 106115691323553)) (node (lf 16711999657) (lf 8117450194722365145136) (lf 16711999657) (lf 16711999657)) (lf 3342663))) (node (node (node (lf 113260302033030) (lf 1008913529116033048) (lf 113260302033030) (lf 113260302033030)) (node (lf 16040452263) (lf 8265105231896812109908) (lf 16040452263) (lf 16040452263)) (node (lf 6375989263) (lf 8191075022739054264334) (lf 6375989263) (lf 6375989263)) (lf 16980582645)) (node (node (lf 51129237069837) (lf 1135033563021803622) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825639465) (lf 98416626106394) (lf 3825639465) (lf 3825639465)) (node (lf 16846151899) (lf 6936768489915630878746) (lf 16846151899) (lf 16846151899)) (lf 141304358985967)) (node (node (lf 10625612834976808796184) (lf 116561118134336) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557138605) (lf 135802303152188) (lf 106115557138605) (lf 106115557138605)) (node (lf 53332555735073) (lf 1071944679627030560) (lf 53332555735073) (lf 53332555735073)) (lf 3440927)) (node (node (lf 1333096278779019300) (lf 8412553052910864777244) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 9445602264933327044768) (lf 6936696424625011425292) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846282987) (lf 8781650074967428808752) (lf 16846282987) (lf 16846282987)) (lf 3195229))))))
set_option maxRecDepth 524288 in
private def p33423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206a808d007050a403e300822ea01b0b3c0e7500b842640260698048a00f097414290058c023d0a416c82d0c8d1ede22484450f6d400e3828f80a003044c04580a89fff00540e84ffd86463f0e14286011f851e0640a87809ff703e45f847b786ca038474287b69eff0c8c7bf4fc988d21b1c7e44ff98892017a7fbc40708823c727fac4ab1fba199a7bfc2851efd3fce23b846f18a63d746be4ff1893a3fbe2bd85149fdb14547f5cf830fd93fa60b18f5a9fcf101c2328f769f9b11947e64fe589463bc27f1c2ef07ed3f362038fcd0a5d3f862588421880e10827e6c4af09523f32777c69f1ddd3f7e0d381d29fbb103430184629fb718147eb4fd9835e007a7ebc6030ccd3f563bb88410f053f4e01880809fa30a147c04f0f89ea3c3a7e7c03100991e263df87889f9b3f2c2314eed8d3e3bb27e5c5ff0bfa199a7e4c12d0a693f1e36a8e4a9f8b0f2c0c14fc3846600540424fc19f7e393c23e8e4c9f7f11cc2388e589f7b04b47c64fbb8036118a7dcc0c3014903be28080ee9f6f06bc1194f418b1a3d027dac70f0abd196e326865b0ddd3ece382862c9f6319fc3774faf8b163afe2328ebe9f5b10343334fab8c023ea61288ec49f4f069c1154fa58226022c0514fa3834e073a7d0c10d1f32019a7cfc31707ed3e762b585169f37034c17c4f9988a603b27cbc0cf00953e562368f7a9f2735c407c8d229eeb069c7ba4f918a0203ca3dcc8250f711dae3df876a9ebb11247ae4f8f850a1804119801501013e36128806c9f171bfc3164787904a1e1a7c4c3231f0f18047c2c2331e8a08ba7c1c8430ffd3e06300862c9eff1804119801d08c53df608085770a2d3dee14280829ef33aac28b4f778c02118a7bac251039d3dce01880849edf13d43828f6e9ee313d47b7c5890abd3db61428f6b8c023b127b4c1070a2d3d9e20384670b7210727b2c08b0de13d8e018807e9ec30d941918f5f8c0208ca7aec10300bd3d6e0458f598a0203b27abc469024e019a7aac69f0d36158a7a9c453089e3d4634f869b0ab13d3e22a827d035608b27a6c1a7003d3d2e2e5862a9e9304a40cf4f4784f602023bdc8250ef53d160d3825c9e87069c1194f418e0a157a79fc6db0dc2199a795c0371e553cf622a844f0b96189a79dc24f1e73069c0e84f379046201279ac3e307e60be2799c4511e630af415d801e9e5f15dc2c28d829e5b172c795c43b08693ca614280849e4f0a140404f258aee32e2791c1590ab539ae7918f250ade15dc7354f259e4639842b38e649e4715c42c185791cb93c862048e7d05f210d421b81e30906007c24c84c69e3f087c069804e9e3b1194258841a9e37054c0ab82f89e3307742cc48239022208a2b0c46700d915762b084590ab93c5e05c84c69dab1a6c1dd8ed48e271a6c389437b86f61af43744f158d5a1a5438d86210df13c4e5fe80ff1a9d3c4617182df02e93c3e2c585348fd31fa42264f0d8806008c24884131e171f343f64f0980463c1e02e84911e0b1dac3df87f290970c4c05148299052212a40fc843103d3a5e34c8e968f871f0c1634f03820a341a194c2b101b20ca2780c2b106513bfe17182df02d53bf6426884a9df70b1c3e183d49df313bc0a280de9def3ba402e4ef58ede1f3642187cc9de73a143b04ef188063bae0118eeb00b53bbe05e8eed89261322775c4131dd31dac3df87d49dcf16b46cc4ee585e605aa771c7db106a1dc23d0c83d0f411ebe42687ae9dc305c41634edf87660ffa1dfc3bf0c553b7604f8530858f0abc1634829909a20da3cac8290f293b6e3e2883b907a20ea76cc6b70dd120e63ca8829107d05c63cf883882db05b417781709daf06043b1882b90861e123e3c68b0dd51d763ae87c6903b20a440e475f8ebe20ac32347c38f861e7e423879e9dab1afc38947a58ebe1e9416d4793907a1e4a40bc84d102d3b4e32f82f89da3173417c4ecf81820be2766c2b90d361afc33342d7856e0b5a765c6b1064f0ac41934ec9902e21343c74ec78d6e1c42762c1a704593b0e0d281f48de313ec07646ed8de2192c3764ec18d3e02d424984c69d1b1a243774401873e0f5c16d8e8d0f810ff620082df07f93afe09184b10a613af60a88ebb811603b275cc745076a1c4a75bc11f00cd3ad604e80669d670fc41f082f8904320843e7c8350f9d2736234812d00cd1fde3e688430fed10d620484349397119c03449c78c96197425b49c584ae01a24e1c9c3138a272c26789cc938727044e384d11385270626a84db13813ac603f8081009a012c05e83bd063639f2757c2710c551d6e02e87650eb61f3c20a4ead8ece3aae41288029d53100c2d684149d4f100c2d6802508293a9624a86669d47033c0514ea1804a100c20a81bf1d3f1f4c3c6c8110f193a7627e8666865f0cbc0a780ea9d37099403a4e998a02118a3c5c0210f160176029805c9d2f19fc354407580aa01d274ac26f01013a4e00a8e91843a0132747c84710591f5e42087d69d1b21343d24e8b805a01d2744c21700993a1e3b0876d90821db2742c8410eed3a0e3bc88430edd1e2e0de8765106a1e2a740c093003d39fe244862e9cfb1a740f482f89cf70eec35f833c9cf3123404241c18382007a73bc467083905ee1d0817b07ad39d634d86251ce707c42ea4e71816a131a105c21b04160be2737c2fd06820f522ccc5990b85) (ReplayFast.packedGroup 6 0x1056201841486570ac419546938d261a8a37dc6950df51be634a86fc8def1a5437b442d8d2a1be2215c4050859037602b80dc81c7015c07140e180ae0382212c405084910a6202842a8587101421440df80ae037a03bc05500ed0abe15782c2858b0abc16242c9855e0b22038c05500e101e602a807880e701540394427880a109a417c39d1cdd016e029805a80bf014c02f406180a60182416c10b205920464088c32902b12347e8481188de3efa3f1c4851e591f262448f6e8f6b1f243da47bf907a1f8a3d3c83d0f4d1ef63df87bc8efb1efc3be47758f7e1dd23d5c8430f5513ce40a84f29013211c41647fb908e21123d8c8470f611e5e42687968f7720443dd47f9906a1fe23edc8350fb51ea642087a88023210400847e790822022323c8330c8d1f9641886468fc720bc32344f38ff613ca226c7e708991f863f2844c8f571f8c22647a98fc2113216dc7ab05b51e9e3d482da8eb31e9c16d40118eb20042745c47b00aa3a2a78ac3ad1e293c5e24c8f169d8f1a6c7634eb98d363ae221cc409087110c620484308e2b1a6c38a47118d361c4224dc40b0935106e203841a8d531a643544e738d3a39ca2eac69d0ba910de20484368867102421945a3881a168a20fc407083d1076203841c9ce31a7c73844c58d3e1312266c69f0999131e34f84c689971a7c2654449891a112273bc4071ced41d6137814d0106116c7624825807a121c74a480f904a203a839c019044e03c2838c2491d8941be17c80d120db0b3c051506b84920742834c21103a139ee27c8e7aa0cf052c17c50658676199a82ac0cf205208641048f1b20aa065a831c4bd089a109c3f188430fb1418622784590a61417e13982f8a0b308d482c505d8b5e16d4333505b8492416613781a704563b1422d8605067a020a791c4b9097a387424584f50b163c8a82bc48d1e8d415678d83df05420be401c807ca0a70fd410e84410556014402680d504da3fe2826c1232093033c0cf4fc7819e3f1a823c3ef1ff140ee11a85a51e711d6e01182450b5a1d6a812c6bd04613fe60198ff89ffb0f7c13c82aa9ff300d417c49b78246033c4db4fc79f8e02927f9c2db0f5220f43cc82689f93122427a858b0ab53f1e00980489d933b240fd4fc1834e3e3a78ec4071e393e5608886f09f2708740284f8f8c0209c41164f7f888a3a3e36a851680f701ec31f846d1c2211e470f863d1c4211dc8238e1c97ff0b6c3238e8f0f4d01ee5ff863f186611b403d8f9308ee2e947bf814d1f1d3e4e7ca814d1f251d8e10a82f8889300ec143808080f72ffc31f8c3308da11243b184771f2a3e4c7e9815d02c211dc5dc8bb7050e01ec8274f93976e11b47c7c7b71f1d357634386ee90070fdc18687ff862e028a3bbc30f01451d8e31f8763186608f42228e4d1ae2392c2b683cb020e145c40288030ffe204441288430f761d9c3c283691ff20afc3bb8c469213057417c47779ae20f2c0c18187026a030c7d287768ec73f1c23b86d51cb911265ff863f18663dfc2248d5d139a11dc6be83cb026a08f41468c531fe6040c3b487631022210c3dd878506ca3f141918565200e257c4a983b3121111267bf8bff0c7e30cc6ae8611139a1b1c09a8285089135767bf8bff0c7e08f44e68d5c9eff11b45ff863f1ef630ca73dc4f70ccd1ede73d8fd08eef35c41e5846d1f26348c09d8ffd0f6d112623b8d7d17722edc11e828d08da110c6298ff302061d843b1884110861ddc3c28fc50aca112469584fb1f9a38ec7aec0230eb51126224844501c20c8c803900e9abb35c47268135188e3d74081876310861e1466fc5731f8930ce7e0847708f2398a5ffcbff08da05647b14bff97fe30cc2378cdf1efe040c0838d5d139a41227bfcbff186611bc23c903b1f923dfc2368fd09eff11bc23c903b19be0f2c14683fd1efe1bb44c24f7f8e1608f466f83cb051a0ff423684f51ef604d40b1833d1efe11a48124fc997fe30cc7e4846d08de11e47e8903a9f9311bc36a904909ea11e481d823d19be0f2c14683fd08da1c2c7bd81630aaa0cf47e4902497ff11b48238bfe9e6f3cdc30c504b826624525ffd04b17fe4132828c21f05f12ffe5ff847902ce05a45de8bc108da00c47e9827d209f0be410f90089ff7413c0818ffaa09f301407e8ce2921324544a9895b0a560fdc18b895709ba24223d6c2db0f921eb2826c46d1ec53ec63a98fb10ea9412e236846f208e2ffa824c63d1cc1411e3828fd08ef3210c3bc504584a23db2821d0430202041c67150439af603e46944fb78c063eda820c187105720ac3ff503f8bea17cc2cd85d4a07b1a943ab4f7f847a18f42368f7f1a5d40ee31e8e669abb18f462b4cdf8c7a3602619c63d0c7e39425ffc6370c7e393a5f5ccdf17fe2fac07d8c3299bf337c07b81051a25337e6ae80ff19bd40e64218762a06f0f4c4c150359c121b347075033857239ea818c803104a1f42817c4dd0a3140b60a68f64a0570a0417c502980620122813c707051218b27fac5350a621af43448ff4a0370ecc80d8172a04b401c4a9433d85720ee419e5021a042040c07c810717e5408e1428e78a0434084084810117c9408660380fd19c9407e2c08516a03b0ae419e4f7f9efe1eda80dc2e307ed132634f84c89eb703fc7ad8d10a033033c0cc501784a240560d38230a0271a9c3aa481b907a)) (q (ReplayFast.packedGroup 6 0x172c21f85ee9f6b18dc2408dd11cde32aa2b5c0ff00bd001610a8e1b000a3f047da856b16f62dfc02f80f501fe033c688814f0296022c02e80230042381c6cf8441042e41bc01a804ea0a709c41554fb5800a15ac09a82151c361d8484e9086800b15ac10a8e1b1c3e18dc6e890530ec200146559059029a344407f90ab00c1001670f90530ec218dc6e886331c420fd42b582151c362dec5bf800501ea03fc6888151029e052c045820b019e012402880a501463fe422089c71d1a0c4c38a8750800b001410e8fb4a0a718dc6e885f90ad608548298e1aa10f32ac0ac814d1c3a344427590b2a0a7014c844908701fe34422b5d0530ad642562468f628ad7414c10a8e1b216a2dec5bf856b019e017c07a80ff1a223aec04584610a06141405280a30d22199c02e80211b3e41fe0d4907e9eb70fd40cb456b9956414c10a8e1b16f62dfc3b087670eda3aac860844b0c12425407a80ff1eb6344470e8ebb01161174281850501d60ce406780a50146127434885130cce15942b581af0336388400f83f31ff1425630485f70896145c2b38e1d091242546e8863d1c421c14316862704be172c7458e10a12b09c410e909b212943060298761042a386c82990c31c2243043d484031c0e00dc3f150c380a6085470d8761080a1ea4860c4e909da344485fc10b1d75414e70f86371ba218cc71083f5216a414c10e80cf032e014407a844100c2429e0118e06a0a7387c10a8e1b0eca1f3c31b8dd10c6638845bd8b7f20a6429a85ec6a10186139285dc4a3082d42e61fa90b7843a0aaa85ac235048a08fc7e08d9f1ba2387c3198e2107ea3e2610882ac9e8f053468881350ec23a1407082851e8e3e2282cc23f20b23742859c2151c3603fc02c80531d0a411c07085f90646387c1428f5f091a3e1c00a8f46a16318c42ae90af8b7e42b625c842aa15700846cf8031205941661228d9f10864162854c0f51eb5429e7038023214b128c209508f8d9a423c2c68e20a143069400f4005819e04d40298b7b16fe01840008003000a00846cf820f0092004c05d8035214234440a7810b20dd428627680df0ef61dcc22680790bee097c838509d826a085470d805916f62dfc3b087670eda3a1475580cf213a01dc039825f004e00b470886011f0e102424283232142344407f90a389da0382850c10b011603a419d80a50146007c2318691035e11ac84fc4ad0ccd42760678e1b16f62dfc84e80f501fe34440a8814f0296082c0248ff904e20fbc84d8591033d427609a80cf1d0a014c5bd8b7f2112112c138909d1a22053c0a5810b0116082c052909b093a38843668518a13b09c407083231ebe0054845509b87ea0aaa3dac7b510a53f0611f8fc11ba142662258516a12f042c83b50958af238822ddc5b30b76199a849c50110694246220841ea11f1b1c3668e2107ea42363828752a11304d48238d11210f2dec5bf8151029e052c70e820b09d61ea420184051c0e3844840c037087a0132823ce8509da411c06f50498f4e2142823c00f0f5140b60678f29841e0122791cebb1a211ede024844387be411a10acb7b16fe048c3db844308da3ca47918dd10c7a08fc31b8e211c3e163c8168cab02b2054c03d803d0b961f8c21c8e07098e125c25585310a663d743ad84551e7a1cec2d28d9f0c5617b414382151e3540b62c7846d16f62dfc23d847f1c2238742e584f50e0a156479e862709823c3c36f8fca9e473ca43db846d1e4632ac0ac8e1d08fa11dc70f8e11007a3d1a80cc0cf00913c8e3db847f1c3a162c7918f298f6e11b480c8dd10c7a18dc7108e1f0f92387423f84771956384401e8f28a0331edc0918e6f195611fc70e858b20313f862328fe0a023008c20947b796f62dfc84087b70b1e063c71086330c7a387c6e890111956055c0a9827b04160aaa808c7b70b1e388431e8dd10b163874840818f031a04d480887710fb60874028843f2059404610e82ab00a2097c21f8079005a38423dbc7b7210e4204791c12320911ede840812300b22dec3b0876d2112387c8468cab091a053479187b720213c8e3b0876d2112387c8468cab091a1f5c13d8f230101423609a807700e6097c0168e110c023d2e2428f4aa0932dec5bf904903160f7c1f78ff92117087402450898c6618dc7108dd107ea2dec5bf821d033e0aac05880d5077a09ac17c508182462dec5bf90190b1e3884319863d1c3e374410e8ffd211203540ca80cd210142260cb90470091421e6e8823f00ba42160118ff71c0d3f0611a82451f82367a841c0c901a20be2840c2f904ea0aaa83fc5b10b8a168a83ec27b20f712340414f23804e00f47088f23084d41e6243803d010941de04580a4a0eb17340fa502d9c22409e0168ff5897a109a7f2c2651d1520c60a288311fa3001c0394fbf9eca34427dac23505593e2e2e584349edf00f43f14f41805a109a796c487007a01fa78cc5a50b5a381c21f8ef988ca1072778c03708123d32775c44b0bf2038c70f83231d6312347e14e6f88da020c03f827b007a387c23c8e1098670ae47fa49c180623ac2426c0531dd5211e0298fe4908b014c7784843849241d23adc4030eb521062469026907b17fc7c5483589123d02419c4891f6920c602b8ef88dfb1a5c78c46a389c227022ccc6970b31170e34b85c28827100c20944178806105a208c4030821) (ReplayFast.packedGroup 6 0xcec0d3801f1ff2034c10982cf1fbe029c25685baa26313b409b877b01bd44be61880051ab63c6470d81052222381c88e802d08f6449402d8d110ec21db403990f1026a3874280808b1d7644bc0795111880a4442897cb7b16fe028419c912f013a012c8988ff8a25f0ce4203808b16f62dfc20f85b5225e44cc89ac0d31ff144ce05382d72263087c028512f81162dec5bf801f1e3e0b5c19c80a7019644b60d582f8814316e410b841f013a0284895c04b224700540e9511d880a30c40028d5b1e32386c08284412222381a842c7050b2d3efe0a085731e4743c40c087870ee53c667918e11081242140028d5b18622dec5bf911d0046448c00480271f7e03d407b8d1109f6022c75d80f1003e0ee488d8d9f048a3c6402e87690eca1e343e781bf082e0afc24e80a8a237012c0d280d322513efe8918027004600146ad805b0ec21d9c3b687871f16387c2408fbf00ee097c1328dd1043a013c061817f078a0a9c124875b1b3d3efe0028d5b026e446c7df5077822e41da891d12301ea00146ad80f71a2213ec75d808b01e20ee42048b7b16fe1d6c6cf8037042e3c7c00f804f034a44a606582f8a247008c02d87650f9e1d843b6875b082a367c2d28037042e3e2c70f8481224601d2893c04105f143c623f90f0a23b421478e8e06a1e305040394f23a10a30c478e8e0700463c8c3b790390f9a43c2791d11d005a11ec7915125805a11ec09b80f7224301cc743805aa23b30c4890911d1c0d448e1328dd120d7069c835511d800a356c23d802d01ea4472890cf1d210b42146184fbf800a356c09a81371f7d4476011911ca10b421421f8e10a23f441402d508588f600b48428f230ede40e43e684411c0e008c878c75b082a01746cf85a5046a08fc6e881a720d13c8e0028d5b21e201cc09a81371e454216016847b000a356c07a9085223b016c3b0876d223a01ca74cc6011d31447609b911b822e344288cc22d046207941db828a9f1712147c55117846e017288ac1af0b4543be34290eea227440c745511189462132887c0a30d220292886c15909163d8a885c48d08923c6c7b1510980623c9e2468f26a20f06ac00f51059dd21052881c76f20720172880c0a3014a1a4416b50ff8586097c2df862aa1fb1f6c40050fb811643ca87cc76b0fd143de1428232a1eb1eac40550f38a0a0cec07850f189ea13ec70e8d1121cb11fc87250ef86261aa2876c2c31dc63a2a875c08b1e9943a627c84fb2039439e2818666a1cb051403950e39d0e3a2a0c4c0310312055c0a990e18416012286fc0cf218543763b7903900bd436e3b080608e2b0eec35f8714903b207416d50d980fe00e417c40e389da038a86bc4eb0a2942d627590b4a1ab1dac02d50d3882642963eb87ca9e8f1f5c1614f3d876e4072737c5470fbb203c3ee42158f9e4292002c21508da39bc0028c311e8e0854240847b08fe387c7088e1d20b23744033863d1c421c1479e50cf84ae0192844c217009139be6558e6f2112056470f8e1d050a11dc040803d1c2139be7378214a18710f401b804a9cdf39bc796807b1ba1421e41a8705210d15663828558842b08548618cab029a433c2fb85f91c3e12341428081002a08cc868d0331029433e8678e1b000a30c48618cab1e8e3f047038403042a056470e814d1a2213bc02b87e10f9e01941288d9f217700942d690baa19f00147ab8c30867b1b0c19e50cd85f2432605b80bb003d430e0028c311e8e3f047038065046a09446cf80250b5a10543e990c30f1a0024013802d037a38440fb843f0099430e10a813521531f2c7bdc76d00e51dee3bd877300e5085610a90c9089e42a47bd8caaa153432422990c3080642a40028c3100aa3d1c75d8d1109da43341288d9f004a16b486787a9019e06642b284a3082e1f4475586090a25433e3e590baa19b3d1c00280651861432e009804aa193001475b8c30a18f09347c750c58b9610c2861c0051862381c7a38fc09d33122474c50c184be01d285ac5670a2942ce20d804b21573b042194e83a02e3b1412f832300ea3a0c07150a9800a30c47ab8e1a9f6b029434781cd0fc70c4416b4215800a30c470f86371ba23ed470f86371ba218cc71083f50fc632ac0028c311e5a384410a8e1b1e8e3f04854819d032e381c2b2858d0186387425184bd0a2a138c3fc8800a15313b42758d111fd2387210ac2151c3d1f8e70f8005186218dc6e88fb5000a30c431b8dd10c6638841fa87e300aa17e47a38fc1033a381c2b2858d0806387427584a30f52429e3fe8514a13b127420d509b9ff20122847c25100c93ed61268fb4a0b309340324fc188ce019a4e5c24d13953ed607a80649e8f001408f8c308fc7386c10ac637000a30c40938dd10c6638842c783f50339001602c82151c360014222846d1f6a422470f8fc120b232ac0ac814d1c3a344423b80ff1c2200f47a380610fc6429a82cd0891c3e3f0409a8447088a11ec23f8e111c3a054468880ff00be1d8482c876d1d0a374406f863d000e388403887050b96097c73f508988fa120470e815919553ed6002846d042a386c7da8e1f1f824224847847f00be42a470e5089800a11b410a8e1b2112423e7b18caaa1133ed470f846d088e11ec23f8e111c3a422482c8dd0a11318f47108705106a172c843c4610c4d41663b488231f82423c30c85a5043a))) (q (q (ReplayFast.packedGroup 6 0x118c2fb85ff208e120470f4fef800a356c09b802d08f601cc3b78f8308823c7420d8e1b093a13b47f751639ec60ef47e95161891605a47b1515f8a8e12e4219515d84ca01da8add073003d45668ac84129383121c01b8435138210ca74dc4811d35456681890d6a2af0c0c34946bf8a6a14c434486b90ccd0eee35f83bb0e21454e1dc80f0a16700c421e8487216544fe0a0856d1e4544f6755844ca20b435c878905f8eea201a618c60508c50616267842682c316e40e940a1849a01a203dc0051ab62dec5bf8c31014232ac018807b0812121c0c280f501ee04146888e1b0116007c378816302ba058489e8433086a131c0f684ab05f2034c0524185814232ac03d8487186206140108031000a356c5bd8b7f227e386c02d87670f0e3aac82f8e07227a10cc8a98f1f220a021481584c322ab387425190d6a2a7417c7038c31227e386c0c28021000a356c02d87671d56451668884ed2267128c7f7505f814232ac03d848722663744018843d20bd44fe03d8c31030a00843f18e0700b61d943e78ea8a27b10fc03d47e3887a3c7203dcc31030a06c40028d5b00f603d407b81051a22386c04587e3227944be018884d041644fa3f1c4b11fc20294054868f0fc501ee03d8e07030a1d6c6184eeb897a151a359c1691ee501ee618818500421acc8998dd100b61d9c3c387611c2210140508cab0062014c2038eeb0116007c8a28e1b0882441403d8085050a08a470f80f30bf213a43d44eeb9862061401080051ab61acc8998dd100b61d9c75587611d0a1da43c682371c2210140508cab00a634447fb8e1b026613b42bd8515093a110420f85a500f644bc3d480df026a3baa84ec1351d751ace7088c31213a381c35980a11956122c70e84591c22454c68881171d76057426584bd1245454e0508cab091638742368c31030a00840028d5b00b61d8474287d71f7e001c7fa509d814232ac2458e1d089e30c40c28021000a356c7fb8e1b00b61d9c7558441213a435a8a6c15d02c2082c8a3c2f9227f034c8145139817a132a899c0a119563a560188e94a20b0284655803116f62dfc0ae816122664144875c0c3009d1fde20987f709c541461069050a14f13b47df856d1d0a429a764c23f00bd06165bf8b7b014232ac6cf8185090e451c6e88ec90062417e7c5914c9fe311f43d44ec9887e06125bec0f709de04ec5bcc547101620343bc87db01be001c213484d80fe417c040475fa20a0182359d1111c3506166188d9f1fe2381c70880051ab60614273c10522210a26143828905f106166cf80a1195630c40028d5b1c36213407a80f71a2213ec75d808b02c638747088477026a30c47f88e07004610140508cab000a356c5bd8b7916fa2dfc76491471ba208fc7ae805d0b56169c3b087650ece1f9c3e787f90f0e104c2508573097a12742a58547014a1acc061875f030a139c41b83d307a21a4a764c0a1195600c422b8ec8909b367c6188ff11c0e008c02d87670f0e3844202884d093a386c0508cab21d613ec89f50eb9fe2381c6188e11080a2134011805b0eca1f3c20a87670f0e1d84742876b1c3602846558031000a356c5bd8b7f1a2243ac8a38dd100f6069c89c845d09ea007c70e80871f7d44e62d2821716fe2dec0508cab228e3f7c16a82cf034e37443eb8e85093a386c01891532272007c22a8087011240ac0428233026a0c8c06e502b84fa40aa8a9c49d1c3602846558031000a356c5bd8b7f08161034228845f0cce453c0428233026a0c8c35e80dd0a5e001c2b2842722a3134c0c0514f850a453631b8e1ea297059c0b482f8a273028465582170b4a10140188c3100a6118c2fb87a909de44e470e51478062422403f808101a6032c82fc3bd20bd43ae0508cab1862014c236848b091a387470f84ef0bf21fa27f8c0a1195600c420390eb1fee386c2208c31000a356c0828d11228e13b402f87671d563fc48a4c5b9083d126624c84c8a1af15b486b5147814232ac618823f20b637428a2c4fb096244fe08b808b1d760294061913ea287045c8a0c08b01e144fe0028d5b026a058c0c085731c3944f63ad8e06a2733d3427a801903a60b5404b8531227214da89dc08d0982126a89cc5890d721ba289bc5b91fc144ce0028d5b026a058c0c0856d1c3944be043800d01520afc0df511d8186060288dc1c5003d3ee60438fb89fab43cc3334fbf827613bc06f4f19807200ec17c490982c22422764cc310eb63d346cf45bb83ba3b2437e40a1986200146ad8f191c3604145bd8b7f01423844204843f0af600dc2dd80010006008c0108e071b3e012c0618fbf1c3a3f54688808b2266140400f80f302ca446a7eac4ed026e037c7ea81808b77028470880371e32386c0028d5b0af630c4082843f0812016c3b387870b76022c00f8f1f223a04d40c080c30095447670d80051ab615ec21f911d0b2638740a08a28a23b2dec5bf84830a0210cc21a80f3098607b419c82f88b771d9c75587870ec23a1478c8e1b000a356c2bd8c31020a344409984ed026e037c28a8181010e12747dc40a1986200146ad8f191c3604145bd8b7f08f600b488e91111c0e44bc00180211b3e44c468880a108a6141428185bb0839028661880051ab63c6470d81052222381c89780211b3e11ec016800322623444899808b223a028407851338116101c5bd8b7f0672) (ReplayFast.packedGroup 6 0x147e28f8533096618928f0c23f047208f46085157847e3eda7ecc67122ad3ede0118ef708253bd62308459160f1a7434d862695fb03f402f4a7f807e10d2312c19b0c4a270c28f84fb09f20fb48d083e307e6118422c874f0c561a6c13f8a7f23ce08c457e85a31cf60af415b80a295fb066c4e183f307c61d3c34d8afd039a2c1c17c808901452c1e15e80a295fb066c1f683f51eae0972547c08922012a162088a839dea3a2a53fc9c30e9e1a6c27b84f508ba3c5c26382eb017e29967ec8e7a9387118422c87430c4d189627b84f50c4a172c26246258336147c27d84f907da468434e86a30c4a177412f85bf07ea13d42e28e7b0b96270c5328ba515c62edc745847b005a12f43b887db08552996532856f0c7e2d8a532ca051452036453249c3960e2bfc57e84bd0ade29da351cf5f1f6e0aec73d46258c4a1d3a28fc19b08c2116428f86df0e921cfc31391e113861a8c53f84d709a62a1253fca8309ba2a3a351c4df0d46136453f51e788ba006400a80c103d547967fc804ea3c712f461351e18d3a13dc27a84c705d639ec2e884c4a0af1d8402e4fc389f213ec229845d08b20a1482b8fc3067a3d5c7c34fc3833646847e151df8c121ea28eec1350ab5476e7e880de842b08543b251d99d5a14528ebc4eb08e21eaa8eac4ed01f644ca8e9c073000246da8e8c76520721f3c3f68413092212742b285328a7300b416145338a66114c29c51cf8aee1242764c0f71d9146f681c876d237a016a8e6c0bb0162012a8e5c0f5014547260119172a38f10f44e051c5a06214623dec7bd100d470e20990310a29470606783df07d20fbc8808ff9011243828dfc0d3059a028a8dec00100e546ee22a8453066603c400c8230a373128c28951b78aee128c2488f0b082546d6011805aa367022c19980f0a36312347e951af8c961aa28d6c6b70a9e3ae20f5c01f1e6207ac17c51ab8d721aec23151a9875a10b28d3c43f006e3e2a8d2c40708ca118a7aec4031eb9468e30090709e031ad478051a1875e40728cfc03d090e02028cec6ad08593e762758f9ca33701540a284ef1ba201ca8ccc4f50912118a8cbc1a70b7241a28cac4891eed41f6010905b848a017282bc26f0c02123482b907d08c600540a6905a9cff1c1473f505b867a3d7a421c84320b5464e12b806c9ab704146ad90a68f471e543d15153a2a63aea8c8c4610a61463e3098414a31b04dc7bd518b8d263b6c1ea51898b1215628c3c12d00d946168598490a30712d484f51818a0245fe0898ebaa2fb3c148535173820a016a2acc4890ab1459e2268eab0a253af60858ebca27b1a642f650b5a16a13ac89e47818f0205228a7c3f5055943de7bd87eaa1671dd43f950a9826e01ca853c57f09213f56382855c96f311d45bc4e1b8fb61fba6adcf0500b534467f5851a995713b43d54b7988de11c42398d591c2e373c6548e1502b241f203dd10f0ccd001603d8fd519562de40028d5b08d2386c07d8d11011603d48b94fd580f62de407a80669d5310242cf859b003e10dc21a84831e2d3a7e2c485349c23173c17c4d9f890610d2655ce111b3e32aa70fc76d22b13876009804e9c0f14040b94d9f80f62de407a80051ab600c4033806508a2114c2348e1b01f63444045915a995732ac016847b1c3a367c7ea8e1f1c0e00948548ea89c3f2de403d80f51f81387603d8b7901ea423a6e8c7750fd12dfe347916696f7180487b4b7980f62dec5bf8e1f16f2019c032844f1ec63f4c8b18e1d229e374270ed12f053a02c48144b7980f600146ad812d0226386c6888e9f1c3a2de48538e0696f32de474f8e1f00f6119c859517b8d7a40725bcce9f1c3a384423b807b022634440028d5b027604b470d856d09da12f45bc4e9f96fe2dec70f916109163d8c0b3912f1ba2453c7e941bd9d3e06f28bcc4a3226640c42095155849a45528bac84d22df059c03f515584de01a40408455002a08b2618c4ff1861451627f84629c3f01ec0028d5b1c3e11a42338e1b1c0e45d43b78f8322aa45148ba876f0f9a01ec70f84671c0e11a470d845308a22dec5bf916f1a22022c75d80f10772057c8bc80d31ff20be4251801f22ee06946cf517996f62dfc05280a3093a45dc6cf82cf1ff2428417c5177804a16b420b5145a2ea1dbc7c1807b1c3e119c70384691c3600146ad8113228945d603d8e1f19563f548b78d110226022c8ac8e1122e7114401b801f08a641cc0325159805a45628b7c07b1c3e11a470d84ed19563f542338e07000a45bc6ad515988f601ca853c4a322b2000c8534fd5800a356c09b8d1100f6044c0028d5b026a050475d85011c39387e03d8cab1c3e381c7ea8d1122e3044c0334fd59faa386c27680051ab604dc8b7c4a3226645b63fe88011d0a1f3c06f800308253f564e6807a9c3f32ac03d8b7b16fe101c70f8e1d22de044c04589cd1c3613ac8b68e11006e10f400f8e770836167c34684ad1fa945be0028d5b1c3e38746558573028234440b684ef22da384421e87e30b2628a28b6c0051ab645ae2b9814108fe00b425e8547102645a63ba90f09f6b022c8008fb50ac1459e0e682d69c3f01ec6558e1f1a2245960898fc09fdf1c143134e1f800a356c09b840700aa01ec5bd8b7f1fde384401b843d09061f8c21a84331cee106c70d859b09821a3424e84ed0af6199c28a84ff0ffa)) (q (ReplayFast.packedGroup 6 0x49c7104b85863e1aa231cc4411d21049e1ad86391c1e049c6b18b87170a110410e8f93009a18d406a8e2d1ffa3fe261cc02d03090cf623a91ce827b008c8db4127824e30e409e8e27020a0cf43f6903924b6472402d8235047e383c0108dd9232e369219ec13d1c4e15fc853833d08ea11cc6ec8e19196504f609e8d171965386613d8e2c9a2f18d4716827b06b504f623a86391c1e161424887eb0eda1f5c3f18e19005a409c0398e2b026a04dc27a813d1a2d18e60938c390eb636941ad8635204238b219ec6391c5a124423791a71c31049e710833d024e11bc21f8e18824f049c4e68e26824f049c3f692b31f060cf48ea84411c1d475695391d51a2d049e2488d9f024e15dc713433d867a358c0028585131a27342cb52a782264a9a960c095003d4afe238856909214af624e8fb6a57711c495252b989d6145a7d6c40b1f594ade2349187025a022c27d9001014a14dc345831104a20b5a95ac63f00094ace19e8d62824f358c09392a6a563493c7454eaf8c023aba957c40509d611dc3d44ebd8a023af2956c7ef1b3d4aae3eb8ff4a3ef14542388eab23ed457e23f915ea55310f420d433d823e4a9a074c0e9067906f60de8414a54f001482c835aa54b15d42485235828211fc2b684eb24694a8e04580f2a54311d4853529f893a404294ec49309893fc62758ff0a53708dc0304f2382823c8a94cc18b23e118be1d486b5064e1ed421646298c5e116c3144171a51205c47ec51a3811603aa850c409008242827fac4771fe9408613891a297d740845f5529783be187c2cc529586161a4a949c0bd02e94a463d78ecaa51f0c14338873523150b1e3e087af0f8a1e841638643064d4a363358692a51719dc16352898ce20b12943c30d250b1a2c16b52838e920c6474b5281825249e293fcefd233949f635686faa1c305540ad90e0a4f73bf4216521f8046416c77491769de713b490f8ef300bd49e63718534a4ef1ad437d52759e0a017a939c3130d0a0b5a938c47b21fd49be1c685368f731ee43b3526d8f9e1f82935c409081647ba934c86f003d499e39d8e96a4cb05340868fa100ce004c227807ea4c70ef4025804d239a034c0f282f8a4c31c240ad855ea46b48d42a348138eea204a18dc31b05f1497e1c283fca4bb3d043f54eeb89d63baa92dc10500bd0b2e1658213039d492e098924aa4b348ec27151178042445a92bc2351ed91b963728666a4ab0b440eb525385f240ac196822aa36704548d952518a6a14c423186e50dba12ac7d6524f84be3eaa926c13108d2094c036524b84b601b2924c6010c61491e01b804ca3630ce4115427b84f646c2922c4b90871490e0618186a48311541184feb9fd6145a91fc45f003d48f625e899ca2ab09348aa523b8ff21fba91cc3b905f104f608b8eba805300a409e8072a17f033c02846f1811642fc28186f1221e12dc0525237806e10d291ac8130eea01ca919c4ed026e0382918c0f3003208aa7a4c3e91e911116092825900c9046e234811b00cd01c609b81830f0a1e0c3bc876d00ee01c4222800701bd48be047814b01d93a0e1288e82a45b094c915c12500c948a60838fc4a44f0b440e75225849e3b12911c03d1f153fa608a8fe8873304841f68398840b08140d281cea443022406580a6a43f03fc06f521d9d5a017a90dc48b00fd4866199822e9f77141419b8fba9e8311ec7a050ff805a1db43eb90ff00e94556034844f22a945a6813802d22d21f7a90bc4ed01f6037a90ac1070ada13ac74752138b061242908c4410839457e27587e70eda15b48788141004e457a7a0c7d70eda00b47a0807323bb12e48ee520f834e0ccc118520d847e0172905c413241340c428950d58a2e435440340918122126a8ecd1d900c1200640092078f9e1042902cef300b5480e8ec805ea24f1ab437b403f807e449a900c467083547fe07e8830a3fb006405351fb834e07528fccfdf04b947de3f88490a3eb03dc8da51f3807a121c21950c5890a43128f8c31707f547be05a84c89f773eec07851ed925224842688922a3d711bc6cfc58509212966053801903a5290e23d8f40948311d42484a3f848201824f3c12f01550d762648d9f098d0d6e31f863b1bb10d3e1ad835d069e29624f1ca3f0696278c1a089e6869728fc1a2834b148128fe4f28a3f06ae290a8f1d1e3184140f636f903ca3d304a41cb40af816602bc00f51e7824612c4054511f84a600127e1c02300b93d1623a80748177033c05d4f1184fe0a0c17c4bff825229ee371853294f316bc2e2911494cb048c29949bf84ba255205dc123017520c6742876d08fe20c20fcc1f917fd26f6011911e8d2302e400f40bb81763f0c1f6819e8a3f118422c869d0d3618c205dc4fb0a3e02ec4de8691067926f605d84f509f6147c7888461046200640d3869122011a8e12382451b15089e4ad895909aa257205dc4f509f6147c11380bb0dbe26f4299422788ba0ee411390c902e902ee27d84f508ba479c0ba82f7017602dc3518221003d26f64de86830ead26f627d84f508a611741f683e307ea019c0ba80bb016e3d1400f469189f613d422e83ed0dc60e641cb8533056e1a441dc817505ee02ec05b8a648ff71ab48ce86d70ff6213a4ddc9bb14f226f426a89be94f3136426b8a7a937729dc4dd84e114f1479e17883bd0d451896016847b00f1) (q (ReplayFast.packedGroup 6 0x18dc4e68dc11cbe398c7539031242902de0188251034e01a47a7844f08a2458c7b18fd3003e02dc4cf81e51392012246bc031081e498c32886631e62235c59e4fef82ba3f3e8848f338c6e3152797c3cb01f23f1426e817e951b015c5464a9381a641b2546c4ef21ea4c6a4e0c0012555243e0018e85242d05764e0935502ba237e31f91090feb18d46a941bd8b5a06f20f2c1e50426267a0aec0310c7e05740618635121e1fd44e680d301963cbc46f8a8d1b2e37fc6f68dfb004a12f425187f6951b123484a844912124d7a3fac0c3139a032c7978a8d1bfe37b46fd84bd0fe92a3624690950892402c9af490f8c6a18ec0ae863f0062122c01c8fd3121e2734069902b11bf103c33286510cc63cc45978b5f096e16f42d684a311bd243e2458fd30072034c4878b672055243e10b8fcf09163d8c8b0803108924d044878f3116de17647f74a818e0a16243aa49c986223dd24cfc2f904a23cca487c48b1fa63d8c01c916100624cc49b7936a82bb18fc0188049009607dc84485e10bce17a431d863526f227240ae844f091a01a46ff8d971bda08d475385ad037a1f2c00492aa82bb3d8c05e815d150216b44d5899f09b2243a540d3691b2a363c676857526ea4aea4e4c031009601242f485e72112132c9bd844f091a019c6ff8d971bda161425e85ad1526272454684df0b26149c540537ba2c63f4c828828516cd4de6018848b26e63cc45b78b671fdf117c7f75377811e007a9bac4bd0fd61f9c98d53738916458401c9050a6e320e4349536f81a6026c04a806708a207aa9b6c2b726d70aec0e948d78b7a16b446b536988de11c46f5536784b64d6a9b2c2bd056e029a9b1c57f1bf14d8600192169e673ccc034535fa2c605bc7b147f589461fdc271800125561fd2805c0312016044c7998066a6bb00948db535b825601929acc0cb011202924f3c0d3059a279a9aac9c10c7e30845fe9355181e4d5e75387cf0fde47aa9aac63f26720a1410b89c10c7e30842378bfd0062100c2c284910fd61fcc3f387890c7618d46158c29091a39e498f813526ae4d5422585f7196618b43828c26a6af085c16780d30d4e0c841e283e70306307407a80f90146022c5f45355955224245f492e72296309a9a9c11501e14d06998900b26814d4625e931aa69f02c417c5349834e4d229a6c0cb011203029a5c08108ae116c245801f046601f4073c0b701cd4d261279226a68f04ec7e25345849e3db24e0c03108123cc421f89c0a68724246ec5341a51e05ba99fc27d26613cbe2ba8f2ea67b18fc99dd1a7267318d46144e11887e3c7c7088434a66300c40b39330a01700c48058908a66f40ac83c500d8426403299ac019039d05661278158a6670b444f35331a0160be27e2c0f91f894bee24392faa65f18dc8848bc0a64f13b4993532d8b5a21c295bc705102949be800811308d213ec8c3926f256d4cae90a931900094ca62348fbca64f03ec28a5075835641d2992c7fd24294c860d393208ec7081c3b1532389f614da990c333049e08aa98fc5cd1d854c764118618a63704ec2778546a633094c98bc119237601b298ac08b02260292989c08b022a028a359c2f920561aca973c05725cd4a8e28092a28b6f16dc33353118d7e118a987c3b307ed039e1dc80e702dd498e0188f6324c63f4a986c11323454c2e083856d242a20ac7e253098206060a8a1c4fb22854c1e0188f30a60b040c0848d7aa6074a8c0995301804603fc97f916f9d5a018201cc03922dd4bfe27680ff0a2d4bf601d884ca5f71a7434f803d08714be66b081091b094bde24984b69dd301847748412a5eb09dc0ab807ca5e70fa41fa8126a5e30fbc10d82aca5df033c81452ed8d3a10e286bc10521ad4bae78592baa5d311c4973c4ef0f514b9627684eb1a5545d6245803122e9038609d80e0a5c70af415c80f0a5c302dc05880a28f7301843dc8360a5bf084c02452dd89f646ca96dc08b022a0b4405450e78a0a439a79ec2311e7a08b296cc1631bb14b5e23891b6a3f70064075415985a247ea041c48b02b2020a96ac01d039d4b4e2458084a5a31a3c16b50d99e364362967c69f017a0be289ec69d22794a3e0659028837b00940de46f182161bc2163c349058d3aa632a8ea8a33711fc8cd513181f644c25bec47716f9411e02b9046a2d30a6c9474ef381fe3bca1a7c47b22d10d2e1a7834aa59b11bc8534fb59f6a4b2a843c489210d05c61818170a46703ec91952618b1a4982946c7292519409e23d902695fb091c57e46a3847e1a8a05dc58f01754a661d99298a5130c0c944453988f614e293bc3a924ed483e127920e94f3180c53c4bff8b1e2ffa8cbc249232d3c061d48f00a1270544849518788d2461a925c46924954a1e1c19286a597119c21051158c06445283fc0b51dd917f62fe907e9e2f1a7c78b49b3806e3e5a4c3c9b1130e1cb44d952c987d20ab2424c79510913c2e7858414a58f10fc2ea90ef0bd94b1623a85831e193e560c68f94a5871fb4959c58514814a9e10b8050a3ab13ac2a34e91893a389a716c271243138ae23a91b69c4f033c84b43bf877e189a710c14f07be067270cc58b0a61383e23389c49bb3045c7b247b78246033c3db819e9b4b10f420e4d6389f6047429b432f821e0cba68bc24b065a09b41154cb38ae612f423b8546970f16fc856855a824f) (ReplayFast.packedGroup 6 0x472e1088f5d0b4a41aa8cfc5bf0a71463e21f9246a1a3008c815c4a302123ba280fc25505593e2e1248f88859f0b3c84d4f7b8946323a7b9c4a31f6d3b0e09a8f7a9baf4d246584a59890a172c7c585f314fe010435382f9140b09e43838628933f17d42f9859b0b79225624285cb1d5d223631a8c928f2307bc0f546b384920ab2253c6cd203d0c96011852f0a6a127407a8ee883c30b44989403987ba1c243aa402f805e267c01c81e1064a09140188f2724910c9601c899f005e0784192875b149244346ca4325864a1a8c1228d350d66363c31a84a68d671614011846f236e12446c987ed2072016c07b92dd19d90c963ad8635064a129e8d38d96864b1d6c69a93a31b1d09f601184152022169452c41e1a6e600bc4cf803903c208d4123827d090e00f47b682fb02b24d242ed85e708690bee31a8dd684fb00e40f08235005e267c011827d0b0a0bec24887ed0f9a463a17dd25725bd09f6017899f1eda1fd20f0c02f133e00e431a827d0062078213eca491bfe35442c291a726d23c220f0c039005e18d47ae85a51f6e128c4cf81e10b0a3c2431d846f04fa10240d38159003e022c17d828521a2401217dc0591c06375c6fd85890206281213ec99f1bda4adc6f741e1805e18d44cf81e11aa6469c6a541e1805e00e44cf802300ba40e43f6846f242618d46aa92b71aa5036e2928394805f00bc4cf8d910eb600e2017c99f0072036c01791091be9036e5ae8b59046a091c00282d1034e0564102900d0b4a494c4de80cb0112472a017c5f9133e2d745ac93731a9a00c401c802300a6100c02e8fb71eba1d843b3849d094e128c25085a50b4e1e1c6f88159000a040c06d8df3091600bc6f3843f086610d478f84c30b9e1aca017cd4d0bf2127406d8df30fae3a1423c802f24c5036e2b9938b1a0a022c08b8dd9014a04d488e402f842e05640028031005e122c10b81b100622d745ac8b5716b6069c7ef902b04fa0a040e882d5059e3eb49a082230d664d0c355934d1a0a202425c8791084e10940f081fd111a036c44a402f891635345ae8b5916ae2d6c7b9813502d2059c0b18d0509e220248a88427084a001c0f0802f0b7e0374761832505f20bec3ac502b834e467a78dc21f041a3c6c03e902b26f34d340abc4c50c9e124c9ac922102420b5a06ac03101aa443420492fb260e055a4cfc99f007218fc11f8f5d0b5a008c9068761047e44342018fb709464dcc59e8b411b7e36f441692ef26f24e324cfc039133e4e9a9d6c12f26b14eae8d38db2a66f04d499b539d8ae64d428a8c4cf22a1267e31f899f0b5a00c4793932e933f00e411f8f5d221218fc9ce899ea75300c4947902b26954e762d280390c7e008c90687690f76085c7ef85a502b2001415f939ca74f08fc7ae53a581ee060295cc56d257147e601880d522152926238856f1e11281610b843f009e2924502809b025e47e253dc12f14f54e8e2c2846f1e114cae24e932b0c31413e044904ea73b08fc08183cb27394e6623b92e6a71b37049c68cf4a40b03dc9029398a73f4e7c11653a1881a06a400f539f866609729cec61106d14e6e31b8e62a73303dc7df51dfa3be145a9cbc6870b794e56414842ca7271ecc193539190820be29c3c60504594e1618682f8a4131f34753516d85720aec7af4fcf9dea3d5205bc2cd015500e605b803922da44247e79265255a34128b6c0391f9e015c05b8f5722da3cb49049095270a13b49c3922d000a040436a86371b82128c9c7d1c51d4d45b601c8fcf1eae02dc09a9109270a13b4916800502021b54251916d0a31482601c92091f9d4e362fc938b88fa4b9a7e7c0b71f9e308a9c4c08d096d20ce2c584f510654e1e2018d911bea379c75392630f954e1672f86371be14e0e9168004a28b3f2c8a252df88e611bc6f65209823e423a05bc03925be442405b51618972158a05bd10d1eae18fc8a091610ad213ac31a8b6b094648b405b8dd71b2e1b549048ea6a703386c7fa522b84b648aa9bfc69f0d3615729bec1c70155020e1428082a6f741448418050a6f3087c88552df8c7e442499c50138b1a1c1479a9012a33f0a0413e801f01120be43b182cf1fbd3b1e36a81010a2d10e639f8ec682af1024243919f1e5a055c78d81eb03e23c5c21c40d581aa4b7a9bac3b107f14dce018936f819e42229b5d3191a094d7e20a8821904218629aac089003d4cc61e68d80a65f18dc6e0532b8d8e14ca98dc1351bb141062b69215020e4102974c7791f7d4ab631b8d2ca557006405152638bf211e43d447bd8f7a0da2924c6351b2d458631a8dfea28318d46fd506d9d4e1f3c95645d38ba610e2827c08b02dd402e0449252a0130e340554fef88aa3ea252cc49d14b13a7e27a8e9e9e73094479c4f63882218342894f4f907a199a4e4c5a50821235e089914083cb015c974415d8d4e2a0201cc03902ba4cbc5ae415d807218fc08d863516d5046e246869b0d3a0a149244039880605740f28c231a9a44246fa85f9016e364475387cb0fa23aac01c8df308fa4b9c682811b265637c201ccb590062122c01c8fd320564dcc80441e582ba3fbc88480b713923f4c46b827d087e3d3c31b8811133e37047278e631d4e15cc25e87cb03ca1f9c002931b263234b27a7d163006200e431b8bbd209d27264cf844f091601a412981e50009267e31b8d7e83cb))))) (q (q (q (ReplayFast.packedGroup 6 0x89467d53bf84e20aa29d9cf05239133ee0118009048a33ec9af938b048a08d407b8105276633dc9d38271277b18d46e3535f9a7a31d47158d3e99f74d7c9c592dd0a0e087412280f7276618d467d86b307d64eee31d8cfca6bf09140048d3d00124da410e86b307d64d7a7bdc26f1ef54ee6745861f0a71458609a9160a76f092c9d35385856e4e129dac2711ebd4ece12380051b7a4b7467a53b18e0a3e061388f80a75f0dbc05153a7a366118490c531f8eb634f201dc03b263d4e2e30989bca6e70fac15353698c6a350a9afc63b1a894bc69a48126a593043c0cb52c785720aec11952c5821203f469452ab84de0aa287cc5ad26bd210e57688428013002453fc21d25dd1c4e2fc90f8898f172c8628a7f0c4e0efc263865d0e25495623f87a88d6709c4359506984963e3a829c015009511362268eab0a3140ae108918e9faf00dc21b4f8b8b4a3d860d3824920d11ede2218f288c471a6c314455389d6144a1b9c245048e321a13ec2d10f6d0896108934880130894311800904fa091c1228235043a0dcc9648023000a38ac6d04373843a091c11a92c9024e0014962849d059d09f61128247001209f4093821115d909f6112824704222bb431d8004844b09f431180090046100c1b9855319a6370c73385ad1d4e17e42408509044a3982669c6350eb6372a2a9c37304fa188c0048059081e469c112846b19a604842a943739ec2008c311863b04fa0024207821d06e600141f480cf0242065c0cf80491f8e004c01a8033093a46fc051910f08260adc3e5876d1f16164425b815b0cae0be27c5c0cf043a0124013812107d2065c09a918f033e162c408807904be1ace12582a486e70cfc067918f0092004c00b803306e618cc3594f61804618ec13e800900b2103c10e80cf044a11ac0248553002a03d4090806120a600143b483c50d9e09c43dd8f609ef7092415447b7a556489a359d0d11cbd0d8e124823084fb084457686230012463c810827d19a618ec0d38249039e4bc47c482b707be033c3198bc1213509f6810821106c609f41ef86b286c718ec57680050d9e008c09180cf1f8e012424e801308261f4c3ea87bb0ed60d8c03080fd0c6634b2167c1231f8d09f60118ef70422463c01184150826169489e87b71786033c167827c8f6f008c02e84750ec23c243eb8565099e290c5d587b69e933af46944cd38046049c8158cd2842b08540304cd38046398472b8c6f80ba11d401687611e123edc3eb818498d743446474aef819e3e4a56dc24b25912b4e2d28f3a8c4708740678049002600543118235048a091c56d8ad315aa321c09091bf1a2e426a56dc015043a489c56e8adb0d83110c7c4462395de089431143738246028c15b80a50956443c88082e505be0c340cf81970b1614742918175091e450c23186c11fad0896067821d0092004c09180a3014a00cc00b918f044a0fa49648f4906e60aac0cb858b0a3a4d4c1de8174844b048c05180a522020c3497882ab033e414c112858b0a3a148c24784628c470164207846b15de08748c7800918d6154c0908cac8aa708740678049006a005c0098f93014a028c88784b7056e43bc32b8661092a47042de82ab033e065c2f692c70b22154c311846298d7033c0248027004631ac2098ea71ef531ae3e587d50fae1dac637806095df08740678049006600d4009918f0012008c5768c6b0246029424e84130fa61f543dd876b00c22bbc656c00518e718ec0934aef819e048c05182b701fa2bbc36783630c7631b21b1c0cf0246028c15f9143064609241b183c51f112bbe0918aef18e641bc0a78dd898d7009c00980cf0012008c7c587cb0fa21f543eb8eab0ed6018407a80a5093a31bc0938c6b195931be07e810918de330c75e8ff519a53e2e067821d0046105413e85a5056e44f42218f8a98d703fc36685790a2631ac2758ebd195d494e0919060a12f429429c501f84be0a927adc49d212d2bb61f4901e911b1a6434d87549093095492a46d782a2043c19980ee86bf0d7c0cf46af8eb632321afc0b1033906f631a8cd48013494c4468aed26824da42d683f5043a0ab411a90b704be1c5c146802300a6100c75387d30f961f543c6876d0ed6018407a8f5b0a0e163c136819f033a04d49b985f909024d7c3d480790d5e002401581bd037e0bfc33b835f0402212436b5373977a2f049b94f5b80460fd410e82ad046a1f543b5806101ea1f2c3b690b704be100c4d9938b0c4a04d40678f5aa717393c72585f9090214229b4c21d07ea4e2c6e08481274e4da46de53a78bf2008c02984030946104c3e587a91fe213b46df8ebd19e94e2e1fa905295db22341fa821d055a42dc9298023191a3a9c5738ae3046a0fd43ea876b00c203d4136826b0496420c002819f0212163c665488d87ea08741568235216e097c9298023111a11d402e87610eda3a2c03a80270eb609c4576537384d6420a576c6351b7210fc7cb488da68222341fa821d055a08d485b80231d4e18d43ea8aeb15da1dac03080f504da09ac12590831962067c084858f19a926ce21f89b2911b494c9a0888ca6d3163c826534187ea296610e90528a13014c3e987cb0faa208c3d4876b0c3214240304a05890a172c52c8a7f140a082a989c7d7204d4b7e2d28618a4af439c079525387ea472c11a8f88a4931dc4923c7db204d) (ReplayFast.packedGroup 6 0x146a58ac0211ab529fe22c8536909308442dc8848947f4f2c3b247d584aa422a23cc08b26a50f2627680fb094d09ee18581fa84ef1b5428d407d8faa01f20fec3c9209101f60fe803104f601f413b8639173d09de13b8a7f00fa07f458a847922aa2ac223cc07d03fa11e48978b9a88f301f40fe8b9725f62e3c23c8b37004228fc9524cfb804247ac51fc7ed2072416a412d0390fda47aa37ad0390fda4aea03ec07d00623cc422b8e948dcb101c798457188f21bd42b884bd0a9506267e0804b013a480203ec18900f9086607e8272831333ec412803125ea4bbc82a820b043206249bc4277806218e2139c021147d01f6018826f00fa4d2c0d5914d04e608743724273806209cc040848b00fa05bc10e928e84e709cc13b821d228d441e82387fca09f367c02e5029914206dc45340b5816a132a7e9c247048a366a0fec7d522aa07f23fbc25926b507f60ae827b03fa2b24565803104de01f43fb827b02ba07f4018826f0102122c22b807d15922b2c10e86e5228e413c88347f7831241520feca7f104a05742018031043a40a494780c301a618d460a8abf1576311c7e98c05004a45d42fc8ea708ae314c3e58573097a4e643fb8bf10946022c0fe8c50a25f122c74a4aa195422a7c17c4fd39fa609dc55f8abb225d4f2e3e784168dcb00c413b86e500f9054e29380a681ab054c06a52c9829a4b229e4c3f50b1e067a8a3d28f228d4ece9d992cc8dcb0ecc15546dd8dba1b929e0c24b04593b4e3298ed2a75712ac04680a4a753381c07853a38716029a9c6c5bf1d5d46c613691b09fa304dc7e89216a717469c6bf536988de12429a1c1eb03de0be298fc33301e5484e3f59212a58f03fc4185025a04a3cf2961c6270e7617b2955c08b021603c28b7d35901520af417c4e1989ea048c70c4f9d804604248b78f9ca3a304841f4819e9f3b1b447ce51cb827631b289ac4610a6d1ede06787b7238131be0118c6ea25b1b4428d4847820a211a87fc08b2077042c051407b835e02c403d4ec38f9e1fbc9594dd786ee02a26e4c43f0865367e81c87ed1b3d334e81c92c2992314048d94c6b8196426a32bc657096d30e60a09158967f1db49e24b3b809a44d40284a35881200dc024801f0196034c89647d5843a3dea3acc4cf148516ae124826d055111b617c938b05560b6e1da862c82bb0b6c8e5815c86e71b643a942db99a6091c002815d043a3dec0ae902105b6091c0ae821d004611b420a87cf0fde0dca236c15d043a40ea1b9c6352566375a16dc15d048e334c00490211ac218d4002415d82ba09ec1b9821d19a600240118403104a40a406982db08da001408180610ec21d943e78ea716822cf48ba90d11b7e36f49c6934303564ea2236c75b0c6a4e8c6dc42db80124c7c81480d3251e00c413d8cd30012008c2368ea70faa18d43b58b2b1ac22ca4030884d25f203f422b82db19d111b6004827b26d10b6e04581fda20e4d0a0aeccd306e605740fe846d0046001408180610ec21d943b687cf1d4e4eac6469159222231ac6de41fd8eb6334c1b9815d08da30e410e802300ba3d743b085a50fae4d7c2f785f50b7e49cc16d81fd1b810b6e64685391b6507f61b98fb7093a4884011805d0ece1e1c3b0876d1eba16ac0ae821d19a60a3401b85cf009e3c7c0028c8d167a2cfc59d80c30206120417c84a300520e6c6de8c6b02fe01dc1e4826705b61d643ca879f03fa0b2451a4c6b826a04dc6ec8cf49873008c21f8dc1000a32346d990d1069e1204892802d00ba36f46df8cf50ec2140404581171d8603b2236c75b02ba002469e415d98720dcc011805d20721fb431d92bb1eba16943b086350eb608748e891a7227a18040ae846d1b7632546e4847b091243fa236c60104e24b1c10e83e1255505766698c390eb6008c1b986351f6e127402e90390fda18ec8e891a71eba169410e8c910bde17d42e692732442180413892c7227a008c02e90390fda31ac0ae82f90e0e3e042368d449923469c011805d20721fb495d8c6b27821c149598c90a78309c43148f810bba11b43aa85651e110576011805d20721fb495d92b302b94e2e13a93c098d736ec64a858508f612420aecc8718d632440ae8c9498730dcc0048c391eb94aae1f8909b1ff2032c83a8eb29873008c2d68c7500ba11d47db86350ec23c246a187d7234e30e469d4373843a08d4955800919a6091c0028245048e34dc1b98b3116664e2c23a80f501ee04146778da1011613ec07880ed067204d42c28a411e1a1fac24e876d26b2456403981731b3a009c2418e1099a7334c125821d255533ee8ba848b05c60b7c8974cd399a633ec8e553c7822a3aea9afc69d0d3217ca6a2c5851e11334e6a2824b19f6008c3ad805d1f6e1d843b68cd3191a4d7c6d991251d1633d412f93a6a6bf092c67d840300a6225421f8dc10bf212043d484a309d236f48d9812f19ea03dc4f44cd399f6008c02e90390fda1d6c10e824b0c6a18ec9af8cd304e24dcc9598c9499a7008c67d863500ba1d843b6875b043a324c6698db91d16097c9b9535f912a47469598c929a8b33ec00480230eb6017463a935f1a7a18ec09784751a8a1b8c8e85219856e0aec0e7508b87d63e2267dccfb006208d40048e9504de116c245807d243208bc196816f0162422a9e2cdd9026a45629e1cd171ff14f0613c82f899f7)) (q (ReplayFast.packedGroup 6 0x94c2b043378a0a0cda7eac60d082132ce9c084908fbb3fd43ee8cb293f727ec6b14e1b8ade124470d90269f6714049e34faf896a4b2a7c8c135230103be98180ee9e9b13d47d74f3189063bbe01b84350bb6013270fc0230806014c2768e1e9cdf1dbc3ec93b89c3f1ea43b08b309c0f12249d84dd78b1a42325e4c3fd13052e2e2b99346970300c49694b7b826e456257cc05f0ed21d9c4118eab13fb426430c49fb825e022c6eb9142859f12c416749f988fe12f47378a4282af055c26549e383da007a3d1c3190d0219963a686a8858b06548f883fd07620aa20ffc2c50f4607fa1a5c08b1526195c1a589c71ff2199404f80cb05f21d8c0d281d3003e1a347d646658116195c1a589c7221e3eb47a646578c92195a1a5c6650ca212da1a4c0ff15f102ce4f1834b016627e41a189fa81670d541a489fc80ff02c4059807e96c739ac4ce89a509a2264a5afc4f50ab23bbc3e44b45880e11948cc4b3981020ef403f4b3181fe016a4a4c6830d51251e4a48295128d2cb606d8b9296530ed41d786c490b3036c004885914e618d45a28b9d0422058242cc63510b20914010805d20721fb452080db001229cc5ce80db056e0af42bb91e7179100f601e848708692c963bc80de9643273408f8b12962f0adc15e80cf20752c4e3288665056e0af425b80a8961f12247d94b0b804e4302584c0cf26c92c0e03e802e95ef0ae415b825915ed2bee2338eb695ef0fa41c94af384be45b2578c2bb05722dea575c043003d2b4627a853695470aec15b825b042e073a54fc3cb10cd1f0e1e588a48cef01a422a901685d30ba417382bb057208ac11886010515036e31f80da8cb3112c28c40db81b619643e1867710b329cc31a8aea8cef11d442c8677026e03dc9598a5f8fda46f43f5494399a6017a33bc67710b2334c4a1805f01ea296a33bc859046a091c122867715e22cc408a8a5a928741f4578867704aa08d457b89358206017a42cc6630ca2216449a8943153e054c5608a5f004e00b43728f31167216f49968b8a94bf11d43b68073026a2b045518a5f0fda1f345788ea713962bea560c2570ced2a8e15c82bd01e6114c0504a9f8fd6250c49a885914be29860898a5a94bf4a84581494392d224d642c82b9153e297c8a18475158215fc8c28ac108ea01cc01380010dca38ac557485988ea2a8c42c8ac1126729843f592a090b30b9c17580d702d604dc23a865f0ca20aec15c82b7057a216c42c89351266007c01380730ede2b143fb86ef12862e02562cf8308ea01542bf80fb09da1eac304851692870d344a14aa392d22a6e5398635159129ce15d82b9276929ae258936494c31db47428fd094bf04d415c82bd15362a7c0a080f30a022b1252dc2e705d60ae415e80eb1c0e4b8a501ce1f0ec125d609a92a292e304dc0c047c38f86036c4e58b130cbe194433289cd0fee2c8425b8b0f0dde128c36a899892d309348c347c38cb22b4406d8aa30f8625a4589496d849219da4b4c21d02c22c2483e876120721db43eb87ed12d218d459449698cca0bac8d38b17099200b48ac8ff5026a18ec5208b25165a15947ea416185760adc0b047c382ba2a8a33bc20f2431196603e80da858f164c4c640db8cb210247988b0b0cb2036c5b182c70aca009c01e8ad721e21db43f58a408cb3036c16385930cca0bac2668b5116c62c2c17382b922862bcc0b7813b097a24ea06dc0db16a2054e20480371e61036e52f846f01b62d7c5858ad7214e1fcc15c82bd02a5148601886e482a71dd43be8fd122b22bcc09a8f9081b70b1c17382dd056e0af42c483ff16de036c06181530145036e29082c70aca2c2c15c914315e6036c5a383cf01f219dc32c812d1552061c3c2903915f91966501834d13f9036e17482e705ba196415c82b7025e036c8b7467785d20b9c16e8659056e14a4292916e8a4314845b782e705ba0ffc15b8969056e194416e86a90e6a25c2290c2c70ca2199415b852116be19dc5a584b7094625b233bc2b7088225aa290c2b90b12450c5b18b0b05ce0bac15b8af302de04ec49942c79616296c163858505ce0b741ff83f715522c2c29089a70f860e1433b47c3924a041407b8b5f14ba2bca33bc61512b51486371838916be041449242c79616296c55482b9056e14845a3897514c22d7c2bf810512f225bc492839d05fa19dc4d3839112b61f0c163882e8f87197c32887170dcd19de15b896f05fa0ae44bc86770e6220ba33bc6770f8529865858521168e0ae415b858514c21b1c097839494c3269c371863b16dd25d62c289828a432c2c52d8aa905720adc0818a6b14c225d44b4898310ce0d342bf8575130a2d7c5b1852d0a4218d48ca8b6694c32c2c2c282b9056e25e41a0896e94b72c2c32f865105ce0b7453083f7168e27345af857f0dde296a535c2b9056e246c48c8341123929864e68b0b0cc619445af857f02564d9c7e08b2f0b7a2d2c2d689a294bf00c4372802f1695297627d92e294b70ae415b8a5d14b629ac1a08a5e94b70ae415b834706b2296a52ec2b9056e2974530834d14e50dce26184c10b8e173c1b9459d89623f84232812f09ea44ec8d285370b3a1b7281ec5a5093a107a19bc08b066e4d4a13bc10704ed3a5679f87570ea61a9c38482f886e73acc2c4903d0cce1c041b94d5b830247543f38782973716e477c4b8f9d5a) (q (ReplayFast.packedGroup 6 0x44c4039800f158a1dba18dc14122b901fe24680310892012c0268b3900fe0c6a652c4750f961f3c3b687d70fde4564521853f0921249e138900e920f071c9a644c59252131433689269053078c00f44c59252131448984991fb224ac48c86930d1619bc41444c5898a24a2414c921013e241c27084d9123e249449184190a4a4bda336c66d0d251316349866d124e179c48f4497a2723c5c262849701e51be6310871d075a1a4c41486f88cef094433b4c2b992e07846344b738b5a4de25b8c57f1a22429a35fc4552321180e11a8247204a2d2422a86030d7d2dbe29483890dd92db63618f3c945f409c8528ea693fb3ad490047dd8ae613bc09d847726a21f74405800725d1207e7c1881f13f9289e25188010a3524ce75387ad0fa2112c7bc47ad804a43e2323ca270c4228ba2d3c6610c9a12da28ac61b1ce510be78b801f085e02fc2654413882637da278c4751265104e2098de50a2a13c42208e7689e314542098de508ce101c70d8e0116de2dcc31a85b50882380c9008489095a451482e44a1825640ea209d3d10a2a11d46158dfd08d23adc6aa92b30fda1fac3e6876d094245640398def0002104c20a812724963b9a250c135026e3f02209c40308ea145402a8c2b1bfa386c70084691d6e355495987eb090613d420484630bee1ea43b680290fe61e243f687cd0b0a2dc45b68413082a127433c84a124de343409b80f909e2169c039807703060604323802b060e0e7c3d64c2b994a30ac6aa4ca588ea145470d8e0125421fb43f587790eda3f44686850122fe04d48e94c2b8a2a047c23a93cd26591d6642290390eb2488a28acdf70a2a3794615802f194a1d6c6cc821725e231bc31a93651bdd4e068ac90b326d1488e3f693688fe305540ad87628a2b1fc461593d91bfa488c6528df70a2a05dc2bf8441279514566aa84410aee1454520841f0fda16e481c93d2a44737bc6fb846f2446355485387ed2072496c83e8d99042e4bc2911ce1b221a38023f8c43b0fe2329491193991c051fc69ec8dfd185637dc23a87f10aee4e046cc93dd80424f6e1228f06a70310ec2dc8515083d1fc66fb843b27b237f46aa857f2795145670d8e011d7a343427680ff093a15dc28a8eab0fe244349c053d99c3638046fb86351c064f5e3008b44a7ab1b5428953d3a0fa366270dce1b1bde37dc8d386351c054d5607b9354a7a300bc65253998c6a37da9aac8310ec247d2992c4eb23ce4c9270dce1b0fda4e6461584771bee4d546aa89cd214e37f29aac7d9273230ac9e89354a79b1f349e64fc19bb2343270dcfc1194a11dc70d8df6a79b019475393cc9f834e6461593d11aaa27346fe8f831f8204ac90a8126a7a3047c7e0c02f1f8237929e7d0a520214e666fb9399251e32929ccc4230a762dbc5b993990062033c97790891e354e662b784bd08ee35545be84911a1a1fb43f590390fae109c000917300b637f4081939922854c7e09a931ea79b09446cc53cb8b2e26329dacf412763118493853998666049a9c0ca4119494de61228a3e8eb31d643b05365a34e380a9aad02719494d4e282850320b94bc612392f0904f206c413534d861e4a12770c6711dc23f629a5c3d51db63f628f0c63f05f51a8e8f086a318394a3601b843d2186013476085db1fad41d695d90b321e1081e21e8037009d00ee103803a9f6b09fc83a4af782263ed2092c12515ed454e0459152a27713f489d51c78a42471a1b1c1a706c520ce0ad88329f9f12247e7525180664d32716c6011c591266185928c817302e424c4b1b81b62c6a874c12f24a142c624490b0986743a46194f21807e3c8235fc4610d7d44ce2bd9202921f04dc2bd84a309da44cc8e1890f0ff94d1e045915306954cb63f691cea6070514277856f13f11d663eb8758a5eb008c89252e3823e4162969c53f18694a960168705091243b6316862704be16fc876528f88ea386a659c56f196549d623f80550eda1ea400590f0a4c701448659101038e028a708c0371c21479e2029262a3bb03fc2408137208e1d848b98001000644c2782d2750679388e782833c9c17059419c92a29abf180481081a71d8a0ba48068f3d050609fc3298ed31ff24d525c0c28502c62e02657cebd1a1d30d68ee8e23186a382c0028441195e357c2bf82c6995f30d4705844115de32ba8eecc351fee382a6eace8b04be42e2657d2b51ba930d665791e7186942ae21e8037042e16e40278f679b4a107c22790aa995f001431a8cae9c53044c0324e15806e3a226d1c4411ecd32be00291dd195e40847144caf9b4638a400291dd195e272c7054caf800a2c0c65791a71c2a3a9c3e587cf0c7e1db43f78dd51d16087412f863b05564bcc9598d5e940b10ec5025219823e433a8f3c00502ba477631f8dd4a37b0574017519587a6049a32cc41d0b4a106c30c849d0cb12e3e2518105239215ec5c7515d89024572716c24b1c59461636686d5024d40561279014a2eb033c0908196a2df04241394ee39dc6290a8b6d1b31a051896229844f0c4a4774521514d89da159c8a3c14513f144be1388c5ea20b0dbc118421580460852871cd011bc2051464c50c185fe07fa84cc0130099423600a804ca117438c88b4a758e3a1c9438d8a74a0b70a8418a9374947f008c51f8060a0ab091411f8d8ca093435c0829105100e00043b59172a077) (ReplayFast.packedGroup 6 0x44f429886bf08ba1aec73d86e90b462f1e0f98eb2958f275c022874b25824a648f8845708ba49ac1da8ac691db468c078818b11da1c625bcc4552269275e4eb86850d1e08742fa4b499ff60012591c44f08692c461058b3a93af0c4416b89d707ea43bc10885f50be6073456e4543935226742a1893c95d309247d34add91360aa2563c5630b292a7635492830e9a14ca50ac6cf2069284e50f871d14412846508872f0e362852508ca1f0e66284a4ebc9d7062228448f885ab05ad28468f883b1007e0c4416b82a31f4d275e18882d7041e4d7c15b83e1167524ce8678beb01e203ac476c45925f91c661d9871891cb14dc2cb449b89361b1433348af8d360ed49c2489b87621a740f893848e3303ac0b546f987660f7c8d18bea8d871c6409340eba75203aa1a8ca1913fe0d444f541f383da07ca137c01d046503a606783f6807f0ebc074831105ae19249c2864b035600fc8d0809b012a09bc1fb818b1f423aec22e8461258207bc12e822c807f0c4415b8409007e4b02137c3af062203a416b8649270a192c0d5826b2342193c04d928724e6027c15b91ef115e14ec75e850123e208247fc90592582101c228845f04de1b0c29b8b0f1136144447288e10e8a1be244dc89b187e38240818d6891cb144428788dc915f4e140d5809b056e470404d8311056e3fe403e92c102e6117475d41f383e64b02456c10704861b54499489b82ba316c31a8c509133144428789928df319ac44d84d11132239437c88ac913723bc457889b0df30c2c37c46c391c623b4268890084df221444184d1111503a618883af019e0fdc0d3824901d23b4c135938681d30c441d780cf07ee026c36189d7039603a47bd817281d30ebc06791f104de03a4188809f07ee026c2c490cf13b2283e34c869f23d909be18883af034e0b5415b8fad1ff24b02074c09f075e033c18883f701361b0c074826f0d361a6416a8a0f23e109be83086bf1ea241c4137817293af3d841fb46c393ae0c441d780cf07ee069c124826b270e1b0c8d049d786220ebc06783f723e2069c06193851da6468404d8dd91d76092422e845308c2140476292c1232609bc150802720d616944ec8a110aca1d2c5638add154a2b0c5568a9d02821b544eb4add95ba2c8c7918ae895bb2b747918b4916212b7656e8b49848e1b544f84ac793b230d45638bc7168f091c36a8af894231a6c34c8649141f1bbc3a749d993b22a945618107155927664ec8b8302062c8a4ecc10502122c424e9c6d514251b0e17a82d5056e3aec22e86c30a06274c9608667039a07cc88a49d388ba118496081ef1d8927464e889d3141e150c50a49d38a8214fc50849d193a6274429e89d896731af43774ac5839a17b24fec98b124a142c490498b9256266428689a690531a8c6f186351bb91a8e31f86038c6e38f20f3d11b25a1078e18882b705f2079c0f192c086b7079c414405b80b6351c4c5910d06b630743518441087e00146e68dcf16f2008c8db86031ba51a8e4fe835b0d4527f602d8d47042e42fa351c25d0d4625524c5c98b00b6351c4fe898b186a016c6a380cf009200dc562800493fb4bbc64b498b842e30d400289fd1316325c21f8ac5a51e373a4c5c9fd131610fc6e7498b8846262c02d8d4716922d1c78d49fd9316016c7cb8d46931700c464b80371b9e30d4947800486b7016c6a3835b15f637321adc35b1aa9262626b8a4286b7103c02d8d471eae374c002835b186a15a427591e1234e373c4fc914d026a33fc406c0cf0de11dde02890cb0eee498a1adc00508ea016c6a38f571ba60d6c6e78037236e00949b78d8a86b7016c6a38eb708aa478423a92a506b50bee798928c80b70bec6e98b49168e262460e80050b0a262c61a89fd1b9e11bc24887ed0fd640e43b6880d192e122c96c8cff01ee016c0108d8b0062486c59c933f0101203617d8dd316f620348ac49fd93fa373417d87e31ba5262e4fe8dcd05f6374c4c587e31b9d262e00292bb0fd61f9c238853b0b0a0bec6e9834f26a2325c4c58cfe93fb355417d8dd316922d1c0028d5f0b0a4acc3f687eb20721db44e68c1d1e123c348fa91b5093a33fc07a84fb1bb241dc045915326b204d4069915905f2373c85086a293132b1417dc2fb00091fce0a0856d09d627e217dc7f3192e34443f982fb192d25ae81c907c85f72d245a3844100fe0bea0c4c441006206223f9cee71b9a11047738dcd0fe6012c0288027042e003c67f91651e1d1fce7738dcd08ea15fc2838177018627f460e81052542263448f87f314be165c04e809b0f1204fc38b898912d6061c25282fd1df527f623389fc9e1f307423a857f1b161a8c0108f069dcf11d47878dcf27664b3460e84f11dce33fc22891709e1f11d420491cf1dcf1fb43f590390ef21db48e48fd1183a33fc089808b22e20194229917f026a01cc013915a9d6b00947154e1b9c56380e00090749c03128c92c91ce9bfb130c7058e109bef4abc6f7c60925713796276902f25fd36662bc86cd25fd357e23a8d55805e325a301cc97019e048c9d58dcd168e3af42c5875b1b1631bc11a81a70c063c3c8f084511abd262e6aa898b005e1f8c6e6498b9b9e30d425e898b227237626aac4411a2300bc6e64d0d8046440c878480d826a376467f45718ae2491c4064ac5939a374a224c02d08f643b2007c475026e)))) (q (q (ReplayFast.packedGroup 6 0x19ac38d87fa87370ec411741ad881a0adc9c28ff9035a007a1a4ce7b09350ca601f83810706027c29942b188b627f20e3c55d16c50716430829310b9050e26d887481d30e9c194403f8622071401f82ed01d100fe188803f0d16050c3a486a8838718848d44143838a00fc0e181430136071c04f892509b624820e1c19503171d2c1fe4143838e026c494403f807e22bc0a181c5019e1d3c1fe403f8692026c0e3818b05e222bc01f809f24e6070c3268045123d050e1a4809b038e062c1d9846d115e071401f819507fa1c5c3a689170622027c1cd8b7f0ab6168c4ff89d51436282c50b850f028627740238a0682871ac415881428b470c4404f839b16fe18442adca01144227dc5068a19143e1ad433c8621085a214441d929506a3277c0238a088693026c0e383490c22184c4f843498136071c23681c5007e0d4402d8311069227d414789ea86a3026c0e3846d007e0c441a483508a1f19bc33a8a1e8287076c34a830b252a20dc3d78efd0f4a0cac0a1927c85eb15b42b48d4c838f062c1d9803f01ea468c04f82f5038a06541fe874b01ea071c22a803f08da019c2ad41c7807e11b4117809f007e0714457846d05ea06541fe874b0ab61ae40e385430c5a143a2a1c0f5089e019a0e3c31116fe027c01f81c5115e0bd40ca83fd0e961d340c582f10386071c2fa80450c99143e188809f01ea150c2878235057e08cc0d0864f0b4603e40808d4f0c6e36122d1c6c30b46041c66d46c38b5a3a82327c05b0c9e18dc68a464f8c9e18dc6b0464f81f618dc32746b981ea11a4033465da56a016a2adc0f517d62de47c24353889e29fa17ac0f503160ecc236803f013e0c441a991a305ea2fac29986bf0ab5193e6988d8501f238922d1cd3f19ee03e46d04543a5962dfc2b042f581ea150c01f81c506a60ff423688af0b460bd403645a384a2168a326c2d5012a0adc96093a108ba117c935849a8b4749cc3a7450f8b46143c6b480f91a39168e7048d0f01f6355a2a1c311250a4ca418892850d1600fc37786b9202d143e083810119c1116e07a889913150f8e02d810902022fa21a9c03f115e11b40c583b307c6168c87780f52346027c326855d24d6199422d854306a6143c3e3865d2356120c264450f9332136c4d743538a1e0d4c4bb84db12f5143e28781271a261cac06c897a88b715748778979134a26a422d855f09fe1f1c4d383530d85116e188845b090647bc3278f4305ad199622784530abd193607a91a30c9a30d43768e6b12f20d4c4d3464d83a239c4327865d0dd619344bc8993127a269c06c851106a6344a326c5430a8226c426d899a8a8724e426d894083a3150c0e889450a7a24ea2d1c0f5013e1afc18885330ab73d0c94241d18a7e15044d0418b88da071401f809f06220fdc9c281950316064432482d72346069c33b8233141e1afc0e8446d838a00fc04f831107620fdc0ca818b032211b400a83b1270a19248d182d70d32226c33b8a0f03a214cc35f902516fe071c2f6446d862207141d883f7270a192401f818b0322468c16b8195013e19dc2d186f903a219321b1c18b076605ba0f1c3b103de4e120e2c9d7008a199422a803f06220d8c04d9059007e026c04a83110cca113c4eb82b70c92213416281e30d161a14327846d08a60714023855b1ce2220c4578eb31422222a2adc55b0abe13241da8a3486c70d8c16b471991064e12236c44113ad0b160c5871883c70b141f0866508a20c444eb8045012a079c023846d227a078a236c2c50cca114418889d7008a0254960803f056e070c16b864911063aca162c66508a2275c0238455089e11b416246658622199416b8649012a275c01f82b70f223acc022888384d606ac91f82328ba7010424285d28f234a64188866505ae193c04f92d108424a1c939809b00ce07144eb87911112220c44283df008e463c8f7888b0b2a2b442cb488b93a21574630815d1c8d22261da8885819e47c2441c72914251e4633292730136071449446658622027c0e2809b05aa19344eb80450b451936441926b110a1344267888b0cca22222d1c1a72581078e188938503c61e4415443499f4e4b4217ac455045d074617a81d106922e0a0e8c10901fa2c120e2c21d01ea275c01f831103a21a3c96881c50bc616e42d182f10ca61a6c32688ed0dde1d3c94c91f12346433c17a800912672ddc0848b9885eb0bd41788ac31542040455648ed862208740e892d1038a168c326809501ea275c04f86f9008a446a37cc45108ba14c2326c2f101ea275c04f8195008a47c486792c10e962764228845d0a6d168e188821d03a21a3c96885b1038a168c07a809f056e193473d82a907624e140f792c108a23eb429885370db20b12326c21d0622074496880950b4603d401f8311056e0aa41d89385019e24ca0e8c5a3056e44f432685ed24e6074487781a51d65193656e85a3819e168c22a8451089e11b615189d706220adc022918f258202540e181e705ae49cc89e864d0bda06ac23685d48b4703d404f85a30df2019c5f5853708ba168c15180f513ae027c18882b70a6613d402292c1012a070c0f3913d24e616545e385ec8df303d404f932301ea00fc18882b7012a019c37c89d911da4e122d1c0f5007e1a2c04a85a3228603c428286ee8b4703d41889285219e070c56381cd0d160a8c04f82b717d6) (ReplayFast.packedGroup 6 0x1f3c75342c5804e1b92115c2b7057a3a8a104c3031dc107ce57882e883df2bec59041ed960614845c941ad9d162d42074c43b218a11542ff841b083a124c82e403f819e00fa04acd5105ea353a01fc09501d200fc0d6822b06fe0dac1c1874f03de22ba0f5c0231dee105a0d6c03f05a206b20e3c6c51f5906b618881ed012a027c0d6822b0d1e00fc15b81c707b207ac2f9935f270a0ca47fc89e283d700fc1b5831107060e041bf81ed0d1e08ac07481ad013e02540e3807d058a011415482d30a6600740f5869f26fe2d8a0e3c3ff076a0ec419482ed05e2071c0228441003e167c2de41c78be6166c2de841b089e1154316918f207d06b60f6868f007e0dfc1b583110396011c0218209013e06b420d85db043a0ffc2de83b3007e0e041c180e9013e14cc457822b0cc20d740e341ad88aa0e6c10e83fe81d300fc1bf838106d60e0c1888195013e03a40d68047012a07cc02188e508aa0e6c228801f1d260ffa104c2ed04120ffa0f9c1ed035a025402381cb013e1a3c22e8453083616f42cf8aea835b03a40ca809f03da1a3c01f838107060b440d680450b2e16545bc835309ea46942de840d0b3e4b020d6c03f032a03a40f6868f04560b442cb8f1d133d03a604f822b007e0dfc1b587170e8a06b419380e90a2207cc1a4869d0c2a28c45288a4d148a292c24c83a90c3a49fc41b434983e606b419380e90a221d1401f83dd0e2e027c115837f06d64e140ec8615146229445268a4509320c2c35683a9106e20fc77e8795085a18dc10041f3862200fc1ee82b71cfa06b419380e90a22027c4cb803f07020dfc0f68095008e072c1ee81ad064e03a43a28717032a027c347836b067e07cc9c2832906b507ce032851103e6266c53183a90c3a3c043da919c83e703ec07f8aa481d31d1401f83dd0e2e027c1b58383067e0c4415b80e914d22a2c0f98a3b1cfa2a1c30e862e83e700fc19f8383013e1c5c19380e906d629a43a28a8b06921e3c1158a8906fe293c1ee8297061608040ec81dd270a1a7454340e98e8a00fc38b822b06fe0dac1c180e9148e29bc53881f306c628da0f9c03f07060dac074804714cd03a63a2803f07ba08ac1c180e9153207cc9c2869f09a22a520f9c03f06fe0dac0f940e9864e1d1401f83dd0e2e0cfc07488370c5e08ac01f83830c4218741a883a714ae226c54b4351807e0e0c18889ad056e226c73e8a3281d31ebc77e80e8864f00fc1c1836b07020dfc11587170e8a0e9419389ef13e227cc33586b107520d4441b8efd085a3c5430e89e1113627b21a8c9ef252a276c02389e8864f00fc19f838306d60e041bf87170e8a0e9430a8a21064e20dc22d8350864f1ad41d487af1dfa0c9c21689f70c3a226c50e445b807e1c5c04f822b07020e0c50f83a714190e964f2861514010c9e1d2832686c70a5c18583a7106e20fc3cb879506c6295444d8a6d03ba08021b1c2970c42076c1d6826881d300fc1c1833f07521ad40748f0124ee10b406b853b06c6191c44d861d14590e9e337929486931ad43d78efd01d23c0493b83a7145506b61a4803f07ba0fac1bf838106d6025416881ad00ca07bc9c28b4316c208dc56143a781ae14ec1b141ad807e0b443a283dd013e07b43478589035a19547fb85bc835b00fc1c1838106a62de404a81ed0d1e0c4415b81ad1cf611b21a4c03f012a1d1404f822b06fe0dac1c1833f06220e9c42f895d12ae07ac268869f12b108ae01f80950d320dfc1b5822b21dd07ae1d881e303d50ca6203840d0b790ac61da874307fd07b604f81ec84570f7411541ed83da263c01f838306fe07b44aa8617132107b601f837f06d60c440f686990d0a1aa41ee81f3270908ae0f7938483e702540f741ed845607b4194803f06fe0ac40f9422b88b607b4194803f06fe0e041c183490456011c022847900ca126c62e8c2507d2185c60382d10b0e305c0da8a3c89370ca401f836b09360f6404a82d1048a2d0c38c449b848a3cec6c94479807e07b41a483830ab6268c26d899486930ca4158c1950b2d08ae01f838107060ac20f7c349035607bc115445b865200fc1bf83810706116c0ca82d100ca07cc158847888b707b4194803f06fe0e041c182d100ca116c24d8479847e11e224dc5970561116e2cb81f283db00fc1bf836b012a011c02281ed08b60d2445744798472305a22dc3830e9d0d260d582d3a47e08c20f9c95b12ba136c4ab41ed807e0f743a2803f05a602541b58383056e17b489e93850b9207b41a4923f093649ac0f9434988ba007a194c03f07020dac1c18311056e0ca404f8b7908b6117427b84f909ea39c475c809505a62a7423c83dd0a1e011c02285ed227a007c2d083488a1f17d473e85ea88f30ca40ca845b09ea165222dc03f06d611e401f83830652065404f83810a6e11441a98b7906fe0dac188850f0b12025422d8f550b46010c32645a386220ca40ca850f0b12168c22dc3b308b605aa2d1c03f06220ca428780950b1243bc1c1809f070214dc228837f06a62de41b58f550b4617c4022864d845e0ec40f545a3807e0dfc1b5889b045d156e4d786171355143e01f83830652065404f838106a62de42ca874507ba1d34236869d227a011c2f5446d807e0b4c04a836b07060c4415b81ad1c2202d424d43a7874e25341d2895088b701f41ff43a7929a257c4ae89610c42)) (q (ReplayFast.packedGroup 6 0x31bc36149ab9322269e03e89949323264c62b84071c7e263c6c089911343049c4c7828d07960ff4433499388a201a4126845100ce01a44c9898f1b02104c92f88670796447a4cdc37d0461264e31f841308a2271431f8413080e00744cd90c71325266e204863f082626844cd845f003a08b4863825f134e18d47538e5b150633624d3c6351b95268631f824d0825267e1a183411141266e228801708ae02040348067053e088c12c886710ca049c1a38877025a1bb24ccc863068221924cbd2710fd51d663ac91b4932b18fc20949938c6a39224c7c98f0826005c4c942038616080a4c9c21d203126460ae8412931f11444c7863f1d6e315a4c7c63f019e21a42038e3f002e012442a90890bd2370c43a823709be3eda470c40d080e102c5d08ba30db9236e46e88e110f7102c20484e109aa21ec8f788da9317128c24d4143828649a24bdc97b0b0a35bc0ae8c0c92f7315c0ae8e3e92f300dc6e449778c6a316a4bac597128925b6244900292b3162c8264957803603b41bc80f2929b02ac9c480a2928b497452049418912189a49fc247024d24ee1418601046608b4196825c9243176c2279210923f11bc271923b0921244e21d90c4920f1adc33f873b0dd123b614d81fb05b20f5a472c3c50536251a165c1a7049e0b2a457cd4f0aee353200cd00d00322a4a109c21300a2423418881ce84074dc4101489b80664dda3f0d2070fc1226624a84b691171e7c1644885a52220da1d3c0e507720e9a0dcc38d120d05c60dc817087ef0c341bf83f6904f0c241eb8edb0cd9190630f9297104e1902180c8850601021678c808486030c0494541ff8cf606dc0ff488980323d7a442d2910f390326186837f07f100fe064803e83e31a740f882f8910718fc5fe48599dfe4c3a426c62703e218b2120c021048201722c0c58122591fee13893c08fd34f3c813472d804648321ccc2d1049e0e621cac58f24f10cc6198839489f3269c4d2872d130512be23292a9095212bc6d28037087a116427c843102a63aa433347c788ca1104908841b0b5e16d42548e7b0dba14d2005c76d0bf21ea40058e9a8f6b093c7b547a59cf64c42218c69f0d3a10c23cbce7b09523f2c8d2479185c60b7c0b9472ba746029238cc465096227ea388c3af07623d7a37cc3b104651b0e63d863f18ee00743618bcf218e18d464046eb8c7e31da372c37504611b0e203815d18f11ae634484b68d631ca4467427b83b60a4c13d46ad89d611f48b3469589ea4a02348c47500e642cc95046638cc64b8c69b467989d6124a33ac4751c56473c00090f68cc700144e58d9b12d2368403e8c8708ea4a843f58e2b09e21db40008cef00e645c40458113026a3e62330c56909d647da327c21d0c9b09349df464789121f2c9d885ea8c4308747fe81ac8c2f00dc21f804e8c1f08e402d46058e861c422f8cb250edd17ae3e587cf1e821fbc2b293688b934d240448762866b181419a9014811b023409782d1095602a22d1d1cd02e51686011927120ad14462888cdd0c7e338a2cfc5771e0d156e7ff81d701363ca229bc3eb0ea1148630092708a23338c03e8c650a222f9423a815d19c2465c2208cdb1e3a00841228ce50c6a3c1c674863b0ad209c43008ceb161e339a288c21d049a4efc31a8ce88a1f085c9a444f789da03fc2bb8053080a12443f690391f061eac02f860f25fd126e01180ff09da470a249c05524a911e6489829b123911b61de90cc88b70ef49a744178d062e121adc35b009d02fe05f869086bb124c1ae43a786fa45ea1d2c0c300a10e6e10e918e8693029405382d102650c9e2258567237106b60d6803500664dea0d6c04b009a0834841412588ea11cc5f041198bf212043f4406b835a0d240d6839b000a049458d82d302c2198c32882e705d60e9c12c85bd167a16b40358aff22aa2b8c0b58137127d01ae15c82bd023203c4229806a824b0584092832687370b4c1cd8b2107360e9c0b0915507490e9e5608160874b06b459e82430b5a0b4c33186510b7a2c6c1cd816105ce0bac5718a6102d62bfc09b824d14490e6e0d6834982c2057455d41ad82c2036c0048635035a036c1698b208607058415d82b9060609341a4430382c20c0c0ae839b0c6a2aea181c2d3165a0c0c5908aae86070b4c5c9816100fa0164181439b85a60e6c0b08a7317390e6e0b08a7302c20b4c5de80db00122c84564432785a605845c9800915750b4e0b082c580fa0b4c42c832705a601f41d28bb100a600841628aff01fe13b45398153177a2e94122839a858b2b8c1d28bb105722c5c0a98b1b174a45cc3b0876d058a45644ba8bb6874b101c15d82b7057a3c742588a6b0152011474042c58eda0b14878439ba3ce436a1c1c4eb0ad243521c0c7051f610d8e3b0907c86a303dc09b891085a70b4c4e58aba85a7272c54d41f388822bba0d6ca731591058615d81ad165e0adc10b81cf046a05845a5936d0b4a2d6406d8b090456127407a811f147e2aa20d6c36305a6148456b8351155200840f9823505760ae402e87610eda3d7c0a9825f03590b4e1a88aa9004207cc11a8b4b07020b4c3b2435187062c841a8438388ce2d6475b80da86c70d8c5ac438180ba2aa21b1c63516cd07ce5ac863503e62d9a1a9c63b08250d4606d8b5886934904050432792da2cf2181c859155d0bb62b691d485a7) (q (ReplayFast.packedGroup 6 0x23c439b88f88593241439c88f0843707540b1821b0e6223ea10dc16303aa241449f41d5807e058c206840703aa086c2de8687134d086e01f88cb036a215c01f816304361844468421b88be103400e840b0a522324391873311a6233c33f89071d9a086a0eac857003a0b241be867b071e0e440ea437d86fa19ee01f81630d6243bc4eb437d836a215c01f81630a522324391873311a6241c46742c9836a215c01f816305920df429486870dd2232435b872311a50b2642b82c907220df601f89a702c50b2642b803f08be0b241be837520290df60b1801d039e179435842c988be0df480a41b590ae0b2422f803f036a19ec46841b5880e058c4ec88ab142a00fc4cd8905119622c444b81b7036a2292458c5e911892296452838b116127660b186c7007e1ac40b18407142a1b1c22f801d13b21b961c586e493b300fc4ebc163003a269c46285e903a50b2637c82c89337058c36388dd807e1ac2455c6cd1b551be639881628593117c16488570cf71bb41c8801d13350b26164893f02c50b2642b86f911562514164838b24e50b264a288b905fa237445c890511f619ec0b1889f036e236416485dd0f3a23fc4eac8170c661bf24d8c683096d24162068407120925164c9801d21de074c46ec5e911b122ae37c88ab11ba251430988fa928b00742f290ef039d2376206840711ba241634085bc91bb1be447d861311551be642b845f003a1bb433f86e70d7a086e1c88230831f103420385bd0bca4b5201fc9d5043600fc0c9801b0df20ed40ca818f13620fe20c7c21b007e064c00d845d031e03b44ea86f92066117c00e8233043600fc0c9801b08ba063c07689d50df240cc22f801d053e08c237cc21b007e06544ea8163080e1be422f801708ae18b482d8048807f00fc46e89d713aa058c20386ed142a23d43918904807f086c091803e91bb086c01f819113aa058c4a286ed0a562764479887f09be23724ecc73310e9275e4ea8907063211440b1845d080e25242978a1510ed00fe4ea821b02c6101c00d86f905b62764186803f220240841fc49d58436275422f801d220a275c4ecc21b00363a8a4ebc45f003a26ba4eac37f070a0e1c1b8c1630036028c0548195082e251218bc45f003a0dc210dc163080e1be422f8317003a1fec0b184070df20b6c18b801707f647c410d804885b7117c22b83b105b51ffe00e8f8e8df318ec3198e3c862f006c1fe831724be0dfc1b686f90ffe0ffa37cc45f003a1be218bc45f003a0c5c1ff83b104590c5e1fe830d062e117c00e801b275e08c24e8c5551da926c618680a2935f0dac11849ad8d62058a4d5c0d91a1d06ce81481b3036a22d24d3c8c50bc61ac24c9c5e311b10f4e26888e8863b0c7474b43cd879a37341e98d56879b0f341e78d48931f0fe41b8c371070e08c24bdc45f003a4dd41fc83af046525d634d86b71f59255e22f845d06322ca41fd4945928a23cc39488f4928b1cbc3998900916722cc39388ba8d6324fc35888d0927f1cd4398890091c31cd447948a190ea1ca443b47c382824482192c1051bed058e0b18993131e10342038409064a313c6bc8e3711c2104c3e1833f127e36ec11b85ad114e16f4347868111420824454493f88120c940b18993189e263c6bc88e10f86007449a48e188120c944c98c4f080e26ba3e1c93f0826058c4c787c3024d0c96192816311c2104c11f885e91c323840ae832491c3101c192898f08ba115c6b78e3f08de161424887ed0fd640e43b688e100fa32fc1a7915916f6391c09a8d21128a37642cb48e1931e101c6b78163003a104c88b8db111c224d610b922691c3049c49f89348f870ff43e145358816102443a84e109aa21548f7886c864b264c1928bf9080e255c62243259326263c60683250a6a2f8c62b85851326315c98d93808a6b0c944c98acf159a263c22f845d08a2115c8a192d91bb2045c1dc859521d230ca192c993080e311429a8993131e303462e857b08ba115c1a78c6112ea315a0b1c3251326058c62e898f181a15ec00e80170036165c934416392f604bc4c9832502c62fe42048c4f11c2255e4c78c0d18ae47ac3f5876d16f614d65818be282c725ec206840b13260c945678acd0dba117422885350aca1024627898f12ae04d42ca8c5702c64e045f14325864a2c0c470416382c6255a192c8e112f608d422e8451081a102c20489ab17562eb46648e5108ea269c72b86dd1e12159419249a7881226ac6648e51134e08d44708fc320721fb495049ab935623844bd824f0eb632524d5c9a7046a23847e187610eda008c4bd912522b204d44ab824f0eb633f24abc45d12ad269e11a898f134e26b46c049a7a37a23864bd88e1080e269c4d88cbe934f101c4d38e3e91c3101c4c98c451746263c6b78ba108a2041407b89ab1c8a34847d688e10966358a4d8c409080e38dc016847b132631144c78d6f12f6117400d824f1b6200848929121263e34824d5c407132631144c78d6f08be114422b80f501ee3eec69049a18eda1f5c9dc45d5805a34320f4c1e90ba92646439861d10f125ee11a8993080e10244c889ab135a2684209897b189e26be0ae8e3692f726444d58993046a26b44d08413024e101c4bd8c45197e040c4a1497b931e264c22f840708ae05745f1863518c649c43f5897b148126b64c9898f080e10246068d791ade) (ReplayFast.packedGroup 6 0x16f41be404785ce011c1d8840d080e005c18585bd0bce192402580cb20a10c2e1be887685cf21dc17385e506f90b9e194887706160b9a194c04710ee088c10042e781921c5c1c6886683d300bc41441dd8d6a05e69ca8fd8808f115c22f80470c5a020443b887910c221cc38d8f1510a2206c41d929710e2179443a8fd910c6072c06cc68f0651011e02383b501b21c240ee874110ee05e443341dd8d36011c173840d08160ed406c87030cce1c1c43b83db10c1011e43b80c9008e1d143a1838e8103103420481e8808f21dc06481dd08be007400b84570036219c43082950102011c0bc85df0e8218ac43992690c3e37d42ba8dfe82f3218414a839f08be115c43a81790c56176c1be4179861219ac06487170e2a21941a3918a808f07742038867052a0a7c064869b081a102c00b87050e02199c1ed87410aaa153c43a885b10da011c0bc804b10ae0274268886a81030774203886110ce0a5414f887701920204023886887b7219c14a80c903ba1174228801d002e006c3ab92690bbe1a0c439852f10d6187c2858dfa810321844338295073e032422b80170102077422f845d08a2007400d83db07be1d5c93485df0c5621cc38a861f10ca37d46ff83470ad2016c1a28dfa87bf032438b874110ea19ac18483d70f8a20ec34943db8d8607746a88d4d08124a3c6a540478d36005c00d83db20a2011c2aa854f01810f6e2f4875686b30d6494543cd91b60f3426f84dd11e50f3643f836b11010e561e6839511d2138447543cd90fe220426a887c8777102c20480bd09990e5626c84d711e505f600e8017003605f21c7c01d002e006c1b8417d90ce49a40be8854871b21d443283090d260e741a3888486e314d493442d98b5a37720eec21d03b9080630a885e83bb0a3442e8877071a076e43a8499106e3bf410080c90e2e103420482d903b607741b8886110e621e4739861b23390e3600b804d0bc60df6308887086e3103420481db03ba218473a88728617103420386690ce619ac2de88f884030c2c100883909310dbe11587b6831f1a040c7436b89b621ea1a2c12907290b262c48694856311dc9ce42878e962dba01dc28700750a8e1da8438853f01ac5a540c98d8e0322137c47b2549071e241859c836715b46ad4193890a131a0c8c0fb121d06362c48b5e8193032445081628193063418c8699019206cc0c9895707f60b9c1da8fad0d0206420c9c18d063203240d9845f003a21a42f186a90c9606441da82b10ff618120c8c61111f906364d6818d118a178c30888ca82a3051428840c9819203660c6886681930b24064819301b2006c0ca80a481930b240d9845d0816115c20480c905de0b9c1da83b3075e071c1ed88f71186224c2af8685099a22ec477834d25a503260a882c906320fe422f801d019208c41b7845f003a26bc1b840c982a20b2418c83f9070a03241b8415182c606cc1a283df05920c640a891af0c09054622f87ff053e09bc0b181b3068a0fa422e801d002e006c8198ed5077605447c780ed0546064402443458e5e23da164c8750e52058a0eac1df10c106d61d7830d06d60fe20d9c163036606d20e3c45f08ba0bc41d781c6836b1c7438d89008367058c0d981b501b20b248778345117219f43d181d511b10d1638d816283ab17a42ee81d485931c6c47141d582c61c6c47d88b9113e23fc17f81b70c3a1bf44458818836b1c6c39188f4836706340b1871b11a106361e281630d621be44c986f902c623ec46c85e90bba227c87788ff060a0a6c0ee88b9036e07ec4ea878e81b3006c20b89491096101c2058527136100fe06c803f036603d400d80a9082e028a06cd0ef007f00fc0b186b101b20df410d81b3007e058c0c681d50dd9063643382b70d1625d400d80f508ba03c422884070e420b244618525068a029418881d51a1e06d416b818d11250df60d980f5007e058c00d84090152028c83f837d0a4a1cd446384d511910df60d980f5003602a41bbc689063b101c20584b6836b0d144d540d9836603d401f81630036233c18e81b50a4a02a40b181b3007e233c18e8525043603d400d80d90149086e34586bd06ee1ba206cc3110d160c7407a845d08a2101c00d80f111820d140ea82d71a1e0364448818d831a0f346ab919301ee30b20eac45f003a086a0dac40708161ae437681b308be00740da86bd03aa086e1c6823083ab03d400d80a8836b06cc07a801b0dce1a2c05441b383aa058c39a81b303aa06d442b8163043614a418ec73911e5086e18e81b3843607540da885702c606cc29489070e721c9447b41b3836607541be8162843707540b1821b03660df63988944836706d442b81b306fa04bc939437d836607540da885702c60df418e85290d163b64164437d88be0074372431d91ba058a0d9c03f02c606cc35881b303aa06d442b81630a521ce447042c9859223dc39088f285931cdc393890283670b240d98857036a14a40ea8163063a1ce444e421b8d3206d4206840b0dba0b7474b41b3859219fc42b81b50a52086c2d281d502c6101c1be865f166a1ba41c881b286fb19fc34c840d080e102c36e8fad120e1af445981b71b360d0445f872711850b2610d82c9117223641be85e9113d0df60ea82fd02c606dc2ee88ff053618cc2dd42c98df2075210dc1d5036a215c0b1821b081a101c29482c9272e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae435e82230cce218434381b704f5012600d80490d3a076c00b80470e7a1c5c22f840d0816115c04085db0c5a0c0c79f80d910c621c442f835502e103660ed8223053a266402d404983b6005c023873d0e2e00fc100829901020abc43c88630c360e740ee401d840206e414c401b802e011c39e81db0d3a1a2c206840b056e199c35e82a10d561c5c204801b106e3bf443c81c3085a1454430401b808e1a74345840d08160adc33386d903b60c2438b84070d2619bc4e3886a802f00fc433801d002e006c93481c90092011c0a1852b10d6103420581630dbe1b6406c886301e20d0443282b90cce1a7c34c82a310d903c602380490db21b7c371840701e1050e024804708ba114420388570a621a2410481630dc61b6406c886306ae03c60e28b75256a01aa06cc04700921b6436f840d08160adc333869f0d320e5422e845101363b72024c0d901e2007400d801724d200fc433845100d2019c023873902c622340a18863013606e40244143807e219c023845100d2019c1c8817b0a6a19fc0a1417b808e1144034806707220abc1a092b4828700fc4338047081a101c205829f00b6199c1a086bd10c903c601f8867008e114406c806900ce0e4414689c5071e49cc37689070cfe218c38b887916721bbc1d188650d56050a06cc03f008e103420580f1051a219c1c786990cfe08240b1873b10f20c0c1d186671e7e1aac35e88650286218c18982d7041e0362064c0c910e103662058047071e19fc10481630d32103414683031e7e1cec43c803f10ce199c35583a30d7a21940a1886306260b5c0d8801d0036005c93480d90df6214c3ae88510f262174155830502f60f5c0fd885b02fa076422d4143868220bc00287c10c6a49ea078c03f10ce03c4023818f07221974078818f041207340bb8143055e011c1c888650d7a0e9c59c8d5d10b619fc43883a1104e21d2157c86504460a5443041438682050c02380f1031e0e4437786b70412011c078818f072209740d88341039a05dc00e8017003649a443c80d910c649dc04d81b910a2214c42a885d0f261d7418388ec831f00fc1048163111a011c206840708160a6414f8f3f031e1a2c59c82de831f0a64205803f0412058c4468047081a101c14f8f3f00b607340bb80f1133e0abc33f818f16720b9c45142af8532102c01f8163111a011c2068407053e3cfc02d899f0eaa25d434382af05ce229c16d83a1104d0b9e1aa861311690b6e45183a7111d0abe45b835511510a861d1839d118507360e68209839221ba0e6c0f1007e011c20684070816058c0e68391111a3cfc14f829910cd07360e68209008e103420582af05721af41508666855f0b6c15781db05be0a6614c885e85bf016c42f834310c90b6e01f8407053e036c58d8a9f00090abe01f8163111a03c4104886f0266035c023845f081a007420589750cce1aac12e81b1046600fc2068409055e234c45e83a906561ec4427842d0c36187473988cc855f21941ce832b0f661ec43d0884f05b6218c17e8341055d0b6e01f8047013606e40be88790402353c17a86fa839b082401f80470d4207340b182db163625d43aa41cd8d421ccc0e642db81e200fc0be809d06d621ba104c0470d1619fc344801b014e236c935820911e6133c475420989b60f4a0a1c0470d16218a078c047028603c4344867f079903c6104803f028605f40cf8b1b008e117422b897510de215c43c80f101b23d4459340f1881a102c79f80f10ccd082643781c902c5076e01f8866839b00fc47088c8839300fc39c8866838b007400d801724d2011c22e840d0816115c4ba866710f23d4406c8c348287011c00e8017003649a4935837710da133c435403f838a011c0a1886b0d1200fc00e801700360c742929269039a072416f897a839b007400d8017039a011a0e4c1c5008e050c4358689007e058c1fc82dd063225d443a871f10f1071618b8046807f11440e280670286011c22f845d081a0074205801708ae006c146803f0e7e1d2c1fa83eb060621ac934887910ae1a2406c80f10cce1a745838f51039103c622e801b0d7a1b640788bea807f0a34023803f00d60824344897503b50a8634c88748413050c43541c5808e050c203840b10d61a2429584b682870714023840d003a102c00b801b0286058c104869b0d6e0ed416d926905421ccc333867f10e90b6e0238209235a21b41da81430d6e1a6c0e2840d08160a84333867f0547134443a42a1807e011c16e806b051a0a5c1fc838710bd08260a181db82c6011c43c871d250621d20a1c047003a005c00d874b0e92050a0e4c9911795036606c82e6838b011c00e8017003621740e282a310f207240e6c74b0e920dc20e4c1630e3a21d42f48868838b217422f84570392071431341c985b6072418a804708be007439f898e8393117c22b82a10c5607162f0886881b314ec29e83bb10d9011e0e4804703b503260e680d8808f011c42e88770192011c100830d052e217c1bf8b7f06f9032643b80c90e2e072443a886304120d1c023885d052e217c0e2886310ee0d341118864871b00bc65143478392076e023885d03b621da194d0971d4d0c2e011875e836f217443181b710e10b9e2a0885a8403217414d88668393011c00b804d0bc60c2a023c877008e07241008876839307241be404790ee103420380470ca2) (ReplayFast.packedGroup 6 0x102c6c1440d88de167c63e440b891211bc02e8f070ec215949da43838daa0e0a1abc09b007601f45e7824105b64a3c60484890c022d149388357180d102638285971e8109e613c871105550b6e120803b05b6465c7fb863508de36146a183f98aee4f7217ec24b26e50b6e04d837c807700ec31f8c7705b60bf41208441058634d483e90390fda0fe45204407826a097c858403b8c7e00c41208b0d05fa0b6c23780db08820fe424887ed207241f469a82170b7200ec5cd804f083e353c061849d09ee247c28884bd01163c7c04e8d5122963d621fcc8af0b0615bc232841307f235421fdc46507f3063420d43df8bb618aa00bc01711350f6e00b87a486b7005c1ad43d7802e11b21eac017268502fe00b80be87a7005c57540af802e02ba1e6c0172581079e00b81e68777005c21743b7802e446a1d4c017260d0e9e00b8f768747005c74c43a1802e46621cec0171861070600b81c0872b005c2314391802e3a0200fc017003d0e3e2dc8158858711042dc821705864a9c20f809f22450b7e382859285b7026c44142c388823a22120c2df0482057431a8d6d2042057403e8c791a7241f481c82c30c7635ba120c2df04820e3c3ad82db046a08fc69a81a712690b6e0178c6f0dd509061c8815d1aae0b6c12042c3805a11bc3b787d90fda456474582c3084e124429f825f0b7e39fc6b5424182ba01f463c802d048e11bc69c8021048218d47838761207235b431d876d0fae1fb46b79159084e0cf409a853f1ad21f246b54391871e00bc31f805b18ee091c637438f8c7e352216fc09b11060df4810837d18022c0c5e782df17f50df631a8c0a86eb16fc7a3436b97d6412a18ac25900ca083c33b83751ee901a60d380a108aa0934714831500d10c168e2841085cf083c2ad4069802e423c1288677034e01a480684551d8a0edc7fc8e81211105e63b1909a8137273404d89cb02f10a863f6833c81370dac3fb836b01b20dac04d824d0142249c22790331f01026e1b582e7060a0a843fb809b063318d46b6409b81b2026a0a1c2571c5103661268e2881370df428881430c6a03641be85110c6a358427681010632362459580db049a4164050844f08a617ac7538d43041e069c7ba8f89201a026c1f0909a86fb18d46c2437784a64d6a173c2e713960dda173c30506ee18d4640902104e218041738c7486ef0c1437543718e0a458218bc4ef228d05f610b8f3882f30c140be863f1a9631dc3fa8179094235220bcc1791a9e050c6a88343062e34d21a1c6471d4d05f618280db068618fc5868c7706d6119c31a8d5324224d4c0be801708ce03d42b08e9904010dae31f83051a9611bc63b8d490fea0dac457849086d71fb43f587cd0eda3a9c745924f1a690d6619e87eb0eda4ac21abc7eb067905f66a7805b0daa119c6d19211115e34d42d28a4102fa207c3f643558aee3fb419e434790621faa1a1c2fd0a220c1431f8d4b18ee353c02d84ed0202050c6a883190657104c18ec60104dd0c66368857d1fd6290218bc601005a11bc27682171f563ce412f85a51d161dbc3b687cd0fd610542089369000614347414143828a050a18ac6531e790c3e1de8ee505150c365b6823086131dec8514305a2aa237a17fc49d0cc10bf631a863f1aa50b7e60082df1d4d0bd612c812b0ac10a7e00b829f1d3240ca173cc7d18f23a9c3e7863b0fde320c95f8b0f18fd0b9634e862285bf191c6528c0885bb4a3c6a04085a296021216dc635204235b215cc4f523110ade3828940856b042474742a398060a8c3ad8d3a85470a8c159c63f1a950abe276851085474084150c6351aed0a7e2448f80853b0a1481186011d6200549cf4299802e022c00f427b8216468a008c2b3056a0042132c14508fe03fc8904233825a461c27d8200841300bc6504201802e022c076915302e641cc86441ff805a11ec8988003224907ee2618e1083970c3c0e592d083bb1014275906283b703dc86e8b7a83b3076407b8f0283b33c4c28841d5802646fc7fc41cd887a47ca0e4c333021e47ec11941c585fa0d620e1c34f1b5906e603e8dda836f01f40c7c63f183d05f6121860e82f7040c123805e82f34c642884171820a1f0a0b1cb930c7e0c0a0a1c569270103c6016923481b3398c7348cd71b0e13c469940c985c63f8a040d0430009012608a816c808f099401fc0232225007617f81fe80370cb48284017802e058c01f804710ce006c39a88750cfe25d416e92668037005c0b1803f10ce1c9443c4017802e00fc023845f081a102c22b87170e8e1cf40ed801b0b7e189c024830901020adc345801d10f226441d180d907aa0cfc07886670d561af4216886510a20d0c41d885f0cda0322078c2e516d64a141088ac51f1103663e08efd0f8a20ec0ed83a300920c2400d87170d26190c30e842c803b02040ed8047007e0072040c017008e1cf443c8049003616fc0ed8017008e1cf438b83a301020a6415786b510c626440bc408180921c5c040886301b2214441d8fd881b3076c1d180490612006c2df8017008e1cf438b899110ca10b47ec934b0c8a20dc1aa881710be170c11181d48103076c1d180490e2e218c18483412695012600b80470e8e21d200dc017008e1d1c43a88730d3a006c02481db002e011c39e8717081a102c43c886310ba0e8c7ec9169107e0d544cc879510be)) (q (ReplayFast.packedGroup 6 0x9440d38fab201a09fc78883d7017e494214ed045193106f6300920e823700ec08d9021005a41d431f863b065637e208dcda3204210e48228cb8801f028401d811b037a003c31a829d0141003e17089770c6a00b4007857f18862fdc966938120ea1fb409a8c5f1f0614049e384d7186d0b8631a8be0837b00ec31a81bc8543272479c41bd837a0a8496687eb0eda3a2c12f857f270204d40169075001e085c31f82e104ae0aa2170cd0b230237fa150c6350b0a0a820dec1bd0c6a15fc96687ed1f0618fc65190cf26ce0b8465884ed08b910be8068ff9003d0b860898c708237028408d84dd0c6a0a768cb863f1851046e08d846722aa07a208dcda3138a20a44e2802e814300ec05082e108c610bc08d829d1fee149214ec03b0b0a11bc24887eb09ea12247f3829c8a570bdc178816b1ea90a762448bd7074206de22a9270823700ec05082e108c610bc06d848d036e0a7423284412422106c2d785b502361e5a294c6f30c510a76246858508de12443f587e70fae310425e82b1084a2fb403e85bf0c020a1414e86310a4f04d4379854a836f123427a8fe7036d1496620834f17ad118e01d80a105c218d42178ff7188510be2c291eb0fda1fac3e6876d1d4e2c0c5e8938116f604d421744519bb22fda217cdd917cd10262ef83bf20a10f3e23483a18c020e82170c9cd0141059e1ab8413079e016a09fc2e107a9028601d80a102ce00b4204857f001e04fc228842f0a4a14a429585931c5a149c231452b805a003c2928529091214043008271161e165c92e833c8a530d3c19e8bf50fd612243b687d724e23a2c29c846104be16fc7a090850c511496228842f031e14942c9857f0a4f11044c6452588a210bc2bf818f0c02110413793ca88c730b42318c4088a300b40078be7069e0cf460c87eb091214043b687d71e823a2c29c859704be16fc73f413f82ce00ec20480a108a214341468635005a003c2bf8bf7069e0cf43488c5f0fda1fac09f85010eda1f5c745853903be09a43cc881b0b32147c8d98c368a3f090c36a8107103d145627491b28a1b18fc99c450b8c6a310a270c24b066648c2204c167014200ec270834f256631643f584890eda1f5c5bd915914862fcc09a84b90a0210242b144e1814225da143d1591d1604d412f888901e5059e01d8287014211bc0b384e1214e1fb47c1863517c218fc5e986011c5a09c45ea92150c762f7c5878be289c311bc202803b179a03ec276863517c218fc5e990a70fda1fac7c1809b0fce129c2fb82b117c609c45878bde82cf138401d82870afe0284237807d006218fc85387eb0fce059c31a8c2920462e0409a8c2723c647520b3c46f214e1fac3f3807d01b62fa431a82b11852309c0189023050a046c246844102ce05a48288fb51e3e0212270c287014200ec2708bd1085e2f5a270c0a109bb01f426ccb03031d114631a8c1a850f02845ee807d04b318fc61240a18076114412c828708ce11bc2209201093a136431f80a089b311049008467242216d42d784f101b6272c31f84a115ea016c31a84631a16131c68444cd8cc6016a143c25908a200ec2208189050e18fc900849d08ce11bc050c0a12632016c36a810716e10a1e2209201093a119c90885b50b5e15fc06d863f139631a431a932719461ff43f382b1099a328212cc03b08a2136431f82591d6a137498c84e108c6090c36a857f0a160874143450b8c7620a4209831d1bc1138602d821d0c9a18d470644dd80761364016800f0afe340410e87f71a1e136e12186d5050d096612c8d8d043a193431a8dae84b300b4007857f259a4e0483a87ed026a3e0c26e84e104b2136a270d1811b29137667687f709b7135c33144d98c7e136c26c4287a0b209344af895b050e0ab226dc42f09b610bc64c821d0c6a193465e44db80fa00c431a8f271bc510be2d6842e89b315fc26a8b03259a32143f68f830fee321c26bc4a304ed1356644807d1b1913466338b0319e112d628f935284b3096498b44518076114406d84b508ce110490892010b5e16d4050863f16c24504263834f1bf1133630082fd89120e7417e44c789120e9c1ce8ea4896b18fc25a863526ae377c3278e42896b364c10e824d277e4ef2228c03b01b6114425a84670882028431f8c9f00fa2d8431a807f1bf512d69ab8cb900fa18fc6ef4451991e01f422844998daa119c900841d08db12742d28f3704ed118e61c905f2429117e2758dd11871117636a8f6888b7122477a8f5088af41749658faf213d114631f8d92887300bc31f8c9e885f4b340128f0a885b04d484a440d820e160205bd35905f2034c05b42a199aa00b49c09075054239a21abc3cb23290c463b68c3885fb12245838e9d07290ace08387bd25710a8e98a900106224a12150c135026e4604698409b80ae32aa01dc03b05420acc01d809b05450a8601d82a10136300c0ae8d6505fa0b0c69d42fd807635cc2bb82a10136300c31d8d790c6a35dc10e907d0ece3aac1388601161e35d427582b505fa356216dc4412422107c2f7844f095a12d42e28f4e85673fdc6b242a180760aca120c489073900ee01d82db204200ec16d824100fa0d5c7fb82a085bb15bc78342a18c0210bc16e802120fa103481c82a108590b7663a8d3f05ba0cf42448996885f11bc11a8245048e249c69f8d37066613dc288442da51e) (q (ReplayFast.packedGroup 6 0x11bc75386350c761f2c3e7876d0fde4da42b2856f0ab60d0c13a829a8687007431d8ea70f961db43e787ef26d215bc2ad86351d160d0c12f90b918c509d627a821d00fa0a341818be117c63ff41fa90b9106a2a0413a85588ab701f45ef8dd518c115568418ece85bb00745eb928f1881070e0c7807d0022063c00e81c308822f5c00e928f18820b742a0ce070c76311216ec01d0a15070e211801101422bbc0c74011802205740c7401185ba161423784910fd61f5c3b687ed2072063c00881c30a824a3c745915916f6290c29c81350b7e12e412f817b02ee036c10e8ff70aaa496c11a855b0abe33bc9b993ba8abf140495193c716660cec04884ad2306417488a455b99f24e9c61a45559b4237147d98cf68a83161423784910fda40e40bd817701b601f42208ad5190e3c742a084f724b6319c11a8115237646cc2a5d3532421150603e8c8e83870a342378585092213543f687eb038640e43b6915916f604d46788dd90a0236ac9e38fd324b50d56276835485bb0b740c7842303e600ea16ec4230076063c00882dd0a8236ac2a58235166e0a34181821d067a1fac80c876d0886407c745454b80220cf494787ed1b5a3af481c856b19e115060c7801105ba108c01d8011166e063c9478dad0a7b048c1b7895885bb0a3426a401185ba33ec1228423002200ea1fdc187018647921b8c12103350b7616e818f0a7a01f41b8802108461104122863507f63354264803a8a7b0b740c7802108de091403e8f251e0d102e9598b3f0fd50b7612282dd0846102c01d42dd85ba0914008c18f005a0084029828d080a01743b4876113421e343b687d700223a2c8ac85391486097c1d5869703be02b485c90b707d232b4134879910361e9c2cc85c3058214d60d181be89930a34181821d26be188216ec18f00fa063c1468303043a0b74220863926be06b4221826d216d0b7610e828d0606008420a82450c763ff416e8cbf19760fd485c82b915021f2413ac2750d4e4b3a20ac6351979063e0c7863f082a0074607801d005e3a9c5e9850d194a191c61344158992063c011863f005e321463786350c76184c6cb8413082a18041378ca51b29149e8db8c9e89931d6c0c7443985721f2409193ab02aa132205bc121016d0a6e8db8bdc831f00740c7850d0c7e063c31a829b1bf6365c1b8c02108de0dc214dcff70535102e01083fb88de413a14dc63f031e18d46f141498292166440d877e831f442431f829b031e11bc2118c99190a008412282dd1e0e32842c185770882104c1fd8c9e85bb11bc16e429b831e007431f910917a508de40a8527204507de0fb829b2486013a0c7c237031e3fdc82a928f0c7e36346f080210815063e11b801d1fee063a14ec489005a1db43eb807522b2097c09a862b215e3f2211bc29d0a6a10e46ef8dab004208dc947840b1c8110e6016846f0c7e05845b08d9320fa1d843b687d700ea456412f8135251e18ec6fc853d08250dc62bb93da853b18fc29a8423251e0dc46c68de100420cf43f69039166245cc14e8d0086e3110421c83708a7b1224382883d0c5213742df90ad0ac50dc62378d95091215dc19e84f70fd633b43b687d71d7a14048ac8a4306e24f2a048c441083e4d4c048905c876b14141da4535803a108c050863f184a4a3c613833d0fd61db43eb91590a7204d42df908706a514a63ec880b0a51101e016876d0fae01d420391588a5310ac2a285bf0a51137622984fd20ba484221cce2320f90436086908e876b0cec14343819f1a32121bac24107010c3624483a70c020c321a3c57f00750bfe1a392be853b3af401d427f88de32ca00ec01d04fe04b423480591f1a108c050427f9eae0072115c4b91f56069c128828304fe403417c83d724a1020e067937d1f8d007614e80590846003c08f846f15f63adc067844f08aa007490c87f7043a2c1c80c8fc706de004c01385a7033e443c05185bd0aca49cc24885ed06ea1faa00ec0590846003c75b8455089e033c08f822b053a11bc00e92710fd6124431f863b0aca2c1c2248413033e0ed41f9909b07da085c5479050803b0164211800f023e11bc041802f211e00743f687cd1d4e18fc642401d805e0072068c44b09b9007631f801c8107034402c8423001e047c57d822b053a18fc04140d180b2108c0078afb023e08ac14e8439173232e4885821f25dd020e08f8c99169a499488580831a023c9c91680d11bc2004c02d80a502020bfa26ec57709463d8a26cc4ed0daa3df214ec29d00b2108c971800e853b18d402c8423001e047c14e8b1309b200bc75b8b9f089e4bbc8b1821f041a436226cc29d00b2108c0078635023e1364414863f1d6e113c22984dd1d4e423c6cb44dd994a17ac6ff44d98c7e328a14ec05908462bec007411b9fde3e3200ed1cf193d003e05082c300760a74050800f0236136419e902109b21fac3b68e8b04be30e43eb857f0a7216fc0ef801d042e06c429a859709ba26344a5833f05a2178c4b789a50ce2430200ec4d90fd615fc3b68e8b0fae14e40ef85bf04be30e410b85350b2e13744a589a3067e0b4400e896e8a6b18a438285258c7e309a26ec59707fa059c4c144d9a042135e26c84638c7e2f4a1acc46b07450a76050800f0236408412c411b82360d64810829c83c7005401981e3039d0a766d180db0c7e0a745818ad90657) (ReplayFast.packedGroup 6 0x125462845e7a1ce03b22eeca75130d174e8fe92211f351726045934701510c1625183048ac3158495f434192a20d044a945c3820220c2176c7671d561e1c3b087e7020a050423f82ed21ad16ee3c287830ef21db48ed45a7800e44822cfcc6b05f1167670192ea8b330f2c98445839bd213c468142eda2a20bb22c0d1cd24a115f62098df11f3a37ca087c10f019e1bc487f8e270116443c0a7814b059a195c97b85d305f10bfe07f82fe8ad711c423a8cc482f3048c06784fb011648bc8a98a9302f115863f68f8304d10b3e0678fe10962048c16781cb0155156e252849f0f7d154e27680ff23b10d2e0678e2702161bc40a7834a8a5345640a8800f03ce35f2293cd7b21e23972292c4bd0a5113de227927083cb11ec01681e489af420c7c944b7801e0824629449582022fc2231cc8d196e110e012917882a305040a84209805a0822211c69703761e2c160881d0b31102e07f8de487af37cc1d5cebd1a090dd692d8fc31acd0c268288b3a84ff359c8788e3a8423022c08591008413492487241e7805a003c8788b7b1a55079609b830883b326240bf41b7820a44ca0b3c00502ce4cc46a6401d848e08fc02d400f802207648cb81d9001e0574008842303ca00ec067902d00260fd410481e701ea00740db93c9251e18ec5d1853d1c8d06de00781d902ba004421181e5007640b4067801307ea08240f3801d042203d4887820f1f8e00cc01a828d060624cc0db84b720de03f424a91531a3908261468303046a091c5bb86c083cf00740ec842303ca00ec008902d051a0c0c007815d00be1d8431d876d1d16097c85c90b71746110a0dbc0110846079401d80cf03b240b400983f5001e05742378e09251e13dc0db401d8022108c0f2803b019e0764816801307ea009c1468303001e057403e801d15be110c13f8cbb0c7618d429e8cbf197a11ac2c6837483cb003c0ec815d00fa08240f28105020603dc6538e090816343a0f2c209001e07640ae846f03ca079c95987ed14be40e409a813702f60f5a0f3c209001e07640ae807d08de0eac65341e583b200447b081e508c6003c0f38235128507962318209001e07640ae81e51c11079e2318209001e07640ae801103fe250c1468303041e091c5bb8d0f034e3e8c8d8808b201a3fe40f344638412003c0ec815d00fa11bc653827d197111468d884399ff20a6213ed17d02f50796669817a83b30764161801083b3076400882170c7e003c26b80cf03ca03d413e8c6f251e378475e8d0101fa118a13ec235048e09f402d41e589ae0764037863f001e1d640f28ddf0412016c123805f0ec21db48ac81351bb2438c2c584f51e82122441442098a1e00420f2c63f001e07640088217269211420ecc011042e18fc007801d08460794104913703b2033c9778525193d076601d81050206076402d420983ca03d400882170c7e003c2118439019e4bbc64c85250412149c02d824701fa3edc7ad8c688a4f09f499982352579149608480ff185510e610b803b0206118a104cc9f1606377a0f2c0110586004410b863f001e11bc202842309ae033c9778c99004621148da89bd093a1d84303863b0c6a389c209838d18d2079429384390411135e00882170c7e003c211803b104a05ec231d34900b5114602d82471e090eae6cf817a83b305840ec8b610756327a108d28f04210fd6168812101450f5e6ec8d0e875700c404593a105c10d4e2308406867b042402d42e1866e460c96d42dd820a040c7124259819e10e2108c10901fe06de6578c34815b033c0f0400f8c6a08440db800f015a00742c29381026a04dc2284211836e007417081b7003a01f428641b7801e06dc89b8010836f084400881b720420074056802d20ea1492108c011204206dc00783f50c7e0d4a0dbc011204206da0efc48909ea0ae42c486e30d3e3f3205fc2d1034e1804127901505964894102832d1e220f5c7fc85c9015e02fc060400f884602b40bb800e8293460c20d40e780fa00c40d39095268a3db400f80e7200d02b60a48011204202b20a4c01d0c7e154c0a480ad084600ec237928f184e122427a858b07ea3d049098412836f007426b4149803a09640db8211251e02b430d846f080a0cf43f687eb1f061f343b687d71d1645645218539075612fc0ef82dd09460344208809b02910b7619e87eb0fae14e42df8a4309721db48ac81351d16097c00e846b00de004416e84890ab60e743878601244a40141d1901c842300740db8011084600ec056821108c511263858448836f00442dc80ad003a154c31f8c25067a48443f5844f036d154e00e80ad084600ec008863f02c22aac8fc8bd284d315a42a94211805e2abc55891f8815b108c01d86350ac202b4108801d251e317c565853c842300742ac40ad80221584108801d0c6a108c01d846f080a316c2bb84910fda1fac3b687d70ad64a3c7459159148614e40ef80ad04d115ae008801d10862f822b1c4ed1d8d09a61d5825f051a41c413485f70f36026c3c04561803a14322afc4a5093e20222adc4890ac61184318455980fa2f821fac7c9057204d425c8ee322b10d0e03e8c92829b053484a429b80fa32c20e1c70d0c51063e03e8cd4814317c48ac4011803a070c008818f0846028410e8aa7051a0c0c31a8c1b04eb40642218a588387070c21180110142063c03e8025003a)))) (q (q (ReplayFast.packedGroup 6 0x73401e816f0776397c0d084eb020a43540fb86110f15006e048801b18ae010c03f8567188e18dc62a910917b600b425e8477157e2aec067808f17e20514872881323a9023e22080510c021104106821f011e3c4479a90510e0e02ba047c0330296005c04780c1253a125c20d841f0452113c1ef40438036311c04884bd0c6e315455f8abb180a010c5ed80f100ff3fdc6284043888201fa00dc043019e3fdc2208091095e010c00d9109016a0524058804f004e38740a78db31982392c01082650216348a0a7c04f002a12f40a7893b23c9053e02780271c3a053c3b0911700be36f407a8109237e00120a7c4770eda1f5c21585bf0be61a9c1898cd121fe4394697410b94f2042c71390f3230505261728b4115ce2e9c12f908a816b2b8c59e8ba515e6422a058cff70122010c0ab801b0162414422080b52422107c227845508120efc4dd85c50b22460c141883c816b17942ed89bb0b221c1c30740b188821602057c14f06720f0a00dc6371022393c7338157019e12f431b8dc100422ef45e084410ca6333c016920d0ec21db4745801b052a0a4c0278a39009b00d40198f348037370401084410ca6333c90687610fce2ef45e0804d1cbe13ac2b382650a8e34b409a801a809b110477c858f0cb9006e10f92510422006c13d40439fee024426583250882010c9af80af009a4234013893b16762cf40108644815f02442658325008607b401880af016211049af92110bde107c2fa84550b9a1a0c18f93910d5102c622084cb0122010c1928031015e12340f6935f0b5e3c7c144907b016211542ff8148816318ac2f48ed0815f02c48114043864a3fdc02180b50b263c9c0e180af05ee0bc20e1c2bd05762c6c2b99268815f12bc05a8593015e070c908844f08aa032c82883bf0bd217140e8870d2305070e25780af043e16bc2ed80cb20a23c440e19182815f087c10684410836107c22784550bca176c31583bf05f202bc11082268997024432d83251fee110402580330996014410f90530b26197c24e864713761a64325465f8882107c32ec5e51375196e22086538062012a192c6371b82445c7fb83248ca300343c5464b92763fe2178c2f10d3605cc0e8464795c62c6c8248bb0864b1d9c755876100a635fc72783251cbd19165718b1b176211fc0b845a19afe435c72f4543a552107c22785d71e5513de01b84410bca177c5919210896b014c6468ccf096a445a171ce4b204e332a0abc4cb05c6055a25ac47d0e2512be11c823f182912ae09b8fc489333b0420f43dba41618243f0438f887e38521b4c4b309560f6a1a0c21705f7033c30b422b88ce0a82048c0910456003c6f58635234e37fa150d21105f64aa2115c63f012105be2328441083612a490885b5095e4bec2438fdb2349024673280911c7605bc1158f57005e33346f98c530c6e398c11f858f234e39343008fb70b421274929422b9be64e6c71d816f054200bc66691a71c9a0d046df92b10ee21f6c6668e4d005a11ec5dc8bb70456109a1a0d1a71c7605bc150802f1c9a333475387cb0eda08cc29442a19be600bc629823f0c6e398c6668c53004601743b0876d234e39349e2852882df38ec0178e5d06820da40b78e5d199a38ec6f991a71c9a128c1c78dbf042e4ac43b787cd05410e3e72e82390c0248b461a86d51c9a128c75387ad0f961f4422592711d56150c28c436986d205be0b78e6286d338ec0178e5d0682333472e91a71c9a0da46df92b10ede3e0c6be8e5d1c76128c2bd827726ce00121b4cccd1afa38ec251857b1d4e06443e88d2b1d564c6413b8c34868338ec6f98c5303cf08fc7b940919fee024457d81e6850f158c0c2851883cf39746f984412402368c6df823908ce48442d785a51afa2ee45db84a1186a460c2bd84990a3e1dbc0f385f91cc5079e5dc8bb7234e01fc7268ccd076a14a2048ce5d1be602449cd8df318a64424666823f234e1104726860103ce30d436a810900be1da43b0876710463aac27b865883cf079c1c78dbe83cf39941f6847b080a014c88b87610ece1db47558e8b22b2097c09a81c91a5603fc09080cf03364b942b291de812337cc31b809082df18dc6f940919cca398c0b78091058637cc6be8c35079639746298105047e496c3b487bb0daa0d94191836917722edc12e836b12be0d04045865b2036495c07985b50d12114c210416f9cc639746298df31afa08fc92d87610eda39940488ccd176e469c2208e4d1d16079c12f8333050e114c25a841c812311040188f6f091a2ee45db860114f22054142909510821bfc3158645083e176c02780b5016202440b7464597722edc8c14643890a02ec1d3462d8eea04621fac0cf07e9188e08a89248c3b003c6ed456b80464b5a27fc94711ca18720f2c0fb03c9137627f84dc861b0e8c18642dd85ba4be2264c441099110661d491f8869b11bc2b5401183620042005c05500150c061a6830086b700d41ad42fb88320bea08cc05502311886617815d1c09187614989628c1f0a0c3144605807635c22f8c313019e4792109c04d04263fe219ecc21067a37a22a2d2450a8905460a891cb18f5025604a857526c502ce059800485bf1d5c16f8750812f025c99a457d8afa37722f6c0231dd117ae34f92ec8bcf022c2f34557a59e4a4c2ab884c892b125400245e987820ef43164495a58a) (ReplayFast.packedGroup 6 0x52e257814b0c6e08848d38c551afe4d546964221844228bc6238d2326aa18120a5c02f09f6052c12dc43f1d76454c2d1414b895e00bc110814b093a13ec115cebb22a64d640b9422982da05445a48910844334f460a85d51b65052e2d6917703d61f2c6028311188d02be017800b01223d5c0578c5719a2008c90687610fae18dc73391a7204e3942026c58f209a013480c40af80163d5c01780910296085c0578bdb05f63d5c62384b7204e2fc405dc7df022213ec3ba909d22b102be10b802f0c6e0bec11f8217015e088405d40af804601743b087d70b1e330466780af08ee3d747db84250b4a12742df812314ca418435f92c281770014011823f00ba1d843eb91ff204e2e945d38e4f1a4617f405d8111019e4eac95590ff05aa4192110cbff093a2b4c0f5414b80163d5c0a591a71e66052c8d3800b1eae12bc0178091004601743b087650f9e08440028637199e37048ff822084231d943e78bff093a45dc997414b80163d5c0178091045200bc35780231eae12bc02e87650f9e1d843eb814b004612bc02e87650f9e1d843eb800523fe409c6d982111a4508a66238bdb145e30520a5cbff093a45dc8138db2828b128c869902680ff13ac2b484710c023d2c2e5848504be189c7a286f3004e1512005c63f0016006c048807f028a052c0f2ce2f0343469c351414b9c72052c65b91090d45052e3f98d66828b26cc71c8e2f0ace051465b8e390ace13ac06789f9229a04d43788d1a828b499468d805703421ff42b19382821b3aac193407f80fe043431b91a71cbd043603f802f001602444d98145021a143c002410d847a1b54086814a828b05148d380c0828b26cc0a284eb234e079411c86371afe164c2b381412632094c0b68a2283cb100c69e8dc10c5a0c6a0a2c005047a1b540a2814b98f60f2c98590410566052c0a84145800a04360b78637271501fe017801b012201fc6658e4b005a04349248526821b392c0868209069634a2086ce4b145e36f203fc02f0016024403f8cc1021a18140a0816f000a05149b38db2828b181411c82532632348c0b680fb0256273a086c14524560014251814f0ffa170c0868d22828b36cc916800501e3128c8bb9031029d01fe04884eb005e100c005801b08ee098403f80f118f615b40f2800504b6164c05784a305a204ac0a28a5311ce182c30987e083cb31ec2b684eb047a1b5422e810707964c2c402813502a21eec1b28323261903c623b84eb08060154016822b0452001455182650ada050407890f109721dbc3b987ab101e17dc2a4862f03ca4c641658fa902da34b458092511e2109966bf8b1f017d08a620184eb045605bc6bf8b1f16360caa03fc4eb0b26159c1148c7b08c6041c07d807e845311dc275840300aa08a40028253263205b40a8852914461dbc30587aa84c30244275802f0016098491580050daa128c2b3814f241627043fe426188ee0984116c055005a08b2130c4eb191a009425185672386482c07a86d5223e0192116c1dd0c12079a114c6d503cf00b402a8477204e077487e83268217003c61d400b8c7e002c048810b005e079c6238bdb005a11fc02a8c5104521f2c3fe84a303ba3f54193422b8c5a3f92114cbdb2626311a0f3c23f021600bc00580911f861d843eb82e303ce042e005801b0122042c71c41a189d6051e8f391091c79042e61e823f1c5e08a465b802d021609fc7438374821730f47178477045232dc01684eb047e014c5c8822b1b52008488b87690ec21d9c3c687bb0eda1f5c95791e702163aac74591590bee38f4002825d04be098c130814702121b5415a8f87045a14fc19181a108560d941488422845713ac717856703860014085876100be03fc067822a8217014c3b692c7255e3a2c8ac8d1b0bee042a115c1e11a3508a601886371e4e38f2113c4190d45035606a8f2c801718fc00d8091071e08348d38f33005e100c2578fc30ec21d943b387cf1d5602d42758227096a11fc00584a30b41089e20184eb096a11fc00592c71b82088669682119d2245da106d1a70c05006e31f801a83db3bbc24c419381d2064a0e8c44f255107267ed9118828b3c5c0a280a88387042490e82b482df050498540b3872602ca0a7c4eb0ace4f520a5c0c3057e3e920a4d24d0009051676080a28217097c09a81c8816305b40a8893c8037006c11580b0818318dc66740b58c6e397a058c01b15f6110400d9201093a39dc2da85af1b46024431b929d031202d428385670b2612b4060847f0162360458f8b1b1afe34f430284571f9608e425e86ff14a6042c36386d50e9e1d4c00285d706da270c362410b89d6144c54887fd0d7a1aec3f388d702a24752060d2010a0e164c2b3929d015e29da05ac01b01221104900929d1fee164c7258d7b097a15cc4ce40b1828212849858004815f12f4660408f9fb60e5203fc005263231b200dc2c30035010e22085b9042e17d49b6913d1fbe43bc2f8828305b5006e31b8091095e006c8d38dc118aa0084021920d0ec21d9c3f38eab00fe3fdc72f407fa34e471c6678037088213ac2b382b5000a033c090861700fe25e44908fd680ff159c23f8bbd178212e478b91d5003e443c09a8145035e179c69640438c6e469c62a84411afe445c3b08043199e0a84227846522be397a021d1170ece1e1c31b91a70ae600845de80370882)) (q (ReplayFast.packedGroup 6 0x363a05dc05509464afc2b087ed0c12475a041c0910016012405d922d010610fc08e40839eae043c0418de91bbe00bc64f93030696341a041c10f0826016c36a856909d63d5c23883031d6e047c067844f08aa01940419089093a195c0098035006609a45498f3505f21ff40cb87e7026a17a431a8547097a37b208ec11f019e1ddc032410f80b63d5c0078ddb1bd203c46c740bb81762bec6ee40bb805e32749c180ad9eae37c436a80f103ce36441c78de68093002c05d804900ff003c0f24049815a02ec048847100fe002c0878049023a1f8c09e90ab234e18d46fd8b151b2d04f68d387f4823b3fdc0078de90c6a37b408e93451b1d047623883f8809315bc02487e3087a0b1a024c00f0ade00ec7fb8c9b028237a42c98105127a0124492410f801e043c01780d51bb5043e2388173027a05cc09791a70fea04740b6810f027603dc488413d8c6a051c8d3813d1bc505ce00784710076326c6ed85751a8a3c349aa8245093a340c96d8d8e81ab469c0f440ad812202ec03f800b082602b499d80910016104c03f80bb015a003c61040ad82e603540568157a18600dc21e82a1089e07b421940ad8606033c32d80ac82a318d4651410f8c6a342a056c00f1bd22d5464d8569088202b468180ff258e1d843fe805f0c2a4bfa056c121019e02b40458157065e46fc1ad8ff920ce155206ac00f021e00bc6ef8ddb257e03543f6896b1b19043e0a8820d1bbe326408782ff1a01043e181810f105108362b5817482a3003c2388ddb027a37a205dc07f0016024405d8d4d1846083411081511bb908866a6802f193a4d54682834f1bce047608e84fb04b508366a68c231be204142b6820d1bba164c49281151a0a02c409d91c7127a379c89c923c841b15b408284eb005e008c8e48c9d21aa1d84304927482a31f8c6f38573097a1c645be8d0481cf09143288ef28177002c03f84130122308c5ae83030176039c6f8858f02521f1a073cc230176437c61183ed1bce12f4067812101ce32748ba92c92272341407f892281cf308c6f3914d204e34143ec80ad207241f46c840bb87da37740178c9d01761b8c2c7875301ce083411a815123d108361068bff093a37740f585ad12f2364478b83f4841b113c22c834481cf2ffc24e87e91bcd02ee6ee802f193a37c40678121017609146c8839905a21b844a640bb894613ac2018fc303d61d843b384931d561834193407f8016104c04880bb00fe039c106805b001e04343f18c21001e352c37a817a841b039c03f820d08ca08840078c210c6a190c61442218b1e00742b7895b226e097210cc69d086d0836073810d801e06846ed40e780fe3fdc6ee407f81ce04346128c1f001e308403f8f6f0a1901fe0078c2108e22f4c8e787eb0eda1f9c03f850c821b039c02d800f021a06760ba8de881cf308c00e805b1be213ac2b381c28177002c04880bb033a039c017805b184632746a6801d0442040c2ea8d0d1a0a379c013843f1d12097408b8914833b002c048819d01cf003c07381e5a67630820cec0910016104c05d805b005e327461182211a0a044400e8fc30eca1f3c3b488230ec2163c0ce91a71bea17e40f283411b21079620782d9265645da0cec7d7204e379a0bac635028d02ee00580bb0121043600e810c828f469c6fd410d89d615a40e140e7803a292205dc0bb005e11c4201805b01ce15bc24887eb021a091c3058bd30cf23092086ca492679039e007805b067a30846f48023070502ee017840300b637c46118c9d09d61b5408480530046007423f80610ec21d9c08687a8815f00ec0818e04803f04a42c786e307da06741af8753078205d200dc2d10062069c12782cb003e0814805400b8c7e002c0f2932903ca006c0578091001638fc05d8cb7028e039c35141e58016273400d80af0342006c0578da9187a02440058e3f017632dc0a391170ec21f9c6b380311c5e11dc31b8e3d0ae612f411b4147972e089c0b9814703c905ce2c783ed2099051e7ab8c3d1b52014c002882d1a3613bc10c81470ec102ee00d80af0016024405d820d02e638bc0d0d1a7105105ce6b3814100de45643b787732072203c0d08d6700de30f476481731a3508361068da91ace05040378e2f22b21dbc3b99039101e41f461e81a19ace0ac41198d1a8177024400d80af00160684717802d04123fd405d8d1a844347fc3b08afc815f18fc05741c9a66612cc9a481a7049e02fc0e44151a34e1c520a5c57304f502be048800b015e00bc0a5822102da0544636829308d23ef40a5802f044205b40a88c6d052631ec6468573249a00147e292090f090a4e0178c7b17b608fc011805d01ee1d9c4888787025e2e2c0024221805e08cc0a5802f044205ce08b8172844300bc3578bda8297052c2348fbd044109ee23f84ef01f209ea13fc2090c09099610b86168443052c132802f02a208840a4847f0c6e4e2c8d38d2d09de09fa13dc5bb1f89088623f822104f613bc926800504ff03e42dd8cde84f70d3c6914265829608a601782328443088469e414b88fe00bc0a5822902da054410b918f125e0a4c14b80770ede1dc481c87db1f860992114c02f022e05cc0b681510452085c4978297049e24c2132d027188d05ce52e84fb042e3d943c8915302e6098617b8c6a829700bc257814b022e05b40a88931025e0972110ca2f0c09) (q (ReplayFast.packedGroup 6 0x58488680bb001e326c33a8dda816b03fc02480a10086104c00781e5003a043c01b84830bd6058408c8ddf09ea498405a4119806e120c2f581611f6e18d424e814709ea048c93093591c21043e0078de904b218d46f640ff814201240218ebd07c6443407f8c1f17a62fa4251835481ff016c00e805f0ece3aac2bb8f730ac6340207cc0ff1de6000c2d340bb89063842050c63f0087010c02480a11eae398475e811f1a5e48b400286ed230a040449540a18092010c023c58d1d6e033c08f81ef089e114c7a9819f033249841f9815520a2426a021c0490086104c6118047014237c405d80050dc62ffc164849d08ca37741cc8d9105b209140f540bb81fa0eaa050c0ff0755011e02480430826308c02380a101761b8c5ff82c9093a11946ee8b730732364205dc4f5082602ec241926109062d740b080b4817700748868c9d1bce13d4209858d1d7e377401185ed0616018424e87611c321db43eb86250c8214e2050d10d193a37d424085f90b1a37c405080bb07da2d740b080cf1d7a0484682819b026a387c8238ddd0ec2081c83e87f11b2102ee00286d5090600dc8868c9d1bea12042fc805316ba05840678ebd1a0a13b405d8ddd018310f479582070866176c2618da508a6498470840bb8806128c22640a19be216346f380bb07da443464e8ebd1a0a13b405040bba21a32746f3802d1be237d424085f900a600141d580b78daa1014276809b0f521f643fe8286808f469c0238df10f9204d4611910d193a379c0c68bff003a0242023d1a7212634142768c230b1a443464e8de7008e0fb4050c47b005a033c090819b026a02840019120808f379c8498d051846001400e90d1021e3772021c0490086315c79991a7008d025636a84ed0609011e799910d17b60c7462340438086011c31b8e67234e012404a8005221a33445e18bc51ca211ec30086d71a5e03fc05f8e611b860a741b1409581fa3af46974047808618dc73391a70092010c8868cd1047e017c3b086371cce12242908e50808701240218047012a18dc2418e5f09ea49845de8037090617ac05ac1fb12f1025631b8095000a0fb42c68bbd006e120c2f580cf0242066c0aa815b1c210256241823f02121b5402f87671d5618dc75e8d2d09da146424e84a31c7a033c21e8f2b083e176c1034047816e011c00280b50592119431b86e3047e38f41cc82111f85011e023910d0181011e11f910d012a03f40238f4d1e91011e75e8046812b08fc2c6910d00be1d843b687d701f23f9472f84f501763afc04a40bb94863edc26984cf136d02de05b80bb01fe1b5c95640bb8b1a443411f83ed0c6e02ec09a80cf06e1025671e80951c5d03e631b8e4e816f44340608005016e1b54084823f00be1da43b087670c6e208c3dd876d1d56393c71e8e8b04be0a5422083650cb20c8c22a8f84816f042411f82148087010c02491a70e0a163422d910d016e0fb46eb86e31762392c665847b0c02101c3b080bf20fa36f205bd10d01f202dc12c8cca81f3424c12c8494816f08fc84987050b1a116c24480f9174a392c3e482b910660554300884d2026155a021c049234e424c2c6845b047e010c1f68dd70d8e02dc08c8d2309da03fc02f87671d56102c28c849d019e048480489b4816f424c8868c6d01fe13b457183ed1bae1b1c382858d08b612243008b0f109a0a0c05b8519100e1dac05880bf191902de571849d016d046611f90930e0a163423d80f901fe2bfc30080bf080e0d8c67a4043847e141c8498005092a1b5408c8d2300be13b43b38eab081614642518e2f019e1104021825d1371046600285072126125411f910d01f231b48688cb7021f1c142c684890c02189c2df84ed0daa017c0e187690ec21d9c41187d71d56146424e84cf0852109400384471de6186409a85a50cca108207cc7050b1a11ec048805f026a1d841a98834808f34b46918c6d008e346a05dce4f0122333a058c021253502566ee8fe5196d0246501805e8107045c1154049810601240c480ba810702ec7fb800b0162003c0ce800b010602c4024809101f202548d38150812b02c404185930122002c04a8635009202ec07c813d028210f48d38b6916ca047402d931902da28a207cc00f193600ec5a78b53023a016c98c85828163020c024800b01222d6c5ab8d4d1be232742b6811d000a164c98c80b081ab4c6402d40bb8176002c07c80910092020c0d080d481f302440058049010602ec07c810f01aa00bc0ba811908d24aec3f6812d0f9a3a9c1c04119880611c411991a7256641d43f580010c6a4bac685860725cd043e2b78d491a9e00bc63b846914821fb409687cd1d4e3e3469a40f981aa37c46a68ddd005e32740a084030452341427791a71bea17e408c919b0efa001c06f80f90291035606a861d0076003c95d8de90fda11a43e68ea7025a043a06acddd1be200bc0b984ef0466341205dc083001602440f380d50122002c024808303ce07a405d81a11c3618d48d3838c8177352463b8403017507a66a68ddd193a2d5c5ad811d000a06449b541e783ce00bc30e8ddc83cf13ac0b9803b001e376c70d8c9a82e735346f3916b1939047623f856d09d6485408e87fd0bf249d208ec14109d6485408387fd100e1db43f392750f1243c401480770a9217ec0c1802b23520eb40fe408380922bec041410f9f1a) (ReplayFast.packedGroup 6 0x60008011a34e055a000c00f0002004403e81572042049c6548c8b021209cc264876700760d1c7558f7f04f9049e008800f02ae408400080590332086426487610ece00ec31d8eab020a049c0cf8e0718690666008847502ae09f4264803a8003003c03e80011fee330a000c01103a200ec0078157204200046da8e130882087483e85850c76040c3b087671cae1db43c38e071ca605040e790f0800300440078157204207a43008b450b0a11d40078f07000200840f7401182ae004417a82c501d2003c10e824b04e24dcc0cc411d84960cb4493410f828206ca008c0112042055a008c1d11fee0b1403e8157139603a401d810f0022003c5598ab517b204740f68c4a802330440088c2e83a313240ab40958882106c04a8f9282af3fdc007863502ae074403e821083cb18fc61041d183a2055c0f241d781362fba0e8c15703a200ec021800f0c6a331c0eb800f0442465c6dc422188ea003c83e863b0ec2396c3b68639161642e210ccc2f20fa36720e8c1d102ae003c31a82118c7e37b20e8c63502ae003c66381d103af272c62641d1801e15fc0ab810503a23964824849d0882452420f8db90b4a091483e8af90ec218240b941d182ae003c23a827d1c2e2ea40bb80db09ba21246dc907d0ec21db47428fd12366349a0e7c181004e43aa0bdc3c507c20fc41fd4157a1be05ec0ab41cd834e073a0cec037087a3d9a0bdc43d006e120c21984b901b6084431f8635033a37ec62d8d850b0a07340eb82551c4a05ec3b287f90431073631a819d1b0a16140e68cd501b6084462d863f1bf610f401b84830866130426184b91e5607446e3907d0eca1d9c31d87f90f0e39b42e7821d1d66013c06182210bea16d482e87010eaa1d442a886db16720b740778181026e34c20cec635087a00dc24184330982130c79580db039a18fc0e8819d044e03e46a9827d210218ec8f0821f09ee3c8420985c707ba3cfc3848750844f00dc31c4221887a1a842a1849d09c906760e680db042218d431f8c29042a302c5f08125087a00dc10e804f0186067421e803703a204a20cecbf7026e13b407d819c83af10f401b820f009616e40eb41cf879a073a0ebc43d083e027c0eb41cd80fa070c06d81cd098610f4243803703a205a47084219887a085c2dc914904ca17d424e90bc82d305a41409078842b15dc2c28c06842310f401b84830866130479581d108ce39dc900859b0d1a0e74333420d88d20e9a012c5770946100c01285ad07b5082e7618ea6840f4e1c57491a10549053e27585690daa100c251814f22ce181c4004101894615dc27684030daa04048b38607144d081631a838c83fb18d462f41fb8c6a2f84007889517b107be83a8db683db381c0cc408d866a056404685b683d7003c65a41e9848a091c6ce41e7801e18d462641e5801e18d472a41d18d3e08620e4c63b08264adc0e1c63b009103e623a80f8823b18ec08e41ada0721de49b09172833f37bc0b9419d8b7606020cdc4ad2275064e24e851a81d303a40c941998c76313a0c9c485087610c40c940e9891210ec48985cb0862130c26080e90c4e0efc385820b20ba17ba0c9c43b140a064a0cac2470385061636a8277207a2be20b9c4eb24e90556199808b022a468c8df890882a30b442e4401985a200649e39153040a4b8417c414d82264d1a0a4c6d5028f16b48bb938f0fa6112c98e41458e2e0122094c4831bfa25e208fc3af07664a8a077c50101dd025604f80948233003c6f4410f801e312207fc43d006e3cac7eb835d03a103f6284917681f311cc65140a1806e48dc7eb835d20c1014602890991f2901d60078e30808f443c44c80a48087010c38b804700ea110410b85b9229217d48778417225501d60238afb008618ec050804300ea18cc8d38df480eb011c7fb80a11bce308c6c88df1008615e483e87610ece40e43b68eab0c6636646fa8d05029a327423d802d00ea097c07c8ebd1be503e627585248183003c60940bb88ea11c45ef40ad88ea2f6204ac12908ca106c2548ef90b5e1f1c82e86dd032a0cc40d64047808e18ec0214047808e48b402380a11bba2c0c64e8043000a18cc6fa91a71bce00b423d8f571be201546ee80ad1be60eac08080b70c0e0252023c0a11bba308c5818c9d0086033c02381210c6637d48d38de7018202ec6f840c18046128c2bc814509360f5a05dd3ab01763f0c3ad87651b221f3c94f933281772d740b0824503923642023c0cf014237746118023160632740218005003a1b3c05d80471a0a03f403087610fae18cc6fa91a71bce11ec01690270bda290c6f9818509a6162c48640bb9bba1c5c6f8857d0af23af49808d04814318f402140478e2e3af48a190ff1daa43bc10d81b50bb9010e02389950085011e0248047014102d64468e948143010c02480cf0142104c0b080b51e9a02ec5b0800f1bd200dc24180c08177010c02480a1082603fc067858d07da04840cd815b02aa04d444681611d7a443405d800f02c2326c6818c2108ea03e412286351b1e02fc6f640ff814201240218ebd07c6003c0f2800f00b6007402f87671d5618d407f91a709b2342a07fc4d91a0502d602480a10826010c05a80ff001e0794067858d02420fb40cd815b02aa22340b080bb001e376c6f4875b0dc60e646c740ff819e163409083ed0336056c0aa8135111a))))) (q (q (q (ReplayFast.packedGroup 6 0xee007803b004200a201dc585006e120c8d3821d0bd6000402e87670c6a1e1c70681030252185c68f80c312e100d600f91a7000226cc18c402b8022003c12280298c6a00d200fc0110052007c0218001001e376c6a584751a8a085c9a4801c803f00a4008815d001e0004810801e8053003c00080290086352c6c7820b1bb500a603a801102ba003c23a80011b4e38cc5c48b8d004241f431d87610ece38dc3b687870c6a38d413890b9007605042ba802921e201dc003802b240a3464716810b015e4c240c0839f060e3fca03ac01102ba003c000863b1c6e381c00fc6351c690046008801f0385014600084d51606321201ac0011b4e469c6d7401f803e00d418a828d060601a201ac01f0fee004400f803500a20e6c03a80bb007608740608635019a15d410e807d00fe1934658407f915a01fa066c64d068503064b4801e81770e6c03e8f57088a003c6548c8b01e2330a03fc64d031d01d61cd807d000207aa028c07d043a18d43268cd6806b007c1cd8011006a01d4028803b0aea05044e2846904ae01f42c9893d1c5205b203ac011003e00d44e284690736014401d800f1ca6050c2788d2480a3007c90c8035803e0e6c008807d069a00d431a805100ea00ec0a08675139a075203ac05507363d5c222800f00fe01d41cd821d033101fe6da814f0cc5014631a839b043a003c3268e58806b18d4007839b043a00043268e34803f00440e181511606007c01a805103f63e2c2ce405182a22c0c0fd801f006a054431a80510b5a1672028c0c1234e306a00cc115003100d6008800f1896469c0fe40258b9e09ac0fa401f821a00440a88b0300fe02ec00f8025006a18d48108558806b0e3c10e8055000200d40a7822d15da188201ac00118924c0c1a58bf2804b08740a88b03004a2f445ee80f115b62f52012c01102a22c0c05d821d15b6015401a84eb029e00946084035982e28bc0de401f802201fc00f828d0606087431a863b019e048c81693c9002600d40198c63159e3ff4837401f82a22c0c00f86350c7615649a08be2803f087400881511606000406686350c76067c97982ad01a20a3418191a700a230dc00f8c6281a3092c0008c11145e1882066c21d067e033c09190192792004c88083ef0c6a18ec155827118c501fe03f8c0881430924091836f1f1101fe31d8c61217218d48974051887e3e4c066821d022201440508e210b9e135a03ac4eb0049004631f810100ea0044068802f0b0a046403f813d234e081424189790972055c13280c303924a820abd1a7008603e631a80f8827b003c64d86751f22160a03fc07500fd049610b82511e723eac3008283056e1764109411982ea0462080c0750c7e0402086c03b234e0df2080c043027a00ea068c63f00020432056c25300c901d605680d1015a0e6c03a801103a200ec0ea834702023a9c3e787ef254222b43fb8c730c6a381c14d4101824a01f406c800102ae322c268846f020107561cd81d51d4e1f3c3f7821d0c6a1934959818e83ab003c6da41d1a5c602b20ccc64d1ca9055e278800f19e5049614687f7099901d6056807501a348644e28453089e433c12b8e29041e0a34181807d0a560b9c04b82ad05520ec40f18f2907220edc04e81a50ba501d60568075073600040078da7043a4b8c1a384db0fee381203ac39b0022000403a40ad82ae054406880110332085403e80ad0906469c4bc8265024a12e40618e0083931fbc3fc84a309c502b610a800f000200ec0568bd9214e13c425187ed17de3e0c28080db04ee30ba0ccc00f205631220abc15101a2004410a815700fa06648d38125090600dc2f5828d060612443f687cd1d4e2f445fd819102522f9a0ccc00f0391055e00781bc82a300040078c3b234e142a06dc11502a1034606d8403001e01f4008800102ae40ac0568c4917b2473c33a87ed026a3e0c3e6880d01a2075a0abc21d02ae003c03e81bd0332469c0e4c0ad26ba304a0decc49234e25da0d9c0372059055e000812102ae195c7e340ad88de02b20cfc6490caa16f489e410180ae04020ccc07d024a18d42ac8c371836015436a8243004a112c3d64157851a0c0c09340db800218d462180010a81004627a815709120834008800f03ca4cf4008c96902ae40840ab8011234e036c060803b00fa3a9c3e787ef001e4acc5ec40dba34e036a0abc01102ae06649948635033e18fc07cc02f1aa6365c07c906c833f000441441998a1a055e4b481992056055a0ccc011000218d46058c430ab2082c60d415b88d227120abc96903cd042e000800f1c0900460218011006e120c2f5853c81b70004085401180863d5c0078ab70a790006008863f0002003c06d81570392326a06dc0110c7e07440cf800102b6055c06d81bd0365036e0cc815b001e00040e88de916aa067c021847501b6363c83e876103861db474284dd1fa245b20e8c63f033e000402180db02ae18ec0e181df0825067e23a815b0332067c000863f04fa016a0ccc0110331073e0d382510619066600081990386119c220841d08361a3400780010086036c0ab85af0c7e119c5aa84c68367003c2c1419f801e00042208f1d0c7e37a20ccc00f000207920adc0010086004401d412787d245d409080cf02b60754870411d826e4e92000c00102ae41a40d58015023a0b14220821d26be013c35983e52251) (ReplayFast.packedGroup 6 0x33c0598011060602840148507090201540218211205608ac01685f91d7a049c0f58005060a02da050c02900860844050822881fb0a3402140cf8022010c10b8249229e0c42059c04300e7465c008403b8806120402a85f903b9004e2518403004217e412285ad01f9004600980b3002600ec15481ed028617e416d80730c0a41f43b287cf0c6607bc00890bb042900460a1907d0ece3aac3b48823043a185c06580371e3e091458d829501fe173c17c80110496001408486d50c32169420f819d093a04a4157851880e709142fc828d055a0aac2408055080a00b483e87690ec21eec3b687d723ce3fc43198e8b00e613a4276823704be099c09a85111d764a8c27080f50646001436a861f06ca0d9c21582c1097e1002009c043019e043401d828d06060c540f989b30632004c002401582ba08aa009c121043a40647e38013002a195c8df93c2863345bc3b081090902015410e9019004e057411585f9016e4abc0f58ebd04410c56086803b03e60024114410d8086033c0868000862318cc150410d85ba03c42408055021a049c12c84eb03e617e40808403094607769369176821b00142fc86d5048607cc3d68100819f00ec08c80cf0c6e0542067c13d021a042c2408055019e07741f4812723a245d40ab8565026a13ac2fc800902ea430c0dc840521ea3baa0eec13d000a0424067848100aa17e40048175218606e401680b703ca3af40ee8156811f0574114403b9fee023c059821502ba00ea047c08f0085048e3ad8286811f3fdc01d828d0606048c30d8aef043a033c21f8fc72756057425982110a7a0094247851d0a46023a16dc44104fb057410a427b82ba05d2112c30700023fdc4b482db249a001423486370606054413d827d04e601e409681990c66104c024858909ea120c112853085b7186c41442d58282077a000c00104e108be27d8082844b3f741b44001800218dc07c4001860e01d4000809f061a44dc08082dd01e2081e12481a7044a40342288f610b4a05dc17d91590ede1dc43b987cd0fb61e1c2089151148506be0d38249201a06bc136826b0b3d06be0d38249040d027e81581a080030c1c03a8ff70202046410e82dd01e205dc16a812f25ba092c15282db034210fc01b86171e3e007c06582f907b2345c196826d035e08bc000839726e61154230809f0dba14c489d859485b712040168ea7231a1f2a16acff70202087416e80f105b60b540028079034210fc01b86171e3e007c06582f906220c4e19c9142862305dc15282fb05ba03c475386330f960a84418800f04b101e612185f90806120402a802d145e3a9c3d687cb0da61b2c3b687d70f52290c29c84bb0b82187c3f28079026e13ca186c135026e3764152430b853237648a181a524710c1e01d830703da4b8c31b8280860f09c401dc03b055225a4059c63703e9000600080b2860b000424a41678002059a17fc00125c90206000808085f700045a442f580024c12178c001177d0b960008b0085c700045da40058002001216ec00115750b6e0008ab885b3000462a42d580022af2164c00117650b1e0008bae858b00045d242bd800235fa15dc00117790ace0008ae4856300045dd42ad80022c62155c00116390aa60008c04854b00045f842a18002315a14ec00117890a6e0008bc0852f00045dc429580022c7a149c00115cd0a1e0008ddc850700046fa4281800237c213ec00116b509ee0008b5684e700045ae427180023142134c001176109960008e6084b7000472e42598002314a128c0011cc908de0008d7c846700045c8422d80022e52115c0011c5d08a60008e388443000471d4219800238fa10ac0011acd084e0008cb6842300045cb420d800238f2105c0011cc508160008e5e83fb000473341fb800237ca0fac0011a9907be0008d8083db00046bd41eb8002346a0f4c00118d9079e0008d2c83cb000467a41e380022bfa0efc0011a55075e0008d2883ab000469741d18002348a0e4c0011a09070e0008e4e837b000472641b9800236ca0d0c001188d067e0008e4a833300046f3419780022e9a0c7c0011ca105d60008da882af00046df4151800236420a7c0011b85050e0008d3c827b00046de411980023052088c0011b8104360008b3c821700045a04101800230f207cc001184503c60008abe81a3000466740cd800231ea060c001199902ee0008c8c816b000466540af80022b8a03fc00115c101de0008cc080eb00045ed405180023342026c001193900ee0008f5700862f6c10e82fb0002010c10e8f5715762afc6238123019e14f4026836f032e314c62b81350ae100d69718042804b048c012402b8002010c6a6402586de413200fc1ab004900461f0826d054d003e241843506e610ca000c63f00220004581801f00560e3c007815d193500ae0088001003e05743ad80508053002402140018c7e000400f800f005200ac03e81a0805700048d38414805300040dc8cb4803f18fc00f838f003e00a4021802b234e03e2015c029003e00040d040298022057400f8011006a00ac03a803b001e00a203ac075004211d4783821d000215bc17d8d6a80eb087400082fb1a7100ee669907c806b007c1818011005600d401b8483087e10d42e385cf12f2130c26091a70bd600ec125821d000218ec31a8e4907d602d479f93730a9e14dc13686a703e1)) (q (ReplayFast.packedGroup 6 0xb408281c91d5605c4890802503f604d402d84dd278d004e1818001002500460088004804b040c2bd8b47207a09da009c21d0736009422083a50025009602c820d02ea08ac010907d005a44943b081eb0eda43c48ac8221026a14046ec92a3278e11ac14f4013873608747fb84410c723a4c0138033002609e49af8b1080270a6c10281c3167604140ff913f03ce382c10540018c6e004c000802503e901567cf83f7014500560458e0b05160bcc09f40138c6e024402c806f002a024402a80130bf2000424082810af6026a02ac09100aa004c2fc800102c2103c2408273050215ec251810f03924604280816502be02c40a880cf01a902c60458113029a2a4c2e4931505f23fe40d283cc80ab01640378055002a004c2fc8001090207ec14085730137128c087810701aa072202ac05900de015400ac5070029015600985f90002120402a840303f60a0425190b48123000407c80010026211c14080230122026c0cc4091a24a072496e8dd9000a007409a81030121026e1c7875b02a1023e98c81c8802718dc009408d81f6041415240078ef23e0c81c857b00f604dc9939217035a45440038427034101ee0f280b1054901ce037859302da24f401dc13705a9005e19f823d04ba0daa00ad3290449004e0098001050e005400089cd05010056000857b0bf21204233827302c2110490892010b5e12748c1810f0392044c87d40138002004c1438ff70501004e00080f90002004c1618286802700040b0828704e605442fc907d048a47743b081c9088205cc0fd84dd236626fa008c11514b6092c04591b3276e0cdc08a833308c2140c13680eb234608c417b807a801f161c2bd82648003003c0008011002a15ec8cb81050bf2477414683030492069c7b085a50026005c8d88b47000a0b2c990826b05f2057410840158002465c047902b232e000400a8011000205740398005020600ea039d19704220a34181808c8077465c108828d0606023400282470122076c01d401f848e4d24002401382ba07aa007c00f000201cc00f828d0606004424085f920fa1d8404d801323ba05cc0f58211044204a44d0822a81370004007808e80e7003c00f82270002004483e87671d561e1c3b0876d048a17e4220821d051a0c0c01280550c3601cc045809b0b26027c082857b0c6605cc1288297037a05ec04891e7026a13a49e380f306761c547d8409f833e30e412d409b8002110400880250a02382c8d9800505ea026c2bd81848137110410e828d06060b8c59d4073800200442fc907d0ec21db403989a103a101e60cf825b02820242039cb7b23ba067a00fc001027a09ec00080110af6041410e828d060612042fc91dd03ca007c0ab8141024205cc0dc8783223a185a00fc5f90882042c28081291c1646cc0dc8005048e1b543198af9029e16940768193083d003e000815d1fee05d410e8211051a0c0c008800120fa1d843b3878700e608ac01b843f003e3c7c30b80c301960be4007831303d5003e108828d060603dc09b8831030208842c3800f043101ce83e87610eda0084892915900774c6c0f5401180220004012827c8023000402c806f00e50006008809b000200ec03c857b04ae433c07a87f705ce001436a85a5144d01e6146806b004a0a5407f403b8002004404d828d00d6056c17180fe8003004404f848100de000401282a90af6026c25185f9021e0a942838011081e1fcc12c850101b6001408386d51f16289a008c09b004a004401d84a300f2128c1cd87f7000a041c06787f7000a041c2408055037217e401680b701b2079203cc1430fee17e400286d5016500ee008809b00de0c1c11282c7059204f41cd87f7033e01e40024011813601bc00880010232128c0c882a50af622b401d8515000903fe1078249034e4d240d791b1201a10e204dc09b090201540a4810104ae049c867839b1c521fdc07a822b03d617e407f80048293465c04d4121880a015422f410f81f604dc883932681370484012848100aa026c08082150fee17e40028107073608ac01680b701b207aa04dc06f139600442bd85f901e2046410e8441051a0c0c240809b034200dc30b801f1e3e030c06582f904da043c002824b07b20a9a087c03701e2046422081070486052422784330972043c12c8129054a158c09b91068137272c2fc80f1051a0c0c2408405005a056404d82a52366114c2a5409b81361dbc854415988820a34181821d139603c402a8005264a09642fc802d0902041c05b82a51c16137436a82430af618cc15080ed04ee127420f85a50a3e39ba076c441011620143fe88230eda18648ac85a5026a107c2fa80ed0d4e02748f241498daa1104908846d0835049e707815b045104860378225000204364e58228816716b48bb82431041028631e800a804b00d431b8025080605dc037801101420154021802904b20c1c2b384a30bf21ab436686d505421f540024025860605dc03780b3050e05dc03780b30bf204040508221002201541078025045204345768004821b159c27582b50ffa4abc0d9822a804b05dc037801101660284110821102f200940d981eb0aca0c5c11541098fee0012046c08d0b62056207fc02d016d02860378177006a028207ec1130401033e121814880370ea400d404185d6098200fc041003d002e146800a810b122c04240a181fa) (q (ReplayFast.packedGroup 6 0x23401b91a70c020164003807b0c7a1d840ea876d0fae1c14745825f233e18c2003c47b011a04dc2768b7b0b761dbc3b887db000d01662bd833f000206840e8823f0c7a496c019813709da063c3b080c31de606dc3828e85010e1274919872b0c5e258201bc28d00de15ec039808d000200dc12782e9017e03c417280a3032d00de2448f2b006e4204861843d03361a742e884f708660164049809d0382107a02cc2d1036214ec19f8919124a24a40a985970a9e4a2438b8f3f125a1e744958efd224d0106007804500de010423391a7022601b4031800515ee0e8c2c9805901fa14147468091020e274a048c19f069e096a031c0410942003a020c00f00260104031857b000a08f41e5828d0daa01ac03cc2c304b901ae4a9895b0316257a031c0130082001411e83cb051a003c022827104d20b8c08191a708820b0c03c825d1c16254c064830880830114007806f022a296c020857b234e46cc2808593124a04140d087f304b1010613882e30072469c09e907d0ec21db48d98501013d00e604582e105a207842d981a907a6074a007c06b01520114009828d0072003c0958005234e01041fe80630122075c137813708aa0292031c57b01120c740e84041800a08f41e5895300c609040208937026e075c0f586d509462614746897e808304d400283cb09120104052c229012245643b787cd039e3a9c09e40898ac620ac25540418af602c44c1400f807202a402280130266003c8d380710af6029409b893d0b2e010404440a5815a0a92044c06b001e3f3c0548039008a04cc8d3808908d61224052407184e208fc0384089811209a2056c1d109ce07aa044c163058a139c16e407184e202440ed81d6808304dc07a83c5070a01c41478930801f02a401c8045026611ac0358013051a01bc77f91a7017a003c77f84890e0a02241d9838902d61d3c8e68041074e17844e1408988b61c143aa80ad05de0ef404440ad891205ac17580a5814a0e9a033c90b1302134c4bf403980d602a40228013051a469c01c806708aa0354056800501020f2c488891d026e0ff413781d0815b02b401c40d5807201940548045002601bc12980d88073469c054804500720354046827101ee075a06ac911026e075c15281d1222207aa052c46109fa0adc2e282fd1e7e1a9416f404781a61a9c10f82cd07ce0c8201cc013008a02a48d3846b00d60a340378eff01b202f401c800f801e029476f903680731224382804705de0ef401c808981aa177c314404782d602240658047074d03661468005010221641e5891c817b1224058c54d074d02a6022801300de01ac054811314b646040af850122a6235c244808b051a019c0328455017a003c2cb8f5120a2252c0588357179102c68df836d07aa02c205ec223161d02a60358359008b011423283a10fc612c4037822f139a004c01d857304b2077c0de80a3847e076a022c9cd0089002e0058012808b01bc009806b234e0114051863d0149028e15c87c9017a028a052c1d5031e086497a82a081470a342c4818d0f9229ec0b583bd07723e1a022d1a700d613d4244801300de045c0458a5b008a15942c38f510146029424e818d01b5028e6ec815f022e13d48a9808b01a602a47fc80d8808b450c6ec808b022e0a3402280a5014612740c690ef036a086c06d85dd13a213e206dc21922ae0a82022cdd902be045c27a91532286022c14680d301520ffc02283090c921a6434d80f1053a177411f837b12a901160698dd902be011431e80d9853a0864150830b0eb6053a054c0d309ea12242c4818d05723d4453d853301524b3c7fc86df079a069416b40d582d60ef41d984fe81632594148898280d70284009403b80de05b401d8013127a1654005c7170015016e176925a80b315cc2bd825a8027000403582830026016423483a100d607ec1a7805a802701ac00980f880d701644b4806b0026020e00082d880d701644b4805900260c34041806b016212248d381a101e2081c75781190b7e0ca2058c0130106036c12c8a2f0161023e9c68538810701644b48059002601bc08084b10fc606849eb825922d613a427780830549016606a82810026016406a80f9094615ec0478005020e1b540678a2702a216940be408f8322023a06ac01300020354102864f04e1035602c806b01aa193c25180010fee036414d80050102033c07f811081ab004c00082d900b2004c207846b01aa09643f980dba34e068206ac19107460a9202cc059050201640008283050e03540fd91a70fe6066206ac01301f20004141816104e6119c12080b788ce110490885af2306480202cc01300b20434138405980b200044e5864f041901660098101016e096400082d900b21fcc0d040b78026000416c80590342000416c8e0700020b6410e84410af60a842cb86cd091202dc53e86e70cfe16d42fa40b78bfe1122058d0210231017676b805e80b30b4c074401380b2004c011800102ba0a0c0e4912500b7469c0cc405980b6004c0118303011605741398ef103320d3c0fd850100b23dcc02e828101372cfc3b0405b80b6004a048d1a7033d016e207815d0246054202cc23500320072019c137035a1e1408e4027848e0094756925a8027000400982c3041a4084143401386060004009828304e60a1c0a891a71fee1104010907d03320a04892876708f6) (ReplayFast.packedGroup 6 0x47ab80750012084c16780011eae01d40048213052602bc2328094804b0004005401180623c9c005c00b00221fdc012400b8022002c0688025139602d410984a3000a02bc2fc86d5016601a405d401180160094015802d0022002c05a8075005603340148441004d00b600580b500ea00ac066857b0052009406881e9005a17e405a84ed019a04140298441109202ec01082450aa6018424e87690ec2106c20f882323ce113c2d286330c3201dc4bc80510d8e150c1f587570a6e153c2c9402d801600ac0f480b509da03342bd8075032a0012015c02903e60092014c00b00ea084c0ae80258016013400ec63701a1002e03e800b0051006e01a80048017010c005802f050e0a0c00e801b03923fa42c984a11fd207ec08a81f50af617e4139816101f2014c0828039110e05447f882450042436a00dc4a103ea15ec07c84ed01f6015c13981610506006c0a8824520fa480c3b0849d23ce00b40cc400b808600741d4802b001618dc25082d9053600c419f801b022200cc01281e6806b06ac0aa403385620bc40188105047e017c3b38eab0af64bfc36493270f0e1d847428611088207dc3c580e7001a068c09c80e30ab64e4a016c031090e10f4795841f0bb6013c06180cb01a64cdc02e400b805600bc00e820d04220ea401883770202002c01281ea801713b402b8211003605d411c85f90af60ea4005863d0ec208648f380470456121c21f8979007a12e42e7802d02d2130c0f88084805b164c11088d508fa2a32012c15503560a6200ec01d004a03e40178189050d009600e8025005e062435140258c6e0b6200ec00505ea00bc002802503ea0a1c00e857b00be2d1c3b385a51d5609dc24e9090804b08fc017800500be1d9c755802b0d461104012402b8c6e0af2014c2810c6e0812011c24b124d003e00292dd03d5002e83e805f1a7204146d5400787961b541b24001800e010c0f9800f000e4b8c011800b000e0004014820c8047002c04140138992010a005c00b006a001a005c0070086002c2648006801f010c003400b800e010c0078007051a0c0c0ae82110015003e00380f105ba010c005c21d04e9001e0008007057a001c007800b002607d453c8467052a2c6c2209211240216d426380158c7a0122005c601000e002c0f68215094600540fa8023028645dc3e587d70c7a07bc0a282b70b7e172c29c8604804718040078fa904be001c00581ed0946469c10b86051e7216945424015800e002c0f684a3204222540a1860522ee28bc3e582370fae12240474013801e272c003800f001607b410a84a32042050c126806501ea033c084400f801e001c00581ed00260aa414a8b1b002a07d48d382c30c0a050c88b87610ece18043b68eab1d16097c01185111b322c3c0f7402394f2137422083b51c1646cc8c183091676107c0e59220802b003c2448007001607b400982a9052a2c6c8d384dd058618140a1847b005a41f43b0876d0fae456409a8e071d5e165c5c34013842a128c154815d1f6e08fc0fa400b939a001c00082bd001611940038013074208da009c0070026144400587e304fd004e00584650746003e0078007002602840154013800e08dc8d38605204e1f6481c907d2042050a007c0070551002e00580070a220aa410a8023234e18140ae802b0eb608fc01f820902863d7412f8237042e40142d286010f6a09bc7ef8323000a0bec0b382bf0f71002e00382a9042a469c302815d0056026c3964007800e004c146800100160f140078205006615ec002816f04160054022808b023e044c4014015800a1b5411e857b051a0b645c7806b00f20832007c00b000e004c146800100de005400283fd019200ec234812d230e01040f38859001e082c27a85891d3e14c439f8f710aba120c776404189f6022c8a98054807700040038013002a001411e800b051a01bc16c810300be1d9c3c3803b03ce216409b81db12620d4479781c304ba24e404c8ef0807713ec08b808b22a6015448a4015a49a002c1e28001000e004c146806f05b208fc09792dd03ce04dc07b8ec906a224543b3830f07660fdc1c3836d0f0e245c48c892b123605fc13183008017000400382bb0536004c146806f001600141e5803b040a15ec0b786d5041601044c28015008b02240f340158a02044c00a88d702360cec74682a28083002c0028001000e00ec10286d5002608f41e5828d05b22e3c4a98079105100ee4e68001000e004c0058005047a0f2c16c810300be24743b38787022e079c09b8f2f12fe12c4422820c8017001c00980010066002c31e81fc8067000400382050076079c01984a1000e0004102803b03ce064410640338002001c2bd801305b208fc0ed80331316070c06190c3041900ee0008007040a4c64000800700260b6411f805b1922082a005c6e3001600ec23481311d3d00ee005803b000e000496e81e705760a6c00982d9047e03dc0ed81c3038e04bc53d820d122a127490f824f022100ee96e85650b1200ea01bc3fd10b21f2200bc6d5020e128c0a3400f826e052a003c00f008a004c0208007000a020400b91a7006e15ec002846700e6122412083a709d2117440387890956078c17280b6806f0f2c0eb819f026e2dec3b887730fb61e1c0ec8fc4802f0014009828d0586005a003c00f0942004c0208045001e01c42bd80730912)))) (q (q (ReplayFast.packedGroup 5 0x4c03a8043019a002c31e805100320074382853b0af608fc92d87671d5607a497f8015067e186c1bc838b004607144b3862f12e5008e1e3879d0f5e3bf48938ecb12f9007e492895b13520e2c1c286f712de260c427879f0389007600081e9019a02d42bd80c10b2605b409d893c8033000406680b50af6005403a81051922164c3114015800202d403a80cd009a08fc92d87671d561e1c3b487bb020a001491480070ac6005409a832301de07a200bc0010012010c0098075019a013400b8005079608ec081801903d2045c48e8041122900660008009008603340098075002e0014081804d0796035c00c8213236a1d943b387cf0f0e2e2c06084f5003a034401b8489123a40441d38f2f0a5a04d44c287c90d9e014200ec001001218dc0264019800200240218013002e033403a80050206013476487e30ed201dc41187dd01820004232801300ea00240268017000a08ec2588fe10b4a00a200bc001002601d40048043019a4b740f480f7009a04bc11f8ec9002e1da4109882308ca1f8c2588fe100ee16943ee80290181005e0008009002601d4026823f122a093c3ad80ba802700040098009002a0132009c001002602d4004804d079e0072009c0010012010c06680130176005c002931903d213b407d84a10886084a00bc0010012010c06685070016013411c80170426119c14980af016e090400a40138002141c0058009009a0a4c057863d002a049402840098012000400980bb041e009c00f80748013000400980bb00321da4004802700be01d200cc001002602ec107802700ea007c00080130176006410785aa8033000400980bb034e000400c80130176083c1248001052602bc04b842e80330004411801301760024107828d052602bc8108f61034e09249a480d10b4a40344ed80050bf218cc30c8ff90da6080c0e689ef0bc6012a004c001004e01d40048293015e03dc081810503d2001405a84fb04aa0062009c001004e01d401180128053000401483a101a100a600084f50bf2186436386330a5e16240284023800200a40118f1d0169008e0008029004e01d401082450012041403087690ece208c7558023000a1b5490a80c1005603447038051081a129c24e844b25be107a015c0010a0e186c00540238002141c0058001004e01d412280210012041403087671d561d847428e2d004607a41e480508047000471680231c0e07a417f832301c20302014c001004e01d40ae84410425009e000802701761fdc00282430012273405a89cb002e084a013c001052602bc07f401382ba084a004c001019a009c000801304260024971807480270004009800a804f) (ReplayFast.packedGroup 4 0x29ec14485650b1239e411081351f7e3ee402e401780160024581800f04220ea40188299000e006a000c0010425003e009800b00122c0c080807d0086085408280f70206003c11440078012005484a8135050a004c0058b03020201f4143823f0086085402f87670f0e1d8474287690f760cfc1e585991f0e05fc2b283230186001c1b2836104521b1c15f853301ca07ac053808701b900560058015001201f4414401596060022009c9cd0023009488480088017000400580110011002e232844108350026000800900860134066801300ea005c05a800b0af6041430d823f0c7a496c02887670f0e3aac00a801903d2262c99392ff04261274364801d0a761c1400f8915125a1bdc428883b00420f141e884c5088211e42f2841e8043061c48e80c306fe02aa00fc0010012010c00980cd002e02d42bd8075020a002c30d804d047e18f400a925b0ece3aac00c81e925fe1b2400e853b00a21c1400f898b04264c9c24e87870042061c06184df2186008c1c2872b0172019a011c9530e9a2572010c001002e02d4004804d002601d402180cd001618f40288019003a1c1429d857b03d208fc92d87671d564bfc3649327002a1da43c6861b056601fc01189610dee213c3cf855f038a253c16880bb004216a429a40238002005c05a8009009a)) (q (ReplayFast.packedGroup 2 0x14114857b1d56005c0f584ed0a2e1b240db849f094a1d84742878d045a08cc02e80df0306030c06380c5010e003400183c7014e0d2415f8175037606fc2d481f8800b003c00c80070009006600480151606002c03e8043042a0a1c0098101001e005c0f5823f00be1d847428211075200c409793ad13ce) (q (ReplayFast.packedGroup 1 0x2c0c000807d10520a1c00082850c7a08644b681448007002400a842d00122c0c005807d008608541438013020208fc007805f0ed21d9c3c3863d0432) (ReplayFast.packedGroup 0 0x4400480030962)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33423 : (runProg 6 (evenMask 217) (s33423,get4 s33423 0) p33423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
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
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h54 h56 h68 h72 h74 h85 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33423 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3745,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1014 u4 4) u52 52),Z5136,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1658,Z6936,Z1658,Z1658⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7681,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4112,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),Z5790,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1974 37),Z7080,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z681,Z4724,Z681,Z681⟩,⟨(R u27 Z1397 27),(R Z6264 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2317 101),Z7333,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3240⟩,⟨⟨(R Z799 u8 8),(R (R Z4851 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1538,Z6510,Z1538,Z1538⟩,⟨Z2451,(R Z7467 u104 104),Z2451,Z2451⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1069 85),Z5192,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1763 u66 66),Z6973,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u56 Z2815 56),(R Z7711 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u74 Z504 74),Z4320,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1232,Z6040,Z1232,Z1232⟩,⟨(R u44 Z2119 44),Z7113,(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3052⟩,⟨⟨(R u74 Z709 74),(R (R Z4759 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1446,Z6326,Z1446,Z1446⟩,⟨Z2365,Z7361,Z2365,Z2365⟩,Z3271⟩,⟨⟨Z830,(R (R Z4882 u8 8) u72 72),Z830,Z830⟩,⟨(R u27 Z1559 27),Z6566,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),Z7516,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1112,Z5432,Z1112,Z1112⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6996,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u56 (R Z2884 u52 52) 56),Z7754,(R u56 (R Z2884 u52 52) 56),(R u56 (R Z2884 u52 52) 56)⟩⟩,⟨⟨Z560,Z4504,Z560,Z560⟩,⟨Z1318,Z6078,Z1318,Z1318⟩,⟨Z2207,(R Z7137 u104 104),Z2207,Z2207⟩,(R u121 Z3149 121)⟩,⟨⟨Z733,(R (R Z4781 u8 8) u72 72),Z733,Z733⟩,⟨Z1501,(R Z6372 u104 104),Z1501,Z1501⟩,⟨Z2392,Z7406,Z2392,Z2392⟩,Z3296⟩,⟨⟨Z913,Z5021,Z913,Z913⟩,⟨(R u91 Z1598 91),(R Z6624 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2606,(R Z7544 u104 104),Z2606,Z2606⟩,Z3614⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z3996 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1154,Z5656,Z1154,Z1154⟩,⟨(R u101 Z1901 101),Z7030,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2942 121),(R Z7807 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z642,Z4612,Z642,Z642⟩,⟨(R u91 Z1380 91),(R Z6137 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2242 44),Z7297,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3197⟩,⟨⟨Z764,(R (R Z4812 u8 8) u72 72),Z764,Z764⟩,⟨Z1521,Z6472,Z1521,Z1521⟩,⟨Z2433,Z7442,Z2433,Z2433⟩,Z3372⟩,⟨⟨(R u27 Z956 27),Z5088,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1641,Z6899,Z1641,Z1641⟩,⟨(R u116 Z2683 116),Z7647,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3750,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1021 68),(R Z5155 u36 36),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6941,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u56 (R u54 Z2755 54) 56),Z7691,(R u56 (R u54 Z2755 54) 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4164,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1194,Z5814,Z1194,Z1194⟩,⟨(R u101 Z1998 101),Z7085,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z691,(R (R Z4736 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1401 27),Z6294,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2339,Z7338,Z2339,Z2339⟩,Z3247⟩,⟨⟨Z804,(R (R (R Z4859 u8 8) u36 36) u72 72),Z804,Z804⟩,⟨Z1542,Z6533,Z1542,Z1542⟩,⟨Z2464,Z7488,Z2464,Z2464⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1079 85),(R Z5270 u36 36),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1788 u36 36),Z6980,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2854 u120 120),Z7725,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4360,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6054,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2148,Z7119,Z2148,Z2148⟩,(R Z3101 u108 108)⟩,⟨⟨Z713,(R (R Z4765 u8 8) u72 72),Z713,Z713⟩,⟨Z1470,Z6342,Z1470,Z1470⟩,⟨Z2371,(R Z7371 u104 104),Z2371,Z2371⟩,(R u56 Z3275 56)⟩,⟨⟨(R u65 Z866 65),(R (R Z4888 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1566 27),Z6596,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u54 Z2548 54),(R Z7523 u104 104),(R u54 Z2548 54),(R u54 Z2548 54)⟩,Z3575⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z3877,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u85 Z1122 85),(R Z5466 u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1881 37),Z7003,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2930 121),Z7768,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4528,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1331 u10 10),Z6094,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R Z2220 u108 108),Z7144,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u54 Z3166 54)⟩,⟨⟨Z747,(R (R Z4788 u8 8) u72 72),Z747,Z747⟩,⟨Z1505,Z6452,Z1505,Z1505⟩,⟨Z2406,Z7424,Z2406,Z2406⟩,Z3303⟩,⟨⟨Z922,Z5030,Z922,Z922⟩,⟨Z1618,Z6666,Z1618,Z1618⟩,⟨(R u116 Z2624 116),Z7560,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R Z1170 u21 21),Z5678,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1940 101),Z7056,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2946,Z7835,Z2946,Z2946⟩⟩,⟨⟨Z660,Z4624,Z660,Z660⟩,⟨(R u91 Z1384 91),Z6148,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,Z7305,Z2276,Z2276⟩,(R Z3206 u118 118)⟩,⟨⟨Z770,(R (R Z4827 u8 8) u72 72),Z770,Z770⟩,⟨Z1526,Z6487,Z1526,Z1526⟩,⟨Z2437,Z7447,Z2437,Z2437⟩,Z3378⟩,⟨⟨(R u91 Z971 91),(R Z5092 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,Z6920,Z1646,Z1646⟩,⟨(R u116 Z2693 116),Z7654,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1028 116),Z5171,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6948,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 (R u54 Z2764 54) 56),(R Z7697 u104 104),(R u56 (R u54 Z2764 54) 56),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4244,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1206,Z5821,Z1206,Z1206⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7090,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨Z701,(R (R Z4751 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1423 91),Z6308,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,(R Z7345 u104 104),Z2348,Z2348⟩,Z3259⟩,⟨⟨Z815,(R (R (R Z4866 u8 8) u36 36) u72 72),Z815,Z815⟩,⟨Z1546,(R Z6537 u104 104),Z1546,Z1546⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7504 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3509⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3840,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5318,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1812,(R Z6984 u104 104),Z1812,Z1812⟩,⟨Z2858,Z7735,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z544 91),Z4428,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6064,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2161 74),Z7126,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u57 Z3112 57)⟩,⟨⟨Z717,(R (R Z4769 u8 8) u72 72),Z717,Z717⟩,⟨Z1477,Z6358,Z1477,Z1477⟩,⟨Z2377,Z7386,Z2377,Z2377⟩,(R u56 Z3279 56)⟩,⟨⟨Z883,(R (R Z4902 u8 8) u72 72),Z883,Z883⟩,⟨(R u91 Z1584 91),(R Z6606 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2571 116),Z7530,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3591⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3883,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u85 Z1127 85),Z5480,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1890 101),(R Z7010 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2934 121),(R Z7775 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4548,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u74 Z1350 74),Z6110,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2226 44),(R Z7151 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3174⟩,⟨⟨Z754,(R (R Z4801 u8 8) u72 72),Z754,Z754⟩,⟨Z1509,Z6458,Z1509,Z1509⟩,⟨Z2415,Z7429,Z2415,Z2415⟩,(R Z3312 u120 120)⟩,⟨⟨(R Z932 u66 66),Z5065,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1623,Z6887,Z1623,Z1623⟩,⟨Z2632,(R Z7635 u104 104),Z2632,Z2632⟩,Z3637⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4028 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1178 85),Z5707,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1960 37),Z7066,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z669 u69 69),Z4652,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1389 91),Z6238,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2296 37),Z7310,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R Z3210 u118 118)⟩,⟨⟨Z774,(R (R Z4835 u8 8) u72 72),Z774,Z774⟩,⟨Z1530,Z6491,Z1530,Z1530⟩,⟨(R u44 Z2441 44),(R Z7453 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3385⟩,⟨⟨(R u91 Z980 91),Z5100,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,(R Z6924 u104 104),Z1650,Z1650⟩,⟨(R u116 Z2697 116),(R Z7661 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1032 68),Z5181,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z1752,Z6954,Z1752,Z1752⟩,⟨(R u54 (R Z2778 u38 38) 54),Z7704,(R u54 (R Z2778 u38 38) 54),(R u54 (R Z2778 u38 38) 54)⟩⟩,⟨⟨(R u74 Z492 74),Z4280,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u56 Z1216 56),Z5872,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u121 Z2106 121),Z7108,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z705,(R (R Z4755 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1427 91),(R Z6317 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),Z7353,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3265⟩,⟨⟨(R Z825 u72 72),(R (R Z4874 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1552,Z6548,Z1552,Z1552⟩,⟨(R u57 Z2490 57),Z7511,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u54 Z1108 54),Z5365,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1817,Z6991,Z1817,Z1817⟩,⟨(R u56 Z2869 56),(R Z7742 u104 104),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4464,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6069 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,Z7131,Z2170,Z2170⟩,(R u121 Z3136 121)⟩,⟨⟨Z727,(R (R Z4775 u8 8) u72 72),Z727,Z727⟩,⟨(R u85 Z1487 85),Z6366,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2381,Z7401,Z2381,Z2381⟩,(R u56 Z3284 56)⟩,⟨⟨Z901,(R Z4956 u36 36),Z901,Z901⟩,⟨(R u91 Z1591 91),(R Z6612 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2583 116),Z7537,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3602⟩⟩,⟨⟨⟨Z247,(R (R Z3983 u8 8) u72 72),Z247,Z247⟩,⟨Z1135,Z5587,Z1135,Z1135⟩,⟨(R u101 Z1895 101),Z7022,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2938 121),Z7789,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z621,(R Z4584 u36 36),Z621,Z621⟩,⟨(R u27 Z1371 27),Z6124,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 Z2233 44),Z7172,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3187⟩,⟨⟨Z759,(R (R Z4805 u8 8) u72 72),Z759,Z759⟩,⟨Z1513,(R Z6462 u104 104),Z1513,Z1513⟩,⟨Z2429,Z7435,Z2429,Z2429⟩,Z3317⟩,⟨⟨Z936,Z5072,Z936,Z936⟩,⟨Z1634,Z6892,Z1634,Z1634⟩,⟨(R u116 Z2676 116),Z7642,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3644⟩⟩,⟨⟨⟨Z326,(R (R Z4048 u8 8) u72 72),Z326,Z326⟩,⟨Z1183,(R Z5765 u36 36),Z1183,Z1183⟩,⟨(R u37 Z1970 37),Z7072,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z674,Z4684,Z674,Z674⟩,⟨(R u91 Z1393 91),Z6252,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2310 101),Z7315,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3233⟩,⟨⟨Z780,(R (R Z4842 u8 8) u72 72),Z780,Z780⟩,⟨Z1534,(R Z6501 u104 104),Z1534,Z1534⟩,⟨(R u44 Z2447 44),Z7460,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3443⟩,⟨⟨Z990,Z5115,Z990,Z990⟩,⟨Z1654,Z6931,Z1654,Z1654⟩,⟨(R u54 (R u37 Z2703 37) 54),Z7673,(R u54 (R u37 Z2703 37) 54),(R u54 (R u37 Z2703 37) 54)⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1015 u4 4) u52 52),Z5146,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6937,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7687,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4156,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),Z5793,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1995 101),Z7081,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z685,Z4728,Z685,Z685⟩,⟨(R u27 Z1398 27),Z6270,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2320 101),Z7334,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3241⟩,⟨⟨(R Z801 u8 8),(R (R Z4852 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1539,Z6512,Z1539,Z1539⟩,⟨(R u44 Z2452 44),Z7474,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1070 85),Z5215,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1765,(R Z6974 u104 104),Z1765,Z1765⟩,⟨Z2845,Z7718,Z2845,Z2845⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4324,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1238,Z6042,Z1238,Z1238⟩,⟨(R u44 Z2128 44),Z7116,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u74 Z710 74),(R (R Z4760 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1447,Z6328,Z1447,Z1447⟩,⟨Z2366,(R Z7362 u104 104),Z2366,Z2366⟩,(R u56 Z3272 56)⟩,⟨⟨(R u1 Z840 1),(R (R Z4883 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1560 27),Z6568,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2537,Z7517,Z2537,Z2537⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3868,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u54 Z1113 54),Z5443,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u37 Z1878 37),Z6999,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u57 Z2915 57),Z7757,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z565,Z4512,Z565,Z565⟩,⟨(R Z1328 u10 10),Z6080,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2214,Z7139,Z2214,Z2214⟩,(R u121 Z3150 121)⟩,⟨⟨Z737,(R (R Z4782 u8 8) u72 72),Z737,Z737⟩,⟨Z1502,Z6380,Z1502,Z1502⟩,⟨Z2401,Z7409,Z2401,Z2401⟩,Z3297⟩,⟨⟨Z914,Z5022,Z914,Z914⟩,⟨Z1603,(R Z6626 u104 104),Z1603,Z1603⟩,⟨(R Z2616 u52 52),(R Z7545 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3615⟩⟩,⟨⟨⟨Z293,(R (R Z4000 u8 8) u72 72),Z293,Z293⟩,⟨Z1156,(R Z5663 u36 36),Z1156,Z1156⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7036,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2943 121),(R Z7810 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z643,Z4616,Z643,Z643⟩,⟨(R u91 Z1381 91),(R Z6138 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7299 u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3200⟩,⟨⟨Z765,(R (R Z4815 u8 8) u72 72),Z765,Z765⟩,⟨Z1522,Z6474,Z1522,Z1522⟩,⟨Z2434,Z7443,Z2434,Z2434⟩,Z3373⟩,⟨⟨(R u91 Z964 91),Z5089,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1642,Z6900,Z1642,Z1642⟩,⟨(R u116 Z2687 116),Z7650,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3752,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1022 116),Z5159,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6944,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u56 (R u54 Z2757 54) 56),Z7692,(R u56 (R u54 Z2757 54) 56),(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4180,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1199,Z5816,Z1199,Z1199⟩,⟨(R u101 Z1999 101),Z7086,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 Z698 74),(R (R Z4740 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1403 27),Z6302,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2341,Z7341,Z2341,Z2341⟩,Z3251⟩,⟨⟨Z809,(R (R (R Z4860 u8 8) u36 36) u72 72),Z809,Z809⟩,⟨Z1543,Z6534,Z1543,Z1543⟩,⟨Z2465,Z7501,Z2465,Z2465⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3833,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5283,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1789 u36 36),Z6981,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2855 u120 120),Z7726,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4364,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R Z1252 u72 72) u120 120),Z6056,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u74 Z2150 74),(R Z7120 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,Z3105⟩,⟨⟨(R u74 Z714 74),(R (R Z4766 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1473 u21 21),Z6344,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2374,(R Z7372 u104 104),Z2374,Z2374⟩,Z3276⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4891 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1570 27),Z6598,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u54 Z2558 54),Z7525,(R u54 Z2558 54),(R u54 Z2558 54)⟩,Z3577⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3880,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u85 Z1123 85),Z5476,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1885 37),Z7004,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2931 121),(R Z7770 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 (R u68 Z593 68) 74),Z4532,(R u74 (R u68 Z593 68) 74),(R u74 (R u68 Z593 68) 74)⟩,⟨Z1344,Z6096,Z1344,Z1344⟩,⟨(R Z2221 u108 108),(R Z7146 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u54 Z3167 54)⟩,⟨⟨Z751,(R (R Z4792 u8 8) u72 72),Z751,Z751⟩,⟨Z1506,Z6454,Z1506,Z1506⟩,⟨Z2407,Z7425,Z2407,Z2407⟩,Z3306⟩,⟨⟨Z924,Z5033,Z924,Z924⟩,⟨Z1620,Z6684,Z1620,Z1620⟩,⟨(R u116 Z2626 116),Z7566,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4016 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1175 85),Z5691,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z1957 u104 104) u118 118),Z7057,(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),Z7836,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4640,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1385 91),Z6162,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),Z7306,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3207⟩,⟨⟨Z771,(R (R (R Z4828 u8 8) u36 36) u72 72),Z771,Z771⟩,⟨Z1527,Z6488,Z1527,Z1527⟩,⟨Z2438,Z7448,Z2438,Z2438⟩,Z3380⟩,⟨⟨(R u91 Z973 91),Z5096,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1647,Z6921,Z1647,Z1647⟩,⟨(R (R u116 Z2694 116) u120 120),Z7655,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1029 68),Z5176,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6950,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 (R u54 Z2766 54) 56),Z7699,(R u56 (R u54 Z2766 54) 56),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨(R u74 Z486 74),Z4252,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u56 Z1208 56),Z5825,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u121 Z2093 121),Z7093,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z702 74),(R (R Z4752 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1424 91),Z6310,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),Z7347,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3260⟩,⟨⟨Z819,(R (R Z4869 u8 8) u72 72),Z819,Z819⟩,⟨Z1547,(R Z6538 u104 104),Z1547,Z1547⟩,⟨(R (R Z2483 u104 104) u108 108),Z7506,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3510⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3841,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5338,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1813,Z6986,Z1813,Z1813⟩,⟨(R u56 (R u54 Z2861 54) 56),Z7736,(R u56 (R u54 Z2861 54) 56),(R u56 (R u54 Z2861 54) 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4444,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6065,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u74 Z2162 74),Z7127,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u57 Z3117 57)⟩,⟨⟨Z721,(R (R Z4771 u8 8) u72 72),Z721,Z721⟩,⟨(R u85 Z1481 85),Z6360,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2378,Z7390,Z2378,Z2378⟩,(R u56 Z3281 56)⟩,⟨⟨Z894,(R (R Z4903 u8 8) u72 72),Z894,Z894⟩,⟨(R u91 Z1585 91),(R Z6607 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2577,(R Z7531 u104 104),Z2577,Z2577⟩,Z3593⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3886,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1129 85),Z5481,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1891 101),(R Z7011 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2935 121),Z7782,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 (R u68 Z605 68) 74),Z4552,(R u74 (R u68 Z605 68) 74),(R u74 (R u68 Z605 68) 74)⟩,⟨(R u74 Z1352 74),Z6114,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2227 44),Z7158,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u54 Z3176 54)⟩,⟨⟨Z755,(R (R Z4802 u8 8) u72 72),Z755,Z755⟩,⟨Z1510,Z6459,Z1510,Z1510⟩,⟨Z2417,Z7432,Z2417,Z2417⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z933 u66 66),Z5066,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1626,Z6889,Z1626,Z1626⟩,⟨Z2639,Z7637,Z2639,Z2639⟩,Z3639⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z4032 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1180,Z5736,Z1180,Z1180⟩,⟨(R u37 Z1961 37),Z7067,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z670 u69 69),Z4664,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1390 91),Z6246,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2299,Z7311,Z2299,Z2299⟩,Z3211⟩,⟨⟨Z775,(R (R Z4837 u8 8) u72 72),Z775,Z775⟩,⟨Z1531,Z6492,Z1531,Z1531⟩,⟨(R u44 Z2442 44),Z7455,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3386⟩,⟨⟨(R u91 Z982 91),Z5101,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1651,Z6926,Z1651,Z1651⟩,⟨(R (R u116 Z2698 116) u120 120),(R Z7662 u104 104),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1033 116),Z5182,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1760 u66 66),Z6957,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2806,(R Z7706 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z497 74),Z4284,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u56 Z1219 56),Z6030,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2112,Z7109,Z2112,Z2112⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z706,(R (R Z4756 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1428 91),(R Z6318 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),(R Z7354 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u56 Z3266 56)⟩,⟨⟨Z826,(R (R Z4875 u8 8) u72 72),Z826,Z826⟩,⟨Z1553,Z6552,Z1553,Z1553⟩,⟨(R u121 Z2516 121),Z7512,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,Z5388,Z1109,Z1109⟩,⟨(R u116 Z1847 116),Z6992,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u56 (R u54 Z2873 54) 56),(R Z7743 u104 104),(R u56 (R u54 Z2873 54) 56),(R u56 (R u54 Z2873 54) 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4468,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6070 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2172 44),Z7132,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z728,(R (R Z4776 u8 8) u72 72),Z728,Z728⟩,⟨(R u85 Z1493 85),(R Z6369 u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2382,Z7402,Z2382,Z2382⟩,Z3291⟩,⟨⟨Z904,(R Z5013 u36 36),Z904,Z904⟩,⟨(R u91 Z1592 91),(R Z6621 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2587,Z7538,Z2587,Z2587⟩,Z3603⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z3984 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1138,Z5591,Z1138,Z1138⟩,⟨(R u101 Z1896 101),Z7025,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2939 121),Z7796,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z634,Z4592,Z634,Z634⟩,⟨(R u27 Z1377 27),Z6126,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2235 44),Z7293,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3188⟩,⟨⟨Z760,(R (R Z4806 u8 8) u72 72),Z760,Z760⟩,⟨Z1514,(R Z6463 u104 104),Z1514,Z1514⟩,⟨Z2430,(R Z7436 u104 104),Z2430,Z2430⟩,Z3322⟩,⟨⟨(R u27 Z941 27),Z5073,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1635,(R Z6893 u104 104),Z1635,Z1635⟩,⟨(R u116 Z2677 116),Z7643,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3645⟩⟩,⟨⟨⟨Z343,Z4088,Z343,Z343⟩,⟨Z1184,(R Z5771 u36 36),Z1184,Z1184⟩,⟨(R u37 Z1971 37),(R Z7074 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2955 57)⟩,⟨⟨Z675,Z4688,Z675,Z675⟩,⟨Z1394,Z6254,Z1394,Z1394⟩,⟨(R u101 Z2311 101),Z7318,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3234⟩,⟨⟨Z787,(R (R Z4846 u8 8) u72 72),Z787,Z787⟩,⟨Z1535,(R Z6502 u104 104),Z1535,Z1535⟩,⟨(R u44 Z2448 44),(R Z7462 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3446⟩,⟨⟨(R Z1011 u52 52),Z5116,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1655,Z6932,Z1655,Z1655⟩,⟨(R u54 (R u37 Z2708 37) 54),Z7676,(R u54 (R u37 Z2708 37) 54),(R u54 (R u37 Z2708 37) 54)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3747,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1018 68),(R Z5150 u36 36),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6938 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7688,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z352 u69 69),Z4160,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1190 85),Z5799,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1996 101),Z7083,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z686,Z4732,Z686,Z686⟩,⟨(R u27 Z1399 27),Z6272,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2322 101),(R Z7335 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3245⟩,⟨⟨(R Z802 u8 8),(R (R Z4857 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1540,Z6530,Z1540,Z1540⟩,⟨(R u44 Z2453 44),Z7477,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1072 85),Z5216,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1786 u36 36),Z6976,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2850,Z7721,Z2850,Z2850⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4328,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1248 u72 72),Z6044,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2129 44),Z7117,(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u116 Z3089 116)⟩,⟨⟨Z711,(R (R Z4761 u8 8) u72 72),Z711,Z711⟩,⟨Z1450,Z6330,Z1450,Z1450⟩,⟨Z2367,Z7365,Z2367,Z2367⟩,(R u56 Z3273 56)⟩,⟨⟨(R u65 Z859 65),(R (R Z4886 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1564 27),(R Z6570 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2541,Z7521,Z2541,Z2541⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3874,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u54 Z1114 54),Z5445,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u37 Z1879 37),Z7000,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2923 57),Z7758,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u44 Z572 44),(R Z4516 u36 36),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1329,Z6082,Z1329,Z1329⟩,⟨(R Z2217 u108 108),Z7140,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3155⟩,⟨⟨Z739,(R (R Z4783 u8 8) u72 72),Z739,Z739⟩,⟨Z1503,Z6394,Z1503,Z1503⟩,⟨Z2403,Z7410,Z2403,Z2403⟩,Z3300⟩,⟨⟨Z918,Z5026,Z918,Z918⟩,⟨Z1606,(R Z6628 u104 104),Z1606,Z1606⟩,⟨(R u116 Z2621 116),Z7552,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3616⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R (R Z4004 u8 8) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z1158,(R Z5665 u36 36),Z1158,Z1158⟩,⟨(R u101 Z1936 101),Z7053,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2944 121),(R Z7811 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z647,Z4620,Z647,Z647⟩,⟨(R u91 Z1382 91),(R Z6139 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2246 44),Z7301,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3203⟩,⟨⟨Z766,(R (R Z4819 u8 8) u72 72),Z766,Z766⟩,⟨Z1524,Z6485,Z1524,Z1524⟩,⟨Z2435,Z7444,Z2435,Z2435⟩,Z3375⟩,⟨⟨(R u91 Z967 91),Z5090,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1643,Z6917,Z1643,Z1643⟩,⟨(R u116 Z2688 116),Z7651,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z5163,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6945,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u54 Z2758 54),Z7695,(R u54 Z2758 54),(R u54 Z2758 54)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4192,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1201,Z5817,Z1201,Z1201⟩,⟨(R u101 Z2000 101),(R Z7087 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z699,(R (R Z4744 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1421 91),Z6304,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,Z7342,Z2342,Z2342⟩,Z3252⟩,⟨⟨Z810,(R (R (R Z4861 u8 8) u36 36) u72 72),Z810,Z810⟩,⟨Z1544,Z6535,Z1544,Z1544⟩,⟨Z2471,Z7502,Z2471,Z2471⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3835,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5305,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1791,Z6982,Z1791,Z1791⟩,⟨(R Z2856 u120 120),Z7732,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u27 Z531 27),Z4388,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z6060,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u74 Z2152 74),Z7122,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z715 74),(R (R Z4767 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u85 Z1475 85),Z6346,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2375,(R Z7375 u104 104),Z2375,Z2375⟩,Z3277⟩,⟨⟨(R u65 Z872 65),(R (R Z4896 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1571 27),Z6600,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u54 Z2560 54),Z7526,(R u54 Z2560 54),(R u54 Z2560 54)⟩,Z3579⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3881,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u85 Z1124 85),Z5478,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7007,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2932 121),(R Z7771 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z596 68),Z4536,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u74 Z1345 74),Z6098,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2222,(R Z7147 u104 104),Z2222,Z2222⟩,(R u54 Z3172 54)⟩,⟨⟨Z752,(R (R Z4799 u8 8) u72 72),Z752,Z752⟩,⟨Z1507,Z6456,Z1507,Z1507⟩,⟨Z2412,(R Z7426 u104 104),Z2412,Z2412⟩,Z3309⟩,⟨⟨Z927,Z5039,Z927,Z927⟩,⟨Z1621,Z6885,Z1621,Z1621⟩,⟨(R u116 Z2627 116),Z7633,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4020 u8 8) u72 72),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1176 85),Z5700,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z1958,(R Z7060 u104 104),Z1958,Z1958⟩,⟨(R u57 Z2948 57),Z7842,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4644,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1387 91),Z6164,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2285 37),Z7308,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3208 u118 118)⟩,⟨⟨Z772,(R (R Z4829 u8 8) u72 72),Z772,Z772⟩,⟨Z1528,Z6489,Z1528,Z1528⟩,⟨Z2439,Z7451,Z2439,Z2439⟩,Z3382⟩,⟨⟨(R u91 Z977 91),Z5097,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1648,Z6922,Z1648,Z1648⟩,⟨(R (R u116 Z2695 116) u120 120),Z7658,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1030 116),Z5177,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6951 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 (R u54 Z2768 54) 56),Z7700,(R u56 (R u54 Z2768 54) 56),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨(R u74 Z488 74),Z4268,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u56 Z1210 56),Z5837,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u121 Z2096 121),Z7094,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 Z703 74),(R (R Z4753 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1425 91),Z6312,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),Z7351,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3263⟩,⟨⟨Z822,(R (R Z4870 u8 8) u72 72),Z822,Z822⟩,⟨Z1549,(R Z6539 u104 104),Z1549,Z1549⟩,⟨(R (R Z2486 u104 104) u108 108),Z7507,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3512⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3854,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1095,(R Z5342 u36 36),Z1095,Z1095⟩,⟨Z1814,Z6987,Z1814,Z1814⟩,⟨(R u56 (R u54 Z2862 54) 56),Z7739,(R u56 (R u54 Z2862 54) 56),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4448,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6067,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2163 74),Z7128,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u57 Z3118 57)⟩,⟨⟨Z724,(R (R Z4772 u8 8) u72 72),Z724,Z724⟩,⟨(R u85 Z1482 85),Z6362,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2379,Z7399,Z2379,Z2379⟩,(R u56 Z3282 56)⟩,⟨⟨Z896,Z4906,Z896,Z896⟩,⟨(R u91 Z1586 91),(R Z6608 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2581 116),Z7533,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3596⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z3976 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1132,Z5530,Z1132,Z1132⟩,⟨(R u101 Z1892 101),(R Z7014 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2936 121),Z7785,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z608 68),(R Z4563 u36 36),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u74 Z1353 74),Z6116,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2229 44),Z7161,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u54 Z3178 54)⟩,⟨⟨Z757,(R (R (R Z4803 u8 8) u36 36) u72 72),Z757,Z757⟩,⟨Z1511,Z6460,Z1511,Z1511⟩,⟨Z2418,Z7433,Z2418,Z2418⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z934 u66 66),Z5067,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1628,Z6890,Z1628,Z1628⟩,⟨Z2646,Z7638,Z2646,Z2646⟩,Z3641⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4040 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1181,Z5750,Z1181,Z1181⟩,⟨(R u37 Z1962 37),Z7068,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2952 57)⟩,⟨⟨Z671,Z4668,Z671,Z671⟩,⟨(R u91 Z1391 91),Z6248,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2304 101),(R Z7312 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3219⟩,⟨⟨Z776,(R (R Z4838 u8 8) u72 72),Z776,Z776⟩,⟨Z1532,Z6494,Z1532,Z1532⟩,⟨Z2444,Z7456,Z2444,Z2444⟩,Z3390⟩,⟨⟨Z985,Z5109,Z985,Z985⟩,⟨Z1652,Z6927,Z1652,Z1652⟩,⟨(R (R u116 Z2699 116) u120 120),(R Z7665 u104 104),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u68 Z1034 68) 116),Z5185,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R Z1761 u66 66),Z6971,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u56 Z2811 56),(R Z7707 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u74 Z498 74),Z4288,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1228,Z6032,Z1228,Z1228⟩,⟨Z2117,(R Z7110 u104 104),Z2117,Z2117⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z707,(R (R Z4757 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1429 91),(R Z6319 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2356,Z7356,Z2356,Z2356⟩,(R u56 Z3269 56)⟩,⟨⟨(R Z827 u72 72),(R (R Z4876 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1554 27),Z6562,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2519 121),Z7513,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u54 Z1110 54),Z5401,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨(R u68 Z1848 68),(R Z6993 u104 104),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u56 (R u54 Z2874 54) 56),(R Z7746 u104 104),(R u56 (R u54 Z2874 54) 56),(R u56 (R u54 Z2874 54) 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4472,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6071 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2175 44),Z7135,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z729,(R (R Z4777 u8 8) u72 72),Z729,Z729⟩,⟨Z1496,(R Z6370 u104 104),Z1496,Z1496⟩,⟨Z2388,(R Z7403 u104 104),Z2388,Z2388⟩,Z3293⟩,⟨⟨Z906,(R Z5014 u36 36),Z906,Z906⟩,⟨(R u91 Z1596 91),(R Z6622 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u118 118),(R Z7540 u104 104),(R Z2592 u118 118),(R Z2592 u118 118)⟩,Z3604⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z3988 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1147 u118 118),Z5601,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1898 101),Z7026,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2940 121),(R Z7803 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z639,Z4596,Z639,Z639⟩,⟨(R u91 Z1378 91),Z6128,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2236 44),Z7295,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3194⟩,⟨⟨Z761,(R (R Z4810 u8 8) u72 72),Z761,Z761⟩,⟨Z1517,(R Z6464 u104 104),Z1517,Z1517⟩,⟨Z2431,Z7438,Z2431,Z2431⟩,Z3339⟩,⟨⟨(R u27 Z945 27),Z5082,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1636,Z6895,Z1636,Z1636⟩,⟨(R u116 Z2681 116),(R Z7644 u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4092,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1186 85),(R Z5772 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1972 37),Z7076,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2956 57)⟩,⟨⟨Z679,Z4692,Z679,Z679⟩,⟨(R u27 Z1395 27),Z6258,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2313 101),Z7319,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3236⟩,⟨⟨Z796,(R (R Z4848 u8 8) u72 72),Z796,Z796⟩,⟨Z1536,(R Z6503 u104 104),Z1536,Z1536⟩,⟨Z2449,(R Z7463 u104 104),Z2449,Z2449⟩,Z3449⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z5127,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1656,Z6934,Z1656,Z1656⟩,⟨(R u101 Z2738 101),Z7677,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3749,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1019 116),(R Z5151 u36 36),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6940,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u56 (R u54 Z2754 54) 56),(R Z7689 u104 104),(R u56 (R u54 Z2754 54) 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,⟨Z1193,Z5809,Z1193,Z1193⟩,⟨(R u101 Z1997 101),Z7084,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z687,(R (R Z4733 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1400 27),Z6274,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,Z7337,Z2329,Z2329⟩,Z3246⟩,⟨⟨(R Z803 u8 8),(R (R Z4858 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1541,Z6532,Z1541,Z1541⟩,⟨(R u44 Z2454 44),Z7481,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3472⟩⟩,⟨⟨⟨Z88,Z3828,Z88,Z88⟩,⟨(R u85 Z1073 85),Z5233,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1787 u36 36),Z6977,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2853 u120 120),Z7722,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4348,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1249 u120 120),Z6048,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2131 44),Z7118,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u116 Z3096 116)⟩,⟨⟨Z712,(R (R Z4762 u8 8) u72 72),Z712,Z712⟩,⟨(R Z1469 u21 21),Z6332,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2368,Z7368,Z2368,Z2368⟩,Z3274⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4887 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1565 27),(R Z6572 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u54 Z2547 54),Z7522,(R u54 Z2547 54),(R u54 Z2547 54)⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3875,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u54 Z1115 54),Z5452,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u37 Z1880 37),(R Z7001 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2929 57),Z7762,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u44 Z584 44),Z4524,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1330 u10 10),Z6084,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2219 u108 108),Z7143,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3158⟩,⟨⟨Z742,(R (R Z4785 u8 8) u72 72),Z742,Z742⟩,⟨Z1504,Z6450,Z1504,Z1504⟩,⟨Z2404,Z7423,Z2404,Z2404⟩,Z3302⟩,⟨⟨Z920,Z5029,Z920,Z920⟩,⟨Z1614,Z6656,Z1614,Z1614⟩,⟨(R u116 Z2623 116),Z7555,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R (R Z4008 u8 8) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z1167,(R Z5670 u36 36),Z1167,Z1167⟩,⟨(R u101 Z1938 101),Z7054,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2945 121),(R Z7817 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z656,Z4621,Z656,Z656⟩,⟨(R u91 Z1383 91),(R Z6140 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7302,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R Z3205 u118 118)⟩,⟨⟨Z768,(R (R Z4826 u8 8) u72 72),Z768,Z768⟩,⟨Z1525,Z6486,Z1525,Z1525⟩,⟨(R u44 Z2436 44),(R Z7445 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3376⟩,⟨⟨(R u91 Z970 91),Z5091,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1645,Z6918,Z1645,Z1645⟩,⟨(R u116 Z2689 116),(R Z7652 u104 104),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1027 68),Z5165,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1712,Z6947,Z1712,Z1712⟩,⟨(R u54 Z2762 54),Z7696,(R u54 Z2762 54),(R u54 Z2762 54)⟩⟩,⟨⟨(R u65 Z443 65),Z4196,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u56 Z1205 56),Z5820,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2009 u104 104),Z7089,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2981 121)⟩,⟨⟨Z700,(R (R Z4745 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1422 91),Z6306,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,Z7343,Z2345,Z2345⟩,Z3257⟩,⟨⟨Z813,(R (R (R Z4862 u8 8) u36 36) u72 72),Z813,Z813⟩,⟨Z1545,Z6536,Z1545,Z1545⟩,⟨Z2477,Z7503,Z2477,Z2477⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3837,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5312,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1811,Z6983,Z1811,Z1811⟩,⟨(R Z2857 u120 120),(R Z7733 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4392,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6062,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2160,Z7123,Z2160,Z2160⟩,(R u57 Z3111 57)⟩,⟨⟨(R u74 Z716 74),(R (R Z4768 u8 8) u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1476,Z6354,Z1476,Z1476⟩,⟨Z2376,(R Z7376 u104 104),Z2376,Z2376⟩,(R u56 Z3278 56)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4901 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1580 91),(R Z6605 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2570 116),Z7529,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3882,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u85 Z1126 85),Z5479,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1889 101),Z7008,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2933 121),(R Z7774 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 (R u68 Z602 68) 74),Z4544,(R u74 (R u68 Z602 68) 74),(R u74 (R u68 Z602 68) 74)⟩,⟨(R u74 Z1347 74),Z6100,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2224 44),(R Z7150 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u54 Z3173 54)⟩,⟨⟨Z753,(R (R Z4800 u8 8) u72 72),Z753,Z753⟩,⟨Z1508,Z6457,Z1508,Z1508⟩,⟨Z2414,Z7428,Z2414,Z2414⟩,(R Z3311 u120 120)⟩,⟨⟨(R Z930 u66 66),Z5058,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1622,Z6886,Z1622,Z1622⟩,⟨(R u116 Z2630 116),Z7634,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3635⟩⟩,⟨⟨⟨Z300,(R (R Z4024 u8 8) u72 72),Z300,Z300⟩,⟨(R u85 Z1177 85),Z5705,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1959 37),Z7062,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z668 u69 69),Z4648,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1388 91),Z6168,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2291 37),Z7309,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3209 u118 118)⟩,⟨⟨Z773,(R (R Z4831 u8 8) u72 72),Z773,Z773⟩,⟨Z1529,Z6490,Z1529,Z1529⟩,⟨(R u44 Z2440 44),Z7452,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3384⟩,⟨⟨(R u91 Z979 91),Z5099,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1649,Z6923,Z1649,Z1649⟩,⟨(R (R u116 Z2696 116) u120 120),Z7659,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z5180,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R Z1737 u38 38),Z6953,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u54 Z2771 54),Z7703,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R u74 Z491 74),Z4272,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u56 Z1214 56),Z5866,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u121 Z2102 121),Z7107,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 Z704 74),(R (R Z4754 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1426 91),Z6314,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),Z7352,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3264⟩,⟨⟨(R Z824 u72 72),(R (R Z4871 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1550,(R Z6540 u104 104),Z1550,Z1550⟩,⟨(R (R Z2487 u104 104) u108 108),Z7510,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3858,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1107,Z5361,Z1107,Z1107⟩,⟨Z1815,Z6990,Z1815,Z1815⟩,⟨(R u56 (R u54 Z2863 54) 56),Z7740,(R u56 (R u54 Z2863 54) 56),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4460,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6068,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2164 u108 108),(R Z7129 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z726,(R (R Z4773 u8 8) u72 72),Z726,Z726⟩,⟨Z1483,Z6364,Z1483,Z1483⟩,⟨Z2380,Z7400,Z2380,Z2380⟩,Z3283⟩,⟨⟨Z898,Z4914,Z898,Z898⟩,⟨(R u91 Z1590 91),(R Z6610 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2582 116),Z7534,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3598⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z3980 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1133,Z5584,Z1133,Z1133⟩,⟨(R u101 Z1894 101),(R Z7015 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2937 121),Z7786,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z618,(R Z4568 u36 36),Z618,Z618⟩,⟨Z1355,Z6122,Z1355,Z1355⟩,⟨(R u44 Z2230 44),Z7165,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3181⟩,⟨⟨Z758,(R (R Z4804 u8 8) u72 72),Z758,Z758⟩,⟨Z1512,(R Z6461 u104 104),Z1512,Z1512⟩,⟨Z2427,Z7434,Z2427,Z2427⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z935 u66 66),Z5071,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z1631,Z6891,Z1631,Z1631⟩,⟨(R u116 Z2675 116),Z7641,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3642⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z4044 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1182,(R Z5761 u36 36),Z1182,Z1182⟩,⟨(R u37 Z1969 37),Z7070,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z673,Z4672,Z673,Z673⟩,⟨(R u91 Z1392 91),Z6250,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2307 101),Z7314,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3232⟩,⟨⟨Z777,(R (R Z4840 u8 8) u72 72),Z777,Z777⟩,⟨Z1533,Z6496,Z1533,Z1533⟩,⟨(R u44 Z2446 44),Z7459,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3441⟩,⟨⟨Z989,Z5113,Z989,Z989⟩,⟨Z1653,Z6930,Z1653,Z1653⟩,⟨Z2700,(R Z7666 u104 104),Z2700,Z2700⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3811,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u116 (R u68 Z1035 68) 116),Z5190,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R Z1762 u66 66),Z6972,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u56 Z2813 56),(R Z7710 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u74 Z501 74),Z4308,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1229,Z6038,Z1229,Z1229⟩,⟨(R u44 Z2118 44),Z7112,(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z708 74),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1430 91),(R Z6320 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2361,Z7360,Z2361,Z2361⟩,Z3270⟩,⟨⟨(R Z829 u72 72),(R (R Z4877 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1558 27),Z6564,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2523 121),(R Z7514 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u54 Z1111 54),Z5431,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6995,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u56 (R u54 Z2875 54) 56),(R Z7747 u104 104),(R u56 (R u54 Z2875 54) 56),(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4488,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1307,(R Z6072 u104 104),Z1307,Z1307⟩,⟨(R u44 Z2179 44),Z7136,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z732,(R (R Z4778 u8 8) u72 72),Z732,Z732⟩,⟨Z1500,(R Z6371 u104 104),Z1500,Z1500⟩,⟨Z2389,Z7405,Z2389,Z2389⟩,Z3294⟩,⟨⟨Z908,(R Z5018 u36 36),Z908,Z908⟩,⟨(R u91 Z1597 91),(R Z6623 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,(R Z7541 u104 104),Z2594,Z2594⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z3992 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1148,Z5636,Z1148,Z1148⟩,⟨(R u101 Z1899 101),Z7029,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2941 121),(R Z7806 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z640,Z4600,Z640,Z640⟩,⟨(R u91 Z1379 91),Z6132,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2239 44),Z7296,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3196⟩,⟨⟨Z763,(R (R Z4811 u8 8) u72 72),Z763,Z763⟩,⟨Z1519,Z6470,Z1519,Z1519⟩,⟨Z2432,Z7439,Z2432,Z2432⟩,Z3341⟩,⟨⟨(R u27 Z954 27),Z5086,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,Z6896,Z1640,Z1640⟩,⟨(R u116 Z2682 116),Z7646,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4096,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1187 85),Z5789,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1973 37),Z7077,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z680,Z4704,Z680,Z680⟩,⟨(R u27 Z1396 27),(R Z6262 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2316 101),Z7332,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3239⟩,⟨⟨(R Z798 u8 8),(R (R Z4850 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1537,(R Z6504 u104 104),Z1537,Z1537⟩,⟨Z2450,(R Z7466 u104 104),Z2450,Z2450⟩,Z3463⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z5132,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1657,Z6935,Z1657,Z1657⟩,⟨(R u101 Z2740 101),Z7680,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33423 ok33423)
