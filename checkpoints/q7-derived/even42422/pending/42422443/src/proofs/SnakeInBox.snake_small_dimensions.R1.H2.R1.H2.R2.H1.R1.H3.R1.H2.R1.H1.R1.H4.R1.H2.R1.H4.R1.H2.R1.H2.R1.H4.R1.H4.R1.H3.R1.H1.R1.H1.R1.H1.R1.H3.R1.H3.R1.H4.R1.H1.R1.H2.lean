import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s39138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391763) (lf 7674728324857902694426) (lf 57349)) (node (lf 8486285992611741450374) (lf 1116994971498381370) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 9150593984532266614870) (lf 1679555) (lf 1679555)) (node (lf 132506789404873) (lf 7305550239107557474312) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1188963496369373188) (lf 3260747) (lf 103365904662576) (lf 1188963496369373188)) (node (lf 11879686313) (lf 1117019164512288870) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 990868890009886732) (lf 1744981) (lf 1744981)) (node (lf 132507192090855) (lf 8707854069482969071624) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 954848893111255172) (lf 3539325) (lf 8560280138883256778800) (lf 954848893111255172)) (node (lf 105016045559963) (lf 1117024659453181980) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718556701) (lf 120952453488676) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549861) (lf 8560136003903971360780) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832345229) (lf 837761894164414504) (lf 8707908158857985982556) (lf 14832345229)) (node (lf 1581245) (lf 9298167911833444024360) (lf 1581245) (lf 1581245)) (node (lf 1876069) (lf 1112511166905303108) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 8117360104038119899150) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204357) (lf 3309861) (lf 8707854079378573721626) (lf 1204357)) (node (lf 128104984289447) (lf 117661167542358) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906513101) (lf 98415417786376) (lf 15906513101) (lf 15906513101)) (node (lf 9150666052579048063144) (lf 846751500763168776) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1269899) (lf 3211615) (lf 108864805060676) (lf 1269899)) (node (lf 11363716799950966136882) (lf 1080956279746527256) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376054855) (lf 12013649934) (lf 6376054855) (lf 6376054855)) (node (lf 132507192107217) (lf 8190993956846249820172) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 954846693215076376) (lf 8781713131959281877052) (lf 1253401)) (node (lf 68723839311901) (lf 131952939434024) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701911) (lf 13154803780) (lf 69825498701911) (lf 69825498701911)) (node (lf 8121131113) (lf 8191291194421656813580) (lf 8121131113) (lf 8121131113))) (node (node (lf 12819095707) (lf 1116985074618007563) (lf 12819095707) (lf 12819095707)) (node (lf 11953940565910645915652) (lf 864793394579767354) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 130307497681093) (lf 1044943977214443590) (lf 130307497681093) (lf 130307497681093)) (node (lf 17114833121) (lf 8560172033800502018062) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 936845484885409828) (lf 2483101701)) (node (lf 129754989961356) (lf 1035944475614822484) (lf 129754989961356) (lf 129754989961356)) (node (lf 7449862223) (lf 990866692798906376) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 129751499767816) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574514024582) (lf 3211625) (lf 129756331606096) (lf 7600842271574514024582)) (node (lf 1564851) (lf 1080987066072563736) (lf 1564851) (lf 1564851)) (node (lf 8120885273) (lf 1044933529370951694) (lf 8120885273) (lf 8120885273)) (node (lf 958563) (lf 792710503452672012) (lf 958563) (lf 958563))) (node (node (lf 85231410240267290920763402) (lf 109961632899100) (lf 8707863109667572662340) (lf 85231410240267290920763402)) (node (lf 9298023808194401697948) (lf 900822191330246696) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699579551) (lf 882803945067020336) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599003) (lf 6493947546356924235790) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286297) (lf 126456924831846) (lf 1286297) (lf 1286297)) (node (lf 118210990497927) (lf 1080987067548958766) (lf 118210990497927) (lf 118210990497927)) (node (lf 108203214782563847118798886) (lf 1112518864292118608) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 1144052860462170336) (lf 8707854072781503954958) (lf 1144052860462170336) (lf 1144052860462170336)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 1071965570347876388) (lf 2617368583)) (node (lf 131404458745999) (lf 131956428857440) (lf 131404458745999) (lf 131404458745999)) (node (lf 184724396580942) (lf 806241099718197260) (lf 184724396580942) (lf 184724396580942)) (node (lf 130307497500845) (lf 8560172030501967134728) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1712305) (lf 3391859) (lf 8191237171017337569328) (lf 1712305)) (node (lf 3825541145) (lf 9297915703657241051164) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 96760446189604) (lf 14832853203) (lf 14832853203)) (node (lf 1859795) (lf 122055186694156) (lf 1859795) (lf 1859795))) (node (node (lf 1279055281468424204) (lf 837756401438113822) (lf 8781650087062056714310) (lf 1279055281468424204)) (node (lf 12819325087) (lf 1035937876733116456) (lf 12819325087) (lf 12819325087)) (node (lf 15101321425) (lf 1112519961656279088) (lf 15101321425) (lf 15101321425)) (node (lf 16980599021) (lf 999877188910350350) (lf 16980599021) (lf 16980599021))) (node (node (lf 10773348921001831055364) (lf 109964250480692) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128106595131529) (lf 1117010368754810966) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870067985174806694) (lf 76974940848136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211529) (lf 96767358402586) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548869) (lf 3490073) (lf 7674737332057157451802) (lf 548869)) (node (lf 31339370061861) (lf 1144021520219095098) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695939) (lf 1080989269927690336) (lf 1695939) (lf 1695939)) (node (lf 128108608430249) (lf 8559928836122088685576) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11342520455) (lf 3211601) (lf 120958090969136) (lf 11342520455)) (node (lf 8855301943827497320616) (lf 138554572824700) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 7852433477) (lf 999897532962947084) (lf 7852433477) (lf 7852433477)) (node (lf 131407411994799) (lf 8781650052977196253192) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954862087519273092) (lf 3441023) (lf 8707863098672456384560) (lf 954862087519273092)) (node (lf 9224227824150620029082) (lf 1080956280149180446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492372788973043740) (lf 122057803939876) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443547829) (lf 8117450174931155845132) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832607389) (lf 109962438205480) (lf 8781695136252470034526) (lf 14832607389)) (node (lf 565315) (lf 1080990365681238056) (lf 565315) (lf 565315)) (node (lf 59930162520101) (lf 1112518863486812228) (lf 59930162520101) (lf 59930162520101)) (node (lf 14093884496544365527102) (lf 8781442890692871716878) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1204359) (lf 3440943) (lf 11811553316) (lf 1204359)) (node (lf 828759099802173576) (lf 16107765771) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15906611405) (lf 9127780360) (lf 15906611405) (lf 15906611405)) (node (lf 1925227) (lf 990866690986508296) (lf 1925227) (lf 1925227))) (node (node (lf 147336437276682) (lf 3514795) (lf 127556503011396) (lf 147336437276682)) (node (lf 466983) (lf 131952939302936) (lf 466983) (lf 466983)) (node (lf 118211661586583) (lf 882783596854009870) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192074417) (lf 693631310845132812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253527) (lf 1008913529116033048) (lf 8560181070686570725444) (lf 1253527)) (node (lf 103916399665325) (lf 8264925063722461151272) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451359) (lf 13960110160) (lf 69825364451359) (lf 69825364451359)) (node (lf 136905641238713) (lf 8191345237617185357836) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12819095695) (lf 1134999473395925003) (lf 12819095695) (lf 12819095695)) (node (lf 8412670172896167502018) (lf 131954281644096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134706081079493) (lf 990906273405468723) (lf 134706081079493) (lf 134706081079493)) (node (lf 17114800321) (lf 8117459183229922230286) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 1071953475719790628) (lf 4630814725)) (node (lf 61026184060967) (lf 1135023663659057236) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966989007) (lf 1112516660436992008) (lf 14966989007) (lf 14966989007)) (node (lf 200119438647402) (lf 7674638242969750470664) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 1171593) (lf 3195245) (lf 129757136912476) (lf 1171593)) (node (lf 1564823) (lf 1080950782456741916) (lf 1564823) (lf 1564823)) (node (lf 8120967193) (lf 1062927585371848718) (lf 8120967193) (lf 8120967193)) (node (lf 111830139851395718072385586) (lf 936825693676011532) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957989897410068490) (lf 963856091493089308) (lf 8781713136357328388164) (lf 85232590957989897410068490)) (node (lf 4362592303) (lf 9150422822457658785832) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161129118) (lf 1112497971423395888) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16846250171) (lf 8117261024846317568014) (lf 16846250171) (lf 16846250171))) (node (node (lf 1581209) (lf 16107724972) (lf 1581209) (lf 1581209)) (node (lf 7896134315035445444742) (lf 1135039059573309492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777123) (lf 1112519963803762768) (lf 131407277777123) (lf 131407277777123)) (node (lf 1144050660901912768) (lf 8781650056275731136526) (lf 1144050660901912768) (lf 1144050660901912768)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 1062963868517138468) (lf 9597689991)) (node (lf 1071961176731410574) (lf 1135030260728823904) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15101206729) (lf 846775145632071692) (lf 15101206729) (lf 15101206729)) (node (lf 9298240007368015970476) (lf 8117459179931387346952) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237139) (lf 3375481) (lf 7674737344151785357360) (lf 1237139)) (node (lf 12416622761) (lf 109962706780188) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 103358119960612) (lf 16846151899) (lf 16846151899)) (node (lf 2007157) (lf 6936768482219049484300) (lf 2007157) (lf 2007157))) (node (node (lf 10537361549) (lf 1008893187278503966) (lf 8560280156475442823248) (lf 10537361549)) (node (lf 17114325151) (lf 7896161319033439420456) (lf 17114325151) (lf 17114325151)) (node (lf 15101305041) (lf 891816085010481203) (lf 15101305041) (lf 15101305041)) (node (lf 139105067049149) (lf 103363622961166) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3154452519) (lf 1035935128759353396) (lf 3154452519) (lf 3154452519)) (node (lf 8560226109437932765320) (lf 1035953272043389028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500754985) (lf 7305541231908302716936) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178765) (lf 114359544709146) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548871) (lf 3375389) (lf 8781541976481743814682) (lf 548871)) (node (lf 57728185999397) (lf 1026927930309902400) (lf 57728185999397) (lf 57728185999397)) (node (lf 1794243) (lf 135803645329459) (lf 1794243) (lf 1794243)) (node (lf 136904835899593) (lf 84671522357256) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13490266249) (lf 3342673) (lf 130853695766576) (lf 13490266249)) (node (lf 417827) (lf 5829873772398985314328) (lf 417827) (lf 417827)) (node (lf 134705007206597) (lf 1044912087350706188) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372026984762366017742) (lf 639588115316588556) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2080563219) (lf 13087637515) (lf 8117450201319434911804) (lf 2080563219)) (node (lf 35738222026805) (lf 837764099965665320) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 130853897093156) (lf 139103053717661) (lf 139103053717661)) (node (lf 1040503) (lf 8781532961585907662860) (lf 1040503) (lf 1040503))) (node (node (lf 34636696870927) (lf 963877533915988008) (lf 34636696870927) (lf 34636696870927)) (node (lf 1614019) (lf 9372062974519473537064) (lf 1614019) (lf 1614019)) (node (lf 59930430971941) (lf 936857579513495603) (lf 59930430971941) (lf 59930430971941)) (node (lf 17114718431) (lf 8191201123528620867598) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1335435) (lf 3211569) (lf 13959299108) (lf 1335435)) (node (lf 1044936280432255112) (lf 136352864755832) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1695823) (lf 882780298319126536) (lf 1695823) (lf 1695823)) (node (lf 7449960547) (lf 96766150443016) (lf 7449960547) (lf 7449960547))) (node (node (lf 7527046286980775231620) (lf 3391845) (lf 120959567364166) (lf 7527046286980775231620)) (node (lf 516135) (lf 1008916277895102488) (lf 516135) (lf 516135)) (node (lf 1108003719927611542) (lf 891811142040076302) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 132507057856721) (lf 7305604284502109274124) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1515673) (lf 1116976279800709144) (lf 8191291225207982391364) (lf 1515673)) (node (lf 106115557138605) (lf 7084360464600666636328) (lf 106115557138605) (lf 106115557138605)) (node (lf 105785658228184424664121374) (lf 14765416540) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8523849851) (lf 8560289126291302236172) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 107214062059566) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670172895966150788) (lf 1117009267364134996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099005867797004484) (lf 999913478498795600) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 16980582625) (lf 8781541969884674048014) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 990899676335603748) (lf 13221601413)) (node (lf 61027123585039) (lf 1026938375871692886) (lf 61027123585039) (lf 61027123585039)) (node (lf 13893165199) (lf 806222408020246540) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091627) (lf 8707655911099364409352) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155209) (lf 3342701) (lf 130856782774366) (lf 1155209)) (node (lf 2023575) (lf 6862945485923151052828) (lf 2023575) (lf 2023575)) (node (lf 1794139) (lf 846775146571595802) (lf 1794139) (lf 1794139)) (node (lf 2007251) (lf 1062926485121433612) (lf 2007251) (lf 2007251))) (node (node (lf 8043618172539944263818) (lf 131954482839580) (lf 8707800060372300988486) (lf 8043618172539944263818)) (node (lf 8523341883) (lf 8265006128515753967656) (lf 8523341883) (lf 8523341883)) (node (lf 6510338141) (lf 999895882286219312) (lf 6510338141) (lf 6510338141)) (node (lf 68727732019293) (lf 8781343811501069385742) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1335331) (lf 139651064365182) (lf 1335331) (lf 1335331)) (node (lf 114912455614661) (lf 1008916280579457088) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608413863) (lf 1044957171353976926) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227907) (lf 10335059994) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 1062970465587003428) (lf 10134610055)) (node (lf 1369129474381430824) (lf 131956697751652) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5704933395) (lf 882782500765073420) (lf 5704933395) (lf 5704933395)) (node (lf 69826438324327) (lf 8781541966586139164680) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161240211) (lf 3473785) (lf 8707755012281399296048) (lf 14161240211)) (node (lf 16711688377) (lf 1080959578549895196) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 107764152565796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566565) (lf 8117360102938608271372) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684861595) (lf 1116979578335592478) (lf 8707863116264642429008) (lf 12684861595)) (node (lf 11806208975238779568176) (lf 9298113868637915480104) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7181492323) (lf 891820490371940420) (lf 7181492323) (lf 7181492323)) (node (lf 16980484317) (lf 120955809267726) (lf 16980484317) (lf 16980484317))) (node (node (lf 11745435815) (lf 1144021519816441908) (lf 11745435815) (lf 11745435815)) (node (lf 647235) (lf 1117019164847833190) (lf 647235) (lf 647235)) (node (lf 13282196222757368004648) (lf 8559919828922833928200) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293453) (lf 7231916395095520575514) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548899) (lf 3490079) (lf 8707800036183045177370) (lf 548899)) (node (lf 57727649128457) (lf 1135014321366990912) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925259) (lf 630578722608611336) (lf 1925259) (lf 1925259)) (node (lf 136905372803241) (lf 8707556831907562078216) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 122891) (lf 3195229) (lf 120958896275516) (lf 122891)) (node (lf 1466531) (lf 1080949682676662296) (lf 1466531) (lf 1466531)) (node (lf 1098999269653364932) (lf 78068748419086) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372026984762097385646) (lf 7231763265011608305676) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429642899) (lf 94568201674776) (lf 8560181066288524214332) (lf 14429642899)) (node (lf 68723570860085) (lf 963864889532268584) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811278492) (lf 11812134960) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2089207) (lf 8560181039900245147660) (lf 2089207) (lf 2089207))) (node (node (lf 10551960982613777399830) (lf 1035935127954047016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 837768498280611892) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 990900775847247923) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 140203773386943) (lf 7305793436785970806798) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597603) (lf 3375413) (lf 15838576676) (lf 1597603)) (node (lf 103365905588364) (lf 963886881576763476) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465167) (lf 936847137911209992) (lf 5436465167) (lf 5436465167)) (node (lf 16846266603) (lf 114358336749576) (lf 16846266603) (lf 16846266603))) (node (node (lf 9961593105863866925062) (lf 3424615) (lf 130855172161606) (lf 9961593105863866925062)) (node (lf 1564857) (lf 8265096191712208519192) (lf 1564857) (lf 1564857)) (node (lf 8120885333) (lf 1112503466699915278) (lf 8120885333) (lf 8120885333)) (node (lf 16175145169) (lf 8559982881516640485388) (lf 16175145169) (lf 16175145169))) (node (node (lf 17044376608787) (lf 94568469520412) (lf 8191345268403510935620) (lf 17044376608787)) (node (lf 139100905971885) (lf 9150395800859894513704) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862871) (lf 15839158380) (lf 140202833862871) (lf 140202833862871)) (node (lf 8523833435) (lf 8781695091172493295628) (lf 8523833435) (lf 8523833435))) (node (node (lf 1302681) (lf 13423370412) (lf 1302681) (lf 1302681)) (node (lf 12027736546106338197510) (lf 131956697563236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273482311) (lf 1112516665268830288) (lf 57731273482311) (lf 57731273482311)) (node (lf 16980385985) (lf 8707800029585975410702) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 936857579513495588) (lf 1543577607)) (node (lf 131403519221927) (lf 1144031966183538774) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 12013633548) (lf 1712209) (lf 1712209)) (node (lf 139104396091621) (lf 7305793433487435923464) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14027202701) (lf 3309935) (lf 8117414165925346115632) (lf 14027202701)) (node (lf 8120639541) (lf 8264898035527627112476) (lf 8120639541) (lf 8120639541)) (node (lf 6376087635) (lf 417828) (lf 6376087635) (lf 6376087635)) (node (lf 2023603) (lf 107761535320076) (lf 2023603) (lf 2023603))) (node (node (lf 33537051025421) (lf 1135014318951071772) (lf 8707854103567829532742) (lf 33537051025421)) (node (lf 12953575611) (lf 9371810772940340330536) (lf 12953575611) (lf 12953575611)) (node (lf 1585320401457348688) (lf 1112516663121346608) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347548) (lf 882783596853886990) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 55528088969251) (lf 1035935128356700206) (lf 55528088969251) (lf 55528088969251)) (node (lf 114912455614601) (lf 1080987068756918336) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266394310) (lf 1112519965682810988) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3514795) (lf 936833390257405978) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 1071978764487606308) (lf 13356032135)) (node (lf 11879702701) (lf 1135032463510175844) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 891789700019830796) (lf 14698602707) (lf 14698602707)) (node (lf 13503584176538450182222) (lf 8707800026287440527368) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12147957893) (lf 3375485) (lf 8560226095687728234544) (lf 12147957893)) (node (lf 1531963) (lf 1080980469271134236) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 114354578415652) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980582645) (lf 8781442889593360089100) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286285) (lf 94569275416616) (lf 8781713142954398154832) (lf 1286285)) (node (lf 1441187618913452080) (lf 8412724196293774934056) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15772475619) (lf 1112510067393658948) (lf 15772475619) (lf 15772475619)) (node (lf 139104664527037) (lf 130851414065166) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15503515811) (lf 1026922978950807610) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 8265105231896812109908) (lf 876611) (lf 876611)) (node (lf 136904835916005) (lf 639585916293333000) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244303) (lf 8560081968405024210970) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3490067) (lf 8191237158922709663770) (lf 90117)) (node (lf 1384489) (lf 1116999922454822970) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 1080989269256601686) (lf 1794253) (lf 1794253)) (node (lf 132506789404841) (lf 7674485120582419595272) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1188972292462395396) (lf 3293515) (lf 107763951239216) (lf 1188972292462395396)) (node (lf 12953460909) (lf 1135033563021803622) (lf 12953460909) (lf 12953460909)) (node (lf 5704933445) (lf 990890333708189708) (lf 5704933445) (lf 5704933445)) (node (lf 140203907735783) (lf 8781641045777941495816) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519273106) (lf 3359103) (lf 8707854091473201627184) (lf 954862087519273106)) (node (lf 138001394393243) (lf 1135039057962696732) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861204) (lf 120958292295716) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549845) (lf 8781496932788888633356) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832607389) (lf 864783491727163403) (lf 8781695135152958406748) (lf 14832607389)) (node (lf 1581241) (lf 9371954888128416448552) (lf 1581241) (lf 1581241)) (node (lf 59930430972003) (lf 1044942877702815812) (lf 59930430972003) (lf 59930430972003)) (node (lf 14093884496544902529118) (lf 8191147080333092323342) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335429) (lf 3326245) (lf 8781641055673546145818) (lf 1335429)) (node (lf 128104447402121) (lf 123158725681248) (lf 128104447402121) (lf 128104447402121)) (node (lf 14832738501) (lf 74774776938504) (lf 14832738501) (lf 14832738501)) (node (lf 8855486620552901755048) (lf 882780298319003656) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1155085) (lf 3277151) (lf 114362363281476) (lf 1155085)) (node (lf 12685090997) (lf 109962706747416) (lf 12685090997) (lf 12685090997)) (node (lf 6376054807) (lf 16577052686) (lf 6376054807) (lf 6376054807)) (node (lf 132507192107185) (lf 8559928838321111941132) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1677910025) (lf 954870333587488792) (lf 7674737355146901635140) (lf 1677910025)) (node (lf 68723570810909) (lf 1116987276863143976) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690001951) (lf 13288128563) (lf 53332690001951) (lf 53332690001951)) (node (lf 8121032761) (lf 8560226075896518934540) (lf 8121032761) (lf 8121032761))) (node (node (lf 14966579355) (lf 1116985075893731368) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 131953878990906) (lf 117111747322053) (lf 117111747322053)) (node (lf 134706081112293) (lf 1071965570347876403) (lf 134706081112293) (lf 134706081112293)) (node (lf 17114833089) (lf 8707745986390446866446) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 990888681219162148) (lf 4630585349)) (node (lf 1062952877965025420) (lf 131955624009812) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989263) (lf 1044909887320383496) (lf 6375989263) (lf 6375989263)) (node (lf 68726792478821) (lf 130851011411976) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9597722761) (lf 3228009) (lf 130855843250256) (lf 9597722761)) (node (lf 1466535) (lf 9150593950447406153752) (lf 1466535) (lf 1466535)) (node (lf 8120967253) (lf 1112516660839645198) (lf 8120967253) (lf 8120967253)) (node (lf 958515) (lf 846753699786424332) (lf 958515) (lf 958515))) (node (node (lf 85232590831888008332066826) (lf 109961632309276) (lf 8781650085962545086532) (lf 85232590831888008332066826)) (node (lf 9298023808194401632412) (lf 8264979106917989695528) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918371161194702) (lf 891809487940640816) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980598971) (lf 6936669404126758780942) (lf 16980598971) (lf 16980598971))) (node (node (lf 12953297049) (lf 16107536395) (lf 12953297049) (lf 12953297049)) (node (lf 127007083520135) (lf 9150593962542034059310) (lf 127007083520135) (lf 127007083520135)) (node (lf 108203214755541699262988326) (lf 1071971067906097203) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 1144052860462170304) (lf 8781641049076476379150) (lf 1144052860462170304) (lf 1144052860462170304)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 990906273405468708) (lf 4764852231)) (node (lf 855780697969049742) (lf 131956429316192) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184724396580942) (lf 792710508217499660) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368016167116) (lf 8707745983091911983112) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 936845489046913160) (lf 3473779) (lf 8560172052492199690288) (lf 936845489046913160)) (node (lf 8120639529) (lf 810742501396086812) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 98418102239268) (lf 16846135515) (lf 16846135515)) (node (lf 1859763) (lf 127552744914956) (lf 1859763) (lf 1859763))) (node (node (lf 1279072873654468620) (lf 864777999202385950) (lf 8707908146763358076998) (lf 1279072873654468620)) (node (lf 17114325179) (lf 131954818482216) (lf 17114325179) (lf 17114325179)) (node (lf 15101321425) (lf 882808885621522483) (lf 15101321425) (lf 15101321425)) (node (lf 16980599005) (lf 1044913185855143950) (lf 16980599005) (lf 16980599005))) (node (node (lf 10773348927598900822020) (lf 963869285632622644) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035209) (lf 1035951073020133472) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 6493884492663606050824) (lf 1908841) (lf 1908841)) (node (lf 3227913) (lf 103364428267546) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 90119) (lf 3162395) (lf 8191246166121964421146) (lf 90119)) (node (lf 26940786647049) (lf 109964250579008) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794255) (lf 1080990369707769956) (lf 1794255) (lf 1794255)) (node (lf 136905372803301) (lf 8707502788712033533960) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13490004103) (lf 3244369) (lf 122057602613296) (lf 13490004103)) (node (lf 1466419) (lf 139654084452478) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 1112511163147206668) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773485231) (lf 8707908112678497615880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2080579607) (lf 3473791) (lf 8781650074967428808752) (lf 2080579607)) (node (lf 1126003273486450842) (lf 9297915704756752678942) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839492374438441811996) (lf 127555362160676) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16443416757) (lf 8191237151226128269324) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719730829) (lf 109962437615656) (lf 8781713150650979549278) (lf 121508719730829)) (node (lf 581699) (lf 1117024660258488360) (lf 581699) (lf 581699)) (node (lf 55531981545509) (lf 1071964475467087940) (lf 55531981545509) (lf 55531981545509)) (node (lf 14093884494345342271550) (lf 7231970431693979353102) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1335431) (lf 3457327) (lf 12616957988) (lf 1335431)) (node (lf 1044936280432255142) (lf 16107765899) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14832738445) (lf 806241099449761800) (lf 14832738445) (lf 14832738445)) (node (lf 7449976939) (lf 999873890375467016) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206980094170578948) (lf 3539297) (lf 129755526299716) (lf 1206980094170578948)) (node (lf 466967) (lf 1116987275789402136) (lf 466967) (lf 466967)) (node (lf 122609976533143) (lf 882803942785318926) (lf 122609976533143) (lf 122609976533143)) (node (lf 16175194321) (lf 84671790792716) (lf 16175194321) (lf 16175194321))) (node (node (lf 10268893321) (lf 1026904287253135384) (lf 8707755023276515573828) (lf 10268893321)) (node (lf 139100906021045) (lf 8412499016312405999656) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418591) (lf 13959618640) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712016057) (lf 8560280119092047478796) (lf 16712016057) (lf 16712016057))) (node (node (lf 14966579343) (lf 1134999473396146216) (lf 14966579343) (lf 14966579343)) (node (lf 7822338331541218279556) (lf 1135012670757371968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9003074085041039229124) (lf 990906275217506384) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 17114734817) (lf 8191246159524894654478) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1122437) (lf 3359035) (lf 882808885621522468) (lf 1122437)) (node (lf 34637904994319) (lf 1008923973604081750) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040730831) (lf 1062947927477813256) (lf 16040730831) (lf 16040730831)) (node (lf 1639378441399517284) (lf 8117360100739585015816) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11879440521) (lf 3244397) (lf 130856648556636) (lf 11879440521)) (node (lf 2023615) (lf 9150296715071022415900) (lf 2023615) (lf 2023615)) (node (lf 1549304248956272724) (lf 1071955127135223822) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2023669) (lf 990868890009763852) (lf 2023669) (lf 2023669))) (node (node (lf 120409073901723) (lf 1008892087766876188) (lf 8117504250012521594950) (lf 120409073901723)) (node (lf 4362592287) (lf 9297996775047603634216) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918370892693662) (lf 1112503468981616688) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846119099) (lf 8191048001141289992206) (lf 16846119099) (lf 16846119099))) (node (node (lf 1843353) (lf 136350985707640) (lf 1843353) (lf 1843353)) (node (lf 8486430125394151096454) (lf 1080969476167958586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608643271) (lf 999920069864292403) (lf 128108608643271) (lf 128108608643271)) (node (lf 1135043461647171776) (lf 8707908115977032499214) (lf 1135043461647171776) (lf 1135043461647171776)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 1071971067906097188) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 1144037463741677664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948553) (lf 846753703746043916) (lf 16174948553) (lf 16174948553)) (node (lf 9298226494919463764140) (lf 8191246156226359771144) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269907) (lf 3408249) (lf 8117459201921619902512) (lf 1269907)) (node (lf 12416622745) (lf 1008900885000749084) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 103366105989156) (lf 14967070875) (lf 14967070875)) (node (lf 8389599349) (lf 7231916387398939181068) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684861595) (lf 1008913529518686238) (lf 8707854109065387671632) (lf 12684861595)) (node (lf 1581121) (lf 8265096200508301541416) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 990895284127760444) (lf 1843421) (lf 1843421)) (node (lf 16980549869) (lf 107761669537806) (lf 16980549869) (lf 16980549869))) (node (node (lf 6912548903) (lf 131954483036212) (lf 6912548903) (lf 6912548903)) (node (lf 1044945627757707400) (lf 131956697792612) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 66527500738601) (lf 7674476113383164837896) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195149) (lf 127553684439066) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286731) (lf 3391773) (lf 8117504225823265783834) (lf 286731)) (node (lf 57727112224777) (lf 1035935129564659776) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925315) (lf 135804450734131) (lf 1925315) (lf 1925315)) (node (lf 136904835899561) (lf 6493947543058389352456) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454317793297612932) (lf 3227993) (lf 107764756545596) (lf 7379454317793297612932)) (node (lf 417811) (lf 774704908015468568) (lf 417811) (lf 417811)) (node (lf 14832804037) (lf 1071955127001006092) (lf 14832804037) (lf 14832804037)) (node (lf 9372026984762366017710) (lf 78074720927756) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838725143) (lf 123158389325835) (lf 8560172059089269456956) (lf 5838725143)) (node (lf 35738222026781) (lf 864785697729937448) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344076) (lf 135805658841124) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 974951) (lf 7674737324360576057356) (lf 974951) (lf 974951))) (node (node (lf 52228882915343) (lf 1008898684836642856) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630403) (lf 9372080988917983051816) (lf 1630403) (lf 1630403)) (node (lf 57731139018789) (lf 936857586157355078) (lf 57731139018789) (lf 57731139018789)) (node (lf 17114718399) (lf 8560136005003482988558) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1597579) (lf 3244337) (lf 14764703780) (lf 1597579)) (node (lf 130304812916909) (lf 136352865214584) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465223) (lf 882780301741817864) (lf 5436465223) (lf 5436465223)) (node (lf 8255299691) (lf 103363220307976) (lf 8255299691) (lf 8255299691))) (node (node (lf 1171471) (lf 3457381) (lf 122059079008326) (lf 1171471)) (node (lf 516119) (lf 131954818351128) (lf 516119) (lf 516119)) (node (lf 1108007568553853078) (lf 891790799531458574) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 132507057856689) (lf 7674539165976971395084) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416393353) (lf 1116999920173121560) (lf 8560226106682844512324) (lf 12416393353)) (node (lf 139101174472885) (lf 8264952085320225423400) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025195735) (lf 14898937907) (lf 123710025195735) (lf 123710025195735)) (node (lf 8389615723) (lf 8707863078881247084556) (lf 8389615723) (lf 8389615723))) (node (node (lf 8191210140077751713934) (lf 107214464712756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630279) (lf 131955758039126) (lf 1630279) (lf 1630279)) (node (lf 1099008066820260036) (lf 999913474472263760) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 16980582593) (lf 8117504219226196017166) (lf 16980582593) (lf 16980582593)))) (node (node (node (lf 1613957) (lf 3309885) (lf 999906875724562468) (lf 1613957)) (node (lf 11142112670088899641358) (lf 1035945575126450262) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16040845519) (lf 98415686221836) (lf 16040845519) (lf 16040845519)) (node (lf 132507057873069) (lf 7305757404690416893960) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14026907785) (lf 3162479) (lf 129757942218856) (lf 14026907785)) (node (lf 9076653869361316282518) (lf 7084306414808068325404) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376104027) (lf 1112503467505221658) (lf 6376104027) (lf 6376104027)) (node (lf 2007219) (lf 1071933684510392332) (lf 2007219) (lf 2007219))) (node (node (lf 8043618171440365453450) (lf 1116978478823964700) (lf 8781587036667273412678) (lf 8043618171440365453450)) (node (lf 4228243487) (lf 1080969474959999016) (lf 4228243487) (lf 4228243487)) (node (lf 53332690051153) (lf 1112511165563125808) (lf 53332690051153) (lf 53332690051153)) (node (lf 68727732019261) (lf 9529753614) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10699552943005363372067) (lf 109964250431534) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 128106595147973) (lf 131954818678848) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407143526599) (lf 1112518865231642718) (lf 131407143526599) (lf 131407143526599)) (node (lf 3252619) (lf 792718200034066458) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 1071977664975962148) (lf 11208351879)) (node (lf 167129056133160) (lf 1117018061242564708) (lf 167129056133160) (lf 167129056133160)) (node (lf 14430150867) (lf 1112496869495832588) (lf 14430150867) (lf 14430150867)) (node (lf 61030076833839) (lf 8117504215927661133832) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295670931) (lf 3539321) (lf 8781541988576371720240) (lf 14295670931)) (node (lf 12416524441) (lf 1080969474154692636) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 107760126033956) (lf 1810525) (lf 1810525)) (node (lf 8389566549) (lf 8191147079233580695564) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832345243) (lf 1134993976845107230) (lf 8781650092559614853200) (lf 14832345243)) (node (lf 1441187619047702584) (lf 8265105207707556298792) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106993846205060452603936802) (lf 1112497972765573188) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 16980484285) (lf 122055320911886) (lf 16980484285) (lf 16980484285))) (node (node (lf 11342766215) (lf 864793392365174842) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 136355549610104) (lf 745551) (lf 745551)) (node (lf 1621361843598311464) (lf 8707493781512778776584) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3326221) (lf 7305703371390492999706) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457315) (lf 8781587012478017601562) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 1144021520621748288) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478226382986) (lf 1112466082901360648) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132506789159081) (lf 8781343808202534502408) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 221195) (lf 3277149) (lf 122058407919676) (lf 221195)) (node (lf 1466515) (lf 9150287705672744402968) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 98415820439566) (lf 1761367) (lf 1761367)) (node (lf 9372022478413690945710) (lf 7305550241306580729868) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708439) (lf 878307490654584856) (lf 8707755018878469062716) (lf 14429708439)) (node (lf 68723570860061) (lf 1008900885806055464) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298154428528259072156) (lf 16577331248) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2023655) (lf 8707754992490189996044) (lf 2023655) (lf 2023655))) (node (node (lf 10551960982613777367054) (lf 131952669949963) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1459221260487139394) (lf 864790096044884020) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 107598678058756990325784612) (lf 990900777659367494) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 9408965512754617893054) (lf 7674728318260832927758) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 15972810788) (lf 7158066364012550996100)) (node (lf 129754989985965) (lf 1008922874092453972) (lf 129754989985965) (lf 129754989985965)) (node (lf 6375989319) (lf 1112503466297262088) (lf 6375989319) (lf 6375989319)) (node (lf 16040943843) (lf 120955406614536) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593105864873598986) (lf 3457383) (lf 120960238452816) (lf 9961593105864873598986)) (node (lf 1515687) (lf 9150539907251877609496) (lf 1515687) (lf 1515687)) (node (lf 5839167513) (lf 990890333842407438) (lf 5839167513) (lf 5839167513)) (node (lf 16175145137) (lf 8707556834106585333772) (lf 16175145137) (lf 16175145137))) (node (node (lf 32437673631771) (lf 878304192388087836) (lf 8560280149878373056580) (lf 32437673631771)) (node (lf 139100905971869) (lf 9297969753449839362088) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699612375) (lf 16577822828) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523833403) (lf 8781713105571002810380) (lf 8523833403) (lf 8523833403))) (node (node (lf 15100797081) (lf 123156846174304) (lf 15100797081) (lf 15100797081)) (node (lf 12027736550504384708614) (lf 136355549380728) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61029942616135) (lf 1062963868517138483) (lf 61029942616135) (lf 61029942616135)) (node (lf 16712081633) (lf 8781587005880947834894) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 990900775847247908) (lf 2617319431)) (node (lf 131404458762415) (lf 1026943869671735392) (lf 131404458762415) (lf 131404458762415)) (node (lf 184724396580942) (lf 9396215820) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057823917) (lf 7674728314962298044424) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1450121) (lf 3342703) (lf 7305793455477668479024) (lf 1450121)) (node (lf 4362543145) (lf 8412471988117571960860) (lf 4362543145) (lf 4362543145)) (node (lf 8255168603) (lf 1466404) (lf 8255168603) (lf 8255168603)) (node (lf 2056419) (lf 108861046964236) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 1144000076588236828) (lf 8781641079862801956934) (lf 51129237069837)) (node (lf 12953575599) (lf 954873083440300072) (lf 12953575599) (lf 12953575599)) (node (lf 123710025212113) (lf 1112518862144634928) (lf 123710025212113) (lf 123710025212113)) (node (lf 14020088513050675347516) (lf 891790796242845710) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 55528894308389) (lf 131954482987054) (lf 55528894308389) (lf 55528894308389)) (node (lf 128106595147913) (lf 1135039060378615872) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266394278) (lf 5239505895649074839560) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 990876586591158298) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 1062977062656868388) (lf 7305658333200028598407)) (node (lf 106114751783081) (lf 1144039659006836836) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 1112497969007476748) (lf 14430134419) (lf 14430134419)) (node (lf 13503516619794991923246) (lf 8781587002582412951560) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295670937) (lf 3391869) (lf 8707800048277673082928) (lf 14295670937)) (node (lf 34638710399003) (lf 1080981568782778396) (lf 34638710399003) (lf 34638710399003)) (node (lf 68725987057749) (lf 114361222430756) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114405) (lf 7231970430594467725324) (lf 16712114405) (lf 16712114405))) (node (node (lf 1548445) (lf 107213927809064) (lf 8560289170271767347292) (lf 1548445)) (node (lf 1581247) (lf 8486511172588747358248) (lf 1581247) (lf 1581247)) (node (lf 15504007331) (lf 999906875724562483) (lf 15504007331) (lf 15504007331)) (node (lf 139104664395965) (lf 7231916388498450808846) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 11745419399) (lf 1026927929907249210) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 9150548947436481200212) (lf 876635) (lf 876635)) (node (lf 128108608659657) (lf 78074452492296) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260687) (lf 8707655920994969059354) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 8560172040397571784730) (lf 155653)) (node (lf 22542605918217) (lf 1135009370007896122) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925325) (lf 1080990368768245846) (lf 1925325) (lf 1925325)) (node (lf 136904835915977) (lf 8117206978352254140424) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1188972293469052934) (lf 3342667) (lf 108863462883376) (lf 1188972293469052934)) (node (lf 16174686381) (lf 1144040762276560998) (lf 16174686381) (lf 16174686381)) (node (lf 51132995625029) (lf 1112510063635562508) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192058031) (lf 8560289124092278980616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087250788484) (lf 3383707) (lf 8781641067768174051376) (lf 954862087250788484)) (node (lf 855787295844221082) (lf 1144046257217454108) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839366271999406669852) (lf 120954265763876) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980549813) (lf 7305793435686459179020) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684861581) (lf 864783491928686632) (lf 8781713149551467921500) (lf 12684861581)) (node (lf 1581233) (lf 1080989266169593896) (lf 1581233) (lf 1581233)) (node (lf 57731139264549) (lf 1112516664463523908) (lf 57731139264549) (lf 57731139264549)) (node (lf 14093884496544902529086) (lf 8560081961807954444302) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597573) (lf 3375401) (lf 8560289133987883630618) (lf 1597573)) (node (lf 128105521225897) (lf 125357748936804) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906480325) (lf 9127223304) (lf 15906480325) (lf 15906480325)) (node (lf 9150666052579047833768) (lf 891787497707962376) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1206980094170578948) (lf 3318163) (lf 120959433146436) (lf 1206980094170578948)) (node (lf 16443220149) (lf 954857689203769368) (lf 16443220149) (lf 16443220149)) (node (lf 5839052823) (lf 806241099852414990) (lf 5839052823) (lf 5839052823)) (node (lf 16175194345) (lf 8707502790911056789516) (lf 16175194345) (lf 16175194345))) (node (node (lf 3825410057) (lf 963877532842246168) (lf 8117459212916736180292) (lf 3825410057)) (node (lf 11658900734477227950108) (lf 1135001675372658728) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 69825498701855) (lf 13289021510) (lf 69825498701855) (lf 69825498701855)) (node (lf 13872496543863466164280) (lf 8707800028486463782924) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671546511) (lf 1116985074618228776) (lf 10671546511) (lf 10671546511)) (node (lf 125908377215173) (lf 1135009372222488634) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307766132933) (lf 1071965570952183878) (lf 130307766132933) (lf 130307766132933)) (node (lf 17114800369) (lf 8781532962685419290638) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 2483134469) (lf 3473719) (lf 999895880608120868) (lf 2483134469)) (node (lf 1433647) (lf 1117009265149542484) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 1044933528968298504) (lf 7449731087) (lf 7449731087)) (node (lf 1639378441399517284) (lf 7231916385199915925512) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171597) (lf 3309929) (lf 122060555403356) (lf 1171597)) (node (lf 1466519) (lf 1080989265095852056) (lf 1466519) (lf 1466519)) (node (lf 6510256153) (lf 1062927584633184270) (lf 6510256153) (lf 6510256153)) (node (lf 1007715) (lf 882782497342259212) (lf 1007715) (lf 1007715))) (node (node (lf 85232590957989897477251082) (lf 109964250284060) (lf 8707908145663846449220) (lf 85232590957989897477251082)) (node (lf 9298023808193998979228) (lf 8412553059507934543912) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8265145767599913156766) (lf 891811144321777712) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816731) (lf 7305604285601620901902) (lf 17114816731) (lf 17114816731))) (node (node (lf 1581213) (lf 16107536523) (lf 1581213) (lf 1581213)) (node (lf 127008023044231) (lf 1080966177230372916) (lf 127008023044231) (lf 127008023044231)) (node (lf 108203214782563847118569510) (lf 1071971072536854608) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 1144052860462039232) (lf 8560289127390813863950) (lf 1144052860462039232) (lf 1144052860462039232)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 999913472794427428) (lf 4764917767)) (node (lf 1071961176731410598) (lf 1117015862219309152) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 22549364817) (lf 1112485874379390988) (lf 22549364817) (lf 22549364817)) (node (lf 9298240007368016167084) (lf 8781532959386884407304) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1204243) (lf 3539315) (lf 8707746005082144538672) (lf 1204243)) (node (lf 8120639513) (lf 837764099160358940) (lf 8120639513) (lf 8120639513)) (node (lf 14832853147) (lf 96765009592356) (lf 14832853147) (lf 14832853147)) (node (lf 1728691) (lf 129751768203276) (lf 1728691) (lf 1728691))) (node (node (lf 1279072875734867980) (lf 109964250300446) (lf 8781713137456840015942) (lf 1279072875734867980)) (node (lf 12819226783) (lf 1117002670025932840) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 882808893070671932) (lf 1843423) (lf 1843423)) (node (lf 16980598973) (lf 1062927584633061390) (lf 16980598973) (lf 16980598973))) (node (node (lf 10773348927599102173188) (lf 963877534721294388) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1044949476249747652) (lf 131956429357152) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500755045) (lf 6936606350433440595976) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293449) (lf 107762474844186) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3195163) (lf 8560181047596826542106) (lf 155655)) (node (lf 57727649128485) (lf 1008911878976176192) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925327) (lf 1117024664285020260) (lf 1925327) (lf 1925327)) (node (lf 132506789388489) (lf 8781289765007005958152) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11342651529) (lf 3260753) (lf 127555160834096) (lf 11342651529)) (node (lf 434227) (lf 1135043458626453624) (lf 434227) (lf 434227)) (node (lf 14832804051) (lf 1044912086343639052) (lf 14832804051) (lf 14832804051)) (node (lf 140203773452463) (lf 8781695088973470040072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1677910023) (lf 3506559) (lf 8707908134668730171440) (lf 1677910023)) (node (lf 1126004372998078618) (lf 131954818400286) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218709) (lf 129749620252708) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023543) (lf 8560172032700990390284) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 109964250382376) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 1135039058768003112) (lf 680003) (lf 680003)) (node (lf 64328745951333) (lf 1071964471440556100) (lf 64328745951333) (lf 64328745951333)) (node (lf 17114816751) (lf 7305757407988951777294) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 1597575) (lf 3522863) (lf 13153894436) (lf 1597575)) (node (lf 1044931881915957384) (lf 16107765827) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15906480269) (lf 1112485874110955528) (lf 15906480269) (lf 15906480269)) (node (lf 7315742819) (lf 1062924286098178056) (lf 7315742819) (lf 7315742819))) (node (node (lf 11610988677) (lf 3195235) (lf 130855037943876) (lf 11610988677)) (node (lf 516147) (lf 1135001674298916888) (lf 516147) (lf 516147)) (node (lf 1108007568553951430) (lf 882783600276701198) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16175194289) (lf 6493947545257412608012) (lf 16175194289) (lf 16175194289))) (node (node (lf 10268893321) (lf 1035935126880305176) (lf 8781541999571487998020) (lf 10268893321)) (node (lf 103916399599773) (lf 8486285992607378423848) (lf 103916399599773) (lf 103916399599773)) (node (lf 105785658228184424664186958) (lf 16577593424) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 1121531563521933496) (lf 8707854071681992327180) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966841503) (lf 1135014319756378152) (lf 14966841503) (lf 14966841503)) (node (lf 8412634141899923931268) (lf 16107765932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008067021611234) (lf 1112510068198965328) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 17114734785) (lf 8560181040999756775438) (lf 17114734785) (lf 17114734785)))) (node (node (node (lf 13221568645) (lf 3391803) (lf 891820483057057828) (lf 13221568645)) (node (lf 61026184060943) (lf 1008923977362178134) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972615) (lf 1112518859460280328) (lf 14966972615) (lf 14966972615)) (node (lf 200119438647396) (lf 8191147077034557440008) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 1450127) (lf 3260781) (lf 127558247841886) (lf 1450127)) (node (lf 1368215) (lf 774711505353768988) (lf 1368215) (lf 1368215)) (node (lf 1549304248285167640) (lf 10335182874) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2056437) (lf 999876089398722572) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 1026906486276390940) (lf 8191291226307494019142) (lf 6862900449933387776138)) (node (lf 8523358271) (lf 9371783751342576058408) (lf 8523358271) (lf 8523358271)) (node (lf 9371950412022486253726) (lf 1112510066051481648) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9372081034554964132026) (lf 8559982882616152113166) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1843393) (lf 136352529481848) (lf 1843393) (lf 1843393)) (node (lf 8486466154191170060422) (lf 1135039059975962682) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777095) (lf 999920071542030428) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162371) (lf 8781695092272004923406) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 999920069864292388) (lf 11208302727)) (node (lf 1450033) (lf 1035953271707844708) (lf 1450033) (lf 1450033)) (node (lf 16175079633) (lf 882782497342382092) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007367613317292) (lf 8560181037701221892104) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1728659) (lf 3424633) (lf 8191246178216592326704) (lf 1728659)) (node (lf 16711622837) (lf 131952939335708) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 103362079457316) (lf 14698569883) (lf 14698569883)) (node (lf 8121131109) (lf 7305703363693911605260) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832345243) (lf 1026907585788018718) (lf 8781641085360360095824) (lf 14832345243)) (node (lf 35738356260913) (lf 1080980470076440616) (lf 35738356260913) (lf 35738356260913)) (node (lf 1843409) (lf 1112510066856788028) (lf 1843409) (lf 1843409)) (node (lf 16980549853) (lf 108861181181966) (lf 16980549853) (lf 16980549853))) (node (node (lf 6912598055) (lf 1116999922052169780) (lf 6912598055) (lf 6912598055)) (node (lf 1044949476249747592) (lf 1117018065336205412) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621361843598311524) (lf 8117197971152999383048) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3244301) (lf 129752707727386) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 286739) (lf 3359007) (lf 8191291202118238208026) (lf 286739)) (node (lf 31339370061833) (lf 131954483134528) (lf 31339370061833) (lf 31339370061833)) (node (lf 1925339) (lf 630578718045208584) (lf 1925339) (lf 1925339)) (node (lf 128108474212521) (lf 7674539163777948139528) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1138699) (lf 3342681) (lf 108864268189756) (lf 1138699)) (node (lf 1482931) (lf 7895909108658213191704) (lf 1482931) (lf 1482931)) (node (lf 16443482325) (lf 1071933685114978316) (lf 16443482325) (lf 16443482325)) (node (lf 8855513644349823500462) (lf 6493893502061884063756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268893331) (lf 125357412614155) (lf 8781532987974186729532) (lf 10268893331)) (node (lf 68723839311931) (lf 109962706878504) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265136760400524181660) (lf 11811577904) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 974935) (lf 8117459182130410602508) (lf 974935) (lf 974935))) (node (node (lf 52228882882575) (lf 1026913083346157608) (lf 52228882882575) (lf 52228882882575)) (node (lf 1728707) (lf 1008901985586118702) (lf 1728707) (lf 1728707)) (node (lf 64328745918501) (lf 936857582130823238) (lf 64328745918501) (lf 64328745918501)) (node (lf 17114587327) (lf 8707709957593427836942) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1335443) (lf 3309873) (lf 14898937892) (lf 1335443)) (node (lf 130304007577741) (lf 138551888470140) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 891811141637423112) (lf 6376005711) (lf 6376005711)) (node (lf 16040960235) (lf 107761266884616) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879698046982) (lf 3359079) (lf 127556637229126) (lf 9961448981879698046982)) (node (lf 93696104730989123072213014) (lf 1117002668952191000) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9076798001593970114710) (lf 1112497969141694478) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175177937) (lf 8117261023746805940236) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416393353) (lf 711654512359882780) (lf 8707800059272789360708) (lf 12416393353)) (node (lf 106115557073053) (lf 8412526037910170271784) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202833862875) (lf 15570108467) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389615707) (lf 8781650055176219508748) (lf 8389615707) (lf 8389615707))) (node (node (lf 1302685) (lf 107214867365946) (lf 1302685) (lf 1302685)) (node (lf 12027736550504854511682) (lf 131956429127776) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1099008067021611204) (lf 1112511167710609488) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 16980517089) (lf 8191291195521168441358) (lf 16980517089) (lf 16980517089)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1062957271447273508) (lf 1105927)) (node (lf 11142328850567662002214) (lf 131955758227542) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972559) (lf 135799081566220) (lf 14966972559) (lf 14966972559)) (node (lf 139104127639781) (lf 8117414143935113560072) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1450125) (lf 3211631) (lf 130857453863016) (lf 1450125)) (node (lf 1515577) (lf 900812294920142876) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 990876586591281178) (lf 8255152219) (lf 8255152219)) (node (lf 2023651) (lf 96766418878476) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 1116999920441557020) (lf 8191345269503022563398) (lf 8043618172539877081226)) (node (lf 8523341871) (lf 9150449844055423057960) (lf 8523341871) (lf 8523341871)) (node (lf 6510338129) (lf 1044931877552939056) (lf 6510338129) (lf 6510338129)) (node (lf 68727329235005) (lf 792711602964299790) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15235080355) (lf 1026916381881040942) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 1117002671636545600) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 1071978769118249054) (lf 127008828350631) (lf 127008828350631)) (node (lf 3318163) (lf 882790193923653658) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 1044957166320730148) (lf 13355835527)) (node (lf 167130062790702) (lf 1117018065000661092) (lf 167130062790702) (lf 167130062790702)) (node (lf 14698586323) (lf 891789696731340812) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324271) (lf 8191291192222633558024) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147990681) (lf 3187075) (lf 8117504237917893689392) (lf 12147990681)) (node (lf 16711622825) (lf 131954818383900) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057755) (lf 108863664209956) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389566517) (lf 8560081960708442816524) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506572230797) (lf 1144001176099864606) (lf 8707908152260916215888) (lf 121506572230797)) (node (lf 1441187619047702576) (lf 8412679160297501147176) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15504023779) (lf 936856486645727300) (lf 15504023779) (lf 15504023779)) (node (lf 16980353213) (lf 127552879132686) (lf 16980353213) (lf 16980353213))) (node (node (lf 15503532199) (lf 878307492936286266) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 138554572865660) (lf 876623) (lf 876623)) (node (lf 1621361843598295080) (lf 8781280757807751200776) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3162383) (lf 7674638252865355120666) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 8191345245313766752282) (lf 1106053)) (node (lf 89464347826477860678582308) (lf 116561655914580) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14027432133) (lf 806222407751811080) (lf 14027432133) (lf 14027432133)) (node (lf 136904835670185) (lf 9127100424) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1155211) (lf 3342685) (lf 127555966140476) (lf 1155211)) (node (lf 1482805) (lf 774711505085333528) (lf 1482805) (lf 1482805)) (node (lf 6376054867) (lf 135799215783950) (lf 6376054867) (lf 6376054867)) (node (lf 132507192107241) (lf 7674485122781442850828) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14429642887) (lf 109961364463640) (lf 8781541995173441486908) (lf 14429642887)) (node (lf 35738221977629) (lf 1026915284315570216) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976408625308) (lf 12616958003) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2023639) (lf 8781541968785162420236) (lf 2023639) (lf 2023639))) (node (node (lf 10671579287) (lf 131952670171176) (lf 10671579287) (lf 10671579287)) (node (lf 1459212463387459588) (lf 131953476337716) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 130307766132963) (lf 999907980940656710) (lf 130307766132963) (lf 130307766132963)) (node (lf 17114833145) (lf 8117450176030667472910) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1089541) (lf 3424565) (lf 882802288551657508) (lf 1089541)) (node (lf 129754184654988) (lf 1008922877850550356) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449731143) (lf 990866690986631176) (lf 7449731143) (lf 7449731143)) (node (lf 16846282987) (lf 122054918258696) (lf 16846282987) (lf 16846282987))) (node (node (lf 81605370723245044522893318) (lf 3539303) (lf 122059750096976) (lf 81605370723245044522893318)) (node (lf 1515671) (lf 8265105198911463276568) (lf 1515671) (lf 1515671)) (node (lf 8120967255) (lf 999897533097164814) (lf 8120967255) (lf 8120967255)) (node (lf 16174948529) (lf 8781343810401557757964) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738724379) (lf 864776894858919964) (lf 8781641078763290329156) (lf 50031738724379)) (node (lf 139100905906333) (lf 9371756729744811786280) (lf 139100905906333) (lf 139100905906333)) (node (lf 122610245099679) (lf 15972810803) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114833147) (lf 693632410356760590) (lf 17114833147) (lf 17114833147))) (node (node (lf 1581215) (lf 125355869429860) (lf 1581215) (lf 1581215)) (node (lf 98531217821735768159698950) (lf 131954818531374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 1062963873282097232) (lf 57731273252903) (lf 57731273252903)) (node (lf 16712081601) (lf 8191345238716696985614) (lf 16712081601) (lf 16712081601)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 999907975236206628) (lf 4764803079)) (node (lf 131403519221903) (lf 1026943873429831776) (lf 131403519221903) (lf 131403519221903)) (node (lf 184724396580942) (lf 16577036300) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104396091565) (lf 8117450172732132589576) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1712265) (lf 3482023) (lf 7674728336952530599984) (lf 1712265)) (node (lf 4362543129) (lf 1080956280014962716) (lf 4362543129) (lf 4362543129)) (node (lf 6376087579) (lf 974884) (lf 6376087579) (lf 6376087579)) (node (lf 2056403) (lf 114358605185036) (lf 2056403) (lf 2056403))) (node (node (lf 51131384569883) (lf 94568604327966) (lf 8560289158177139441734) (lf 51131384569883)) (node (lf 17114341567) (lf 1008916278968844328) (lf 17114341567) (lf 17114341567)) (node (lf 15101321437) (lf 1071953475719815216) (lf 15101321437) (lf 15101321437)) (node (lf 14020088513050675216444) (lf 936826793187639310) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10773132748219717271556) (lf 878304193998700596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107132035269) (lf 1008923977697722454) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076843046387410583718) (lf 5682227753418909384712) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3383707) (lf 1062934181702828058) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122313) (lf 3195211) (lf 1071984262045827108) (lf 1122313)) (node (lf 11879702697) (lf 1144039662764933220) (lf 11879702697) (lf 11879702697)) (node (lf 14698569875) (lf 936847138179645452) (lf 14698569875) (lf 14698569875)) (node (lf 13503584176538449985582) (lf 8191345235418162102280) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14295670941) (lf 3416479) (lf 8781587024572645507120) (lf 14295670941)) (node (lf 11585104751533025091634) (lf 9150548916650155622428) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 53332555767837) (lf 114357195898916) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114389) (lf 7305757406889440149516) (lf 16712114389) (lf 16712114389))) (node (node (lf 1810589) (lf 878297596123529256) (lf 8707863122861712195676) (lf 1810589)) (node (lf 12953559225) (lf 1080987067146305576) (lf 12953559225) (lf 12953559225)) (node (lf 15772442787) (lf 999906881429028932) (lf 15772442787) (lf 15772442787)) (node (lf 139104127525053) (lf 7305703364793423233038) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15503581351) (lf 1035935129162006586) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519692063621130) (lf 9150593983432754987092) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 128108608659625) (lf 6493893499862860808200) (lf 128108608659625) (lf 128108608659625)) (node (lf 3293455) (lf 8781496940485470027802) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 8707745992987516633114) (lf 286725)) (node (lf 26940786663433) (lf 1135014320964337722) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679499) (lf 1117024663345496150) (lf 1679499) (lf 1679499)) (node (lf 136904835915945) (lf 8190993954647226564616) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1188972293469052932) (lf 3178833) (lf 114361021104176) (lf 1188972293469052932)) (node (lf 16174817457) (lf 136355549569144) (lf 16174817457) (lf 16174817457)) (node (lf 6241820741) (lf 999876089398845452) (lf 6241820741) (lf 6241820741)) (node (lf 140203907735727) (lf 8707863076682223829000) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087519223940) (lf 3408255) (lf 8560289146082511536176) (lf 954862087519223940)) (node (lf 1126004373065261234) (lf 774711505487986718) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492374438441861148) (lf 122052099334180) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443547861) (lf 7674728317161321299980) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832345229) (lf 878307491728326696) (lf 8707908159957497610334) (lf 14832345229)) (node (lf 1597507) (lf 9150611973642008690728) (lf 1597507) (lf 1597507)) (node (lf 59930162520133) (lf 1062957276212330564) (lf 59930162520133) (lf 59930162520133)) (node (lf 14093884496544902398014) (lf 8707655914397899292686) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1138823) (lf 3424553) (lf 8781713113267584204826) (lf 1138823)) (node (lf 128105521160329) (lf 126457260564582) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758931085) (lf 12013600776) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052578913616040) (lf 936823494652755976) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 147335430619140) (lf 3342687) (lf 122058944790596) (lf 147335430619140)) (node (lf 1098981675520925874) (lf 1008900884732313624) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 122609976631495) (lf 1112485874513608718) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507192074449) (lf 8781289767206029213708) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261038683667218440) (lf 1008889888743620632) (lf 8191246189211708604484) (lf 1261038683667218440)) (node (lf 106115557187765) (lf 1144008874627416104) (lf 106115557187765) (lf 106115557187765)) (node (lf 69825364451415) (lf 13959299123) (lf 69825364451415) (lf 69825364451415)) (node (lf 16712114409) (lf 8781587004781436207116) (lf 16712114409) (lf 16712114409))) (node (node (lf 14966579351) (lf 1116999921246863400) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 1008911881190768704) (lf 125907571875973) (lf 125907571875973)) (node (lf 134705812644037) (lf 1112519963132674118) (lf 134705812644037) (lf 134705812644037)) (node (lf 17114800353) (lf 7674737325460087685134) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 1062946276330831908) (lf 4630618117)) (node (lf 26941189316623) (lf 1117009268907638868) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448519) (lf 1044909888327450632) (lf 14027448519) (lf 14027448519)) (node (lf 200118431989860) (lf 7305703361494888349704) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 14026924173) (lf 3178861) (lf 127558113624156) (lf 14026924173)) (node (lf 1564839) (lf 7822131141761518780444) (lf 1564839) (lf 1564839)) (node (lf 8120868889) (lf 1062947927880466446) (lf 8120868889) (lf 8120868889)) (node (lf 1007667) (lf 891789696731217932) (lf 1007667) (lf 1007667))) (node (node (lf 85232590957988797898440714) (lf 954848892238331932) (lf 8781695121958818873412) (lf 85232590957988797898440714)) (node (lf 4362592315) (lf 1080966176425066536) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194654) (lf 891809491229130800) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816699) (lf 7674539167076483022862) (lf 17114816699) (lf 17114816699))) (node (node (lf 1843357) (lf 16107536451) (lf 1843357) (lf 1843357)) (node (lf 8486466157489772093634) (lf 1080969475765305396) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108203214782563297027211302) (lf 1071971068510322768) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 1144052859925168320) (lf 8707863079980758712334) (lf 1144052859925168320) (lf 1144052859925168320)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 1044949469739221028) (lf 4765048839)) (node (lf 1071953480082833550) (lf 1117015865977405536) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 132506252353737) (lf 846753699786547212) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855504637150434525356) (lf 7674737322161552801800) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10109185075051814371347) (lf 3252619) (lf 8781532981377116962864) (lf 10109185075051814371347)) (node (lf 12953526453) (lf 864785696924631068) (lf 12953526453) (lf 12953526453)) (node (lf 14967070931) (lf 135801497583652) (lf 14967070931) (lf 14967070931)) (node (lf 9224480056518695862450) (lf 130851279847436) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1286299) (lf 963877533244899358) (lf 8191345275000580702288) (lf 1286299)) (node (lf 17114325167) (lf 1135017068535447592) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 1112496872717058108) (lf 15101305041) (lf 15101305041)) (node (lf 139105067180253) (lf 96766553096206) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1368103) (lf 1026919680415924276) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 1117015866312949856) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 57731273498665) (lf 7231754255613330292744) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326217) (lf 108861986488346) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286727) (lf 3277083) (lf 8707755000186771390490) (lf 286727)) (node (lf 31338833158153) (lf 1026926277485690944) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695883) (lf 1117024664419237990) (lf 1695883) (lf 1695883)) (node (lf 132506789388457) (lf 693629111821877256) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13490135177) (lf 3293521) (lf 129754184122416) (lf 13490135177)) (node (lf 483379) (lf 1144050657881211000) (lf 483379) (lf 483379)) (node (lf 14295916741) (lf 1044933529236733964) (lf 14295916741) (lf 14295916741)) (node (lf 140203773255855) (lf 5682236762817187397644) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 5838675991) (lf 3539327) (lf 7305793462074738245692) (lf 5838675991)) (node (lf 1548349) (lf 810742502201393192) (lf 1548349) (lf 1548349)) (node (lf 123709890928797) (lf 129754385448996) (lf 123709890928797) (lf 123709890928797)) (node (lf 991351) (lf 8707745985290935238668) (lf 991351) (lf 991351))) (node (node (lf 17044242358287) (lf 954855489308098600) (lf 17044242358287) (lf 17044242358287)) (node (lf 811075) (lf 9298275998224501112872) (lf 811075) (lf 811075)) (node (lf 59930430971973) (lf 1112519962998456388) (lf 59930430971973) (lf 59930430971973)) (node (lf 17114816735) (lf 8117414147233648443406) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 1204363) (lf 3178801) (lf 13288128548) (lf 1204363)) (node (lf 8560118009301034123400) (lf 16107765955) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8707854109071898083468) (lf 846775145363636232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8255283307) (lf 1071931485487136776) (lf 8255283307) (lf 8255283307))) (node (node (lf 11611119757) (lf 3375461) (lf 114362497499206) (lf 11611119757)) (node (lf 417815) (lf 963880281621315608) (lf 417815) (lf 417815)) (node (lf 1108007568553951382) (lf 891790796242968590) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16175177961) (lf 7231817308207136849932) (lf 16175177961) (lf 16175177961))) (node (node (lf 1253513) (lf 131954482806808) (lf 8117504248913009967172) (lf 1253513)) (node (lf 139100906021037) (lf 6862999535715749363752) (lf 139100906021037) (lf 139100906021037)) (node (lf 105784551419033653416149022) (lf 14764703795) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2056315) (lf 8781641047976964751372) (lf 2056315) (lf 2056315))) (node (node (lf 122606218076303) (lf 1144021519011135528) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670170696942895236) (lf 1008922876307046484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062977070778040516) (lf 999913472794427443) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 16980582641) (lf 8707754993589701623822) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1155205) (lf 3440955) (lf 936856480001851428) (lf 1155205)) (node (lf 61026049777679) (lf 1026938372113596502) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714439) (lf 1071955126732570632) (lf 16040714439) (lf 16040714439)) (node (lf 132507057873125) (lf 8560081958509419560968) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1712271) (lf 3309933) (lf 129757271130206) (lf 1712271)) (node (lf 2023591) (lf 6641584557038233780252) (lf 2023591) (lf 2023591)) (node (lf 1549304248956256280) (lf 1112485875318915098) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2007267) (lf 1044912086343516172) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 1035935127148740636) (lf 8560226107782356140102) (lf 8043492070650799079562)) (node (lf 4228341807) (lf 900825489865179176) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 999895880608145456) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 8707556835206096961550) (lf 2072701) (lf 2072701))) (node (node (lf 1008911880251736216) (lf 138551552737404) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 8486466157489704943750) (lf 963880284305670208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777063) (lf 1112518865097424988) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195139) (lf 8781713106670514438158) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 1044956066809085988) (lf 13355786375)) (node (lf 35737416622121) (lf 131956697292900) (lf 35737416622121) (lf 35737416622121)) (node (lf 8855446076609906966728) (lf 882803942651101196) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1957999) (lf 8707754990291166740488) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 3449251) (lf 8560181059691454447664) (lf 10403111059)) (node (lf 12953526441) (lf 1135001674567352348) (lf 12953526441) (lf 12953526441)) (node (lf 16846119067) (lf 107756703342628) (lf 16846119067) (lf 16846119067)) (node (lf 8121131061) (lf 7674638245168773726220) (lf 8121131061) (lf 8121131061))) (node (node (lf 10537361549) (lf 131951999672350) (lf 8560289163674697580624) (lf 10537361549)) (node (lf 35738222010417) (lf 9150539916047970631720) (lf 35738222010417) (lf 35738222010417)) (node (lf 6913040483) (lf 1071960077420576828) (lf 6913040483) (lf 6913040483)) (node (lf 16980549821) (lf 114358739402766) (lf 16980549821) (lf 16980549821))) (node (node (lf 11342766243) (lf 1135014320561684532) (lf 11342766243) (lf 11342766243)) (node (lf 1044949476249731208) (lf 131956832010342) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353597059760168) (lf 8190984947447971807240) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3260685) (lf 6936768489915630878746) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548883) (lf 3440927) (lf 8560226083593100328986) (lf 548883)) (node (lf 57728186064937) (lf 1116999922857476160) (lf 57728186064937) (lf 57728186064937)) (node (lf 1794187) (lf 806221308240166920) (lf 1794187) (lf 1794187)) (node (lf 136905372803273) (lf 8117261021547782684680) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 106507) (lf 3178845) (lf 114361826410556) (lf 106507)) (node (lf 1532083) (lf 8264843990133075312664) (lf 1532083) (lf 1532083)) (node (lf 16443416773) (lf 806229005224329230) (lf 16443416773) (lf 16443416773)) (node (lf 9372026984762365821102) (lf 6936615359831718608908) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429659287) (lf 702645114081869848) (lf 8117459208518689669180) (lf 14429659287)) (node (lf 33539064504349) (lf 954857690277511208) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811344028) (lf 12013928496) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2040055) (lf 8191246158425383026700) (lf 2040055) (lf 2040055))) (node (node (lf 52231030431759) (lf 1026927928699289640) (lf 52231030431759) (lf 52231030431759)) (node (lf 1859779) (lf 131953073684526) (lf 1859779) (lf 1859779)) (node (lf 59930162274341) (lf 1112503470458011718) (lf 59930162274341) (lf 59930162274341)) (node (lf 140204578824415) (lf 8781496933888400261134) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597587) (lf 3326257) (lf 15570108452) (lf 1597587)) (node (lf 130304812884109) (lf 139651400097918) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747535) (lf 1112497968739041288) (lf 7449747535) (lf 7449747535)) (node (lf 15906726115) (lf 108860778528776) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593097067773902854) (lf 3408231) (lf 129755660517446) (lf 9961593097067773902854)) (node (lf 1515699) (lf 7896161310237346398232) (lf 1515699) (lf 1515699)) (node (lf 6510272597) (lf 936847138313863182) (lf 6510272597) (lf 6510272597)) (node (lf 16175177905) (lf 8191048000041778364428) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269787) (lf 756690503801831452) (lf 8781587035567761784900) (lf 1269787)) (node (lf 103915996946589) (lf 1080962877890134056) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025195679) (lf 15570722920) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389615675) (lf 8707908114877520871436) (lf 8389615675) (lf 8389615675))) (node (node (lf 12953313437) (lf 107215270019136) (lf 12953313437) (lf 12953313437)) (node (lf 12027664488512300269574) (lf 1117015864433901664) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 1044949474772582480) (lf 1892455) (lf 1892455)) (node (lf 16980517057) (lf 8560226076996030562318) (lf 16980517057) (lf 16980517057)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1071964470836232228) (lf 1006706695)) (node (lf 11142328850567594819598) (lf 1117010368419266646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714383) (lf 9395658764) (lf 16040714383) (lf 16040714383)) (node (lf 130307900350637) (lf 8560136001704948105224) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1712269) (lf 3285391) (lf 130857722298476) (lf 1712269)) (node (lf 4362543157) (lf 7822176177757792567324) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 999883785980239898) (lf 6241869851) (lf 6241869851)) (node (lf 2023635) (lf 103363488743436) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 1134992877333479452) (lf 8560280150977884684358) (lf 1286173)) (node (lf 8523341855) (lf 9298023796645367906344) (lf 8523341855) (lf 8523341855)) (node (lf 6510321745) (lf 1044931878560006192) (lf 6510321745) (lf 6510321745)) (node (lf 68726792364093) (lf 846754799298052110) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 124256760676515) (lf 1026927929101942830) (lf 124256760676515) (lf 124256760676515)) (node (lf 128107132035271) (lf 1144024269400817728) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143297191) (lf 1071986465699643500) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326211) (lf 891797393312612378) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 1062971565098647588) (lf 13355901063)) (node (lf 167130062790696) (lf 1135032459752079460) (lf 167130062790696) (lf 167130062790696)) (node (lf 14295916691) (lf 891811141905858572) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 8560226073697495678984) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295474329) (lf 3219847) (lf 8191291214212866113584) (lf 14295474329)) (node (lf 16711622809) (lf 1144024266984898588) (lf 16711622809) (lf 16711622809)) (node (lf 53332555816989) (lf 135802974158884) (lf 53332555816989) (lf 53332555816989)) (node (lf 7852564565) (lf 8707655913298387664908) (lf 7852564565) (lf 7852564565))) (node (node (lf 121508719730843) (lf 1144021518340046878) (lf 8781695128555888640080) (lf 121508719730843)) (node (lf 1441187619047669808) (lf 9150548923247225389096) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15369789603) (lf 1112503470323793988) (lf 15369789603) (lf 15369789603)) (node (lf 139104664527069) (lf 129751902421006) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11745419427) (lf 1008908580441292858) (lf 11745419427) (lf 11745419427)) (node (lf 647179) (lf 139654084493438) (lf 647179) (lf 647179)) (node (lf 132506789404901) (lf 5682236760618164142088) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211535) (lf 8117360110635189665818) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 8560280126788628873242) (lf 1138821)) (node (lf 89464347826477860678582280) (lf 117661167083606) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14832771277) (lf 74770213535752) (lf 14832771277) (lf 14832771277)) (node (lf 9150666052579048063176) (lf 792708304429416456) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1171595) (lf 3162463) (lf 129754989428796) (lf 1171595)) (node (lf 93091568025198314593337380) (lf 8264898033328603856920) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839151175) (lf 9529876494) (lf 5839151175) (lf 5839151175)) (node (lf 16175194349) (lf 8117206980551277395980) (lf 16175194349) (lf 16175194349))) (node (node (lf 7895918115861830975622) (lf 109964250251288) (lf 8781641074365243818044) (lf 7895918115861830975622)) (node (lf 68723839311925) (lf 1035922483570327592) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 12617932860) (lf 1826911) (lf 1826911)) (node (lf 2039929) (lf 8117504218126684389388) (lf 2039929) (lf 2039929))) (node (node (lf 10671579279) (lf 131954482937896) (lf 10671579279) (lf 10671579279)) (node (lf 1459221259480481796) (lf 1135006073687605300) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 128108474425541) (lf 1112511167039520838) (lf 128108474425541) (lf 128108474425541)) (node (lf 17114833137) (lf 8191237152325639897102) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 872488965) (lf 3359031) (lf 891809487940616228) (lf 872488965)) (node (lf 1062952877965025420) (lf 1026937276360065108) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5302181903) (lf 990890333439754248) (lf 5302181903) (lf 5302181903)) (node (lf 1126030764565946594) (lf 127552476479496) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 11745353871) (lf 3178857) (lf 127557308317776) (lf 11745353871)) (node (lf 2023609) (lf 9150548914451132366872) (lf 2023609) (lf 2023609)) (node (lf 6510272537) (lf 1112511163281424398) (lf 6510272537) (lf 6510272537)) (node (lf 8892402629997261095088) (lf 9395535884) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 50029859659795) (lf 878307490923020316) (lf 8560289157077627813956) (lf 50029859659795)) (node (lf 7084401006900703232156) (lf 7084387486198430908456) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202699612319) (lf 15973376110) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599019) (lf 84671925010446) (lf 16980599019) (lf 16980599019))) (node (node (lf 1843359) (lf 125357413204068) (lf 1843359) (lf 1843359)) (node (lf 127008023060679) (lf 1080981569990737966) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029808365639) (lf 1062963869255565392) (lf 61029808365639) (lf 61029808365639)) (node (lf 16175079617) (lf 8560280120191559106574) (lf 16175079617) (lf 16175079617)))) (node (node (node (lf 1543626759) (lf 3522881) (lf 1062958370958917668) (lf 1543626759)) (node (lf 131403384938639) (lf 1035951072684589152) (lf 131403384938639) (lf 131403384938639)) (node (lf 22549241934) (lf 792710503654096908) (lf 22549241934) (lf 22549241934)) (node (lf 139104127590573) (lf 8191237149027105013768) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14027202697) (lf 3359091) (lf 8117450194722365145136) (lf 14027202697)) (node (lf 8120705081) (lf 9150341751067296202780) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 2023460) (lf 14967087323) (lf 14967087323)) (node (lf 2056371) (lf 120955675049996) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569869) (lf 810734803673841694) (lf 8707863110767084290118) (lf 51131384569869)) (node (lf 12819325103) (lf 1026930677478359080) (lf 12819325103) (lf 12819325103)) (node (lf 15101321437) (lf 1071953476324278320) (lf 15101321437) (lf 15101321437)) (node (lf 14020088509751603462204) (lf 990869989521391630) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10773348927599102173218) (lf 878307492533633076) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 114912455598217) (lf 131955758268502) (lf 114912455598217) (lf 114912455598217)) (node (lf 9076870068535266164902) (lf 630578717038575624) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178761) (lf 1071941381091786778) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098481635332) (lf 3244363) (lf 1071986461069115428) (lf 9740061028098481635332)) (node (lf 16174686383) (lf 131956831969382) (lf 16174686383) (lf 16174686383)) (node (lf 8043744303020015894674) (lf 1112503466565697548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503584176538181550126) (lf 8560280116893024223240) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 810733705035399300) (lf 3441021) (lf 8191345257408394657840) (lf 810733705035399300)) (node (lf 94905178124558541550665754) (lf 1080987066340999196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 135803645329444) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114357) (lf 8117414146134136815628) (lf 16712114357) (lf 16712114357))) (node (node (lf 12684861581) (lf 837761893560287243) (lf 8781650099156684619868) (lf 12684861581)) (node (lf 12953559217) (lf 9150593959243499175976) (lf 12953559217) (lf 12953559217)) (node (lf 8634112179769926238370) (lf 999906877402497092) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9335178535360133824700) (lf 7674638246268285353998) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503515783) (lf 131954483085370) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 1080987070233313366) (lf 1695949) (lf 1695949)) (node (lf 136905372803303) (lf 6936615357632695353352) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326223) (lf 7305793443383040573466) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p39138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x233c41a88c50fc2191c13b8083010e160c1a4810d00b6049426482b50be6212440485c6a4bb10d421c8a058aae3ef2500c433086a155c8aa49f3886a10dc2ab917e92eb155c87f49738aae39f24b8c03f043247a24b7c55722f525a62e683d316ed258e21a90a692c310d421290a70852109421c854f080a100c1ff895b0d3e1e442a48697017e257e2ab8f9c92bb229441a495b886e155c89e491783561512455c85f04460b4a42fc2270266024a41ec0530846124c1d5475f834a06a4169455983d646322a5c8a5119d151e21380b086f3152c205854686eb0464257430581420a9614b8304812b007c017815712b60254151813101fd02569328379054a25c404a87bb12dd025648b9265054a258c4ad830f12ea0dd442f8861115625cc0ab8417080e027404a809f0a3225a427f81cf1de23e04090812f01c6392c22c803f00ae15642219268854b0de4932925d12b6055c48b8417080e0274207809f027649ac28c81cf025e038c152854912c10a9620c8407013a103c38c921f06860d0450082a50f4a1cb411e86630c2211ba1bcd26524ba245c38f883d06f2258c09d926b0ebe27ca41ed26524ba245c4b9813b24d628143afd21f0f890de64ad830f05be0de442f88611202216c477883d0e3e499492e89170dd60a843af921f0f8a49ac4af832912b949ae04f85650ad625864b0815b1f02064c87f4961813a027c74a81931de51d7e932925d12b60c3c0ab8917013a027c1a1823d0c821d7c3ad815b09fe1cdc74a89f712c2064c2b28ef2a4d302dc933c0810feb1fd447a87dea4cb4994933809d1da9499e92e815b21114996203841702ae498e0df8518a4c30af415c81b2a4bf157c28c525d81423f8292dc05724b3029c3f588f70fc20202442c88507f9495e1c4804708ba0e7492ac8651111256e050895b1fc1494e02390d9814e3fbe22e8ee98fe62154448430586c20c124adc09d12b6055c2038417126b15ac28c4917882e101c04e81cd038a14641c08917126a256e4ad815d02b63ba24adcef102b2436249ac0a1013a3fba48bc1bd039207140e6894b122e24d43d484c912a524d649a894b082e103c2a4895b0a4a422a928c0a70fda020c910c8e70fc53fbe7f78ead02be3fda481d2211205493e3fb924d91ee232217fc28f05fd25d61a3834d12c2487c4ba524b90ae49264828902a48f13740c98142a48b26ec0535243814a00140a152418fee219647b8864a47f46943f4523d871248ee02389cb9396029291cc11b246f11cc25852358712029c4e5c39d13771fcc42a886c923326ec4e584c9123148ce43988e70ff148c644f88f5110d48be42f8861120148b6477883c90972414425522b86ca098a914c60303ea1772913c59d0dcd489690c82a0a35f0d9c34a4825843a0ad48d78824a3370ad48cd8816a43f0d8c90f42a1851a0a82911c2850479488648288e8a43f028414b87470619487642d88ed91de23b290dc68704cd0d66050829706b1486641d88ea8fb71f6c42f48df8aea16aa403c8ef100d0d661ac83049177237445d47dd8fba237c36452178aea177241dc8fd107520fe3ee883f0569209e42d88ef104d22d648288b4a42b07f434285de90131f6c45e411f823e0b4a3ecc7d910112aae14b8aaaa3330a5c38c87470dcd0a9e14a82a685fb0a3c17e4aab8e8e4662134c8b5120a2092133c267058e09a2552caab09862a92909c4e5029d2b4e5698b31062e2cfa908c2970e860c2a907c2df05b22cc2906c71d022e11cc257520b8e2e1bec55d52098e021dfc903c6db0b59480e14b830493471c5c90149938e061dfa4c7c9931346130c4c7520586920ddc15a91af10ad2dbe38b8b6e8b6b1c6c0fc857b0bb516be2d786cf0b69480e17a86fd0e5948067508fbd02be3e428ffc17d092614528fec7070b550bce179822ea3f721ac2f787d58faa23128fcd1e123c647de46591f591ce219a607c051181d47ce15a91f19052466e477884296ef0e4c1e54ac38d9a1b7424c4abf921620ae46e882a822b0bcc14d8115233508c60fa85de845b08b415d823095770bd43964ab995722aec55f84b715852dbe17b872c957b2af45bb8b7f096e2dba55ecabd16e612e45b54abd897a130c5b44ab9956e2af425c8ab8956f12f42618ab6a3df158c2a551ed83fa15d42ed51eb808a47a605391e784e647963f588f71061478e1c4858f00860e7a3e9c0a70fda1f4c433839ea3c3163c32351df8fde477646b889aa3b70e242cb839ea3b30e242cb8049073d475e31a81d723ab07e40fb8694a3a701041098082a3a318d420d51cf825e03fa8e6c04907120e7c0f191cb90d620864528820a393139c37351c78d4218d433351c580c6470e12691b8a38313ac20d519f808a467c053c097014d46fe02491bd841646ee02e8082a373026405c51b7809208342c981e0a36b0bd411451b391fa2382437c8f510dd46c640e88f70fc146be482883ea35b018c05c51ab8fd246a647a87f4a34f04b416951a591ea202a8d1c80d11ee1fda8d0c8cf114a1fc28cfc1e10fda207e473881e8567164432342ab85560acc1b9519d89f61bcc3ae519b8e3607d4169519986c60c328cbc3630e8e0c228cac4570181303e21383ac8bc307f42f04b8b981e179c5c5519383ea176a8c8c281231f02bc1214225822e12ba110c22504420b4a8c6c56f0b81) (q (ReplayFast.packedGroup 6 0x39c631e863b0dcd203e06383f707ea203c73890b112ea42da94ec1ab24c940467d787571f5139c678d87571e29203e063880f1ce24044857527989261472808c74f07ee0fc421a8f170ad64044272900b02fa1474240849324d748ec89350118e9e368a738c74f09be157c6d1c17d0a31203e2018423101e368c8574da586f60b4c39587ca9b47031c3a784351e2e449c02380a70fe62154436856b07e20e74240817d0a2d203e40790ae905b06f43e3480f886e10e42af880f0806031c3a78431105a3ec49328791036a069c2a192370a2d20b606384370abe203c28f8403080e1d3c21881ab019215149358da3007e20b4053815706421fc428b88a508e620d413a824524f203026d1d2651e3920b621884370a3e06ac93583f701521fc44528835105a09dc8fd8e70905b0fdc05487eb11ee1f843f488f510161fcc42a8891086206ac063851f080e1d3c1b7831506da368c060805523f600fc41682070105368e1fb80a90fd223d440587f310aa22443f888a5106a06ac28f8431048a09cc10391fb105b10dc21c840307ee0fcc6d18da502224044232816d10594a6e91d8f98a533394c8a984412299394e21b843522c1031e84a80c701ae394a94bc21901054a5624385089ca7394c85752658aca49924b9c7990a91031e72980c712e6037485b8edb1b1a38da949c6ab25231e4434b528f847e2bb2946c6ab0f2247ec3e385490f921d04945c6f90efd25ce1fb83f522a23c4c4b98fa712be25d40ac8443008e452c804914d22461394944c55f23ff108c8ff528782a6053c28c8361250b1d0c1835281872e1b9a738ce7104164182063c0c71ca6033c940500b9e2e0564805528181924a02941c24506d609d2940d1511e263634733527f87220f7c41e497387ee0fd48a889731e2549f62408508818f394c06390aea4f721543f94e539ca610e47b64e539ca610d40d590b2a4eb1a943c68696913323dc44c4e53887210dc21a843107ea0fcc7298fb11f5e3eac7c691fb0f2219247d488cd11ae226c2b2854909d63d140ae85570a0d446e2c083b09ca749d488d80c91ca636340628efca4eb10dc21a843107ee0fd406492751cde49ac7348975018a37a293cc071096149d60629274a4ef1c742585275a16e363476d5273919a4774283527189be1522935ce6b1ce247ee26f879123f5490e26f91fb8aba15228cdc0a1230703ac9094d8d807e257a5ebc0eb09d6053a57bc7f310aa22442324a01807e029a4f9c46504ee25864ae888e92bf0fd44b1495b8e3a1c642a6482d87ee0fc42a785190a2e0434240923a901f100c1ff87898e3a1c642a1475385861b8c2ed4729880a0ffc2e686a90d290f2e8fd839e814b02943f487eb11ea23dc40587e10286003404142fb8e521b9a0a2c03f01050436086814512b6155c2118433086e10e42a7840307fe456c6c68fa885ef235c4074145821a100c1ff854f028a150c3c882fb0a8905164ad810d07960bdc4b084370872153c20183ff028a0bec2a487950aae108c200840707fe490c03a80c1019a032412291051d0625c4500918285f710dc21c85570356490a0a2c4230872153c20183ff0f22152417d85570ea605640a247538356068c7a442fb8aae06ac7c7414587e60fdc1ff84030a9e1e442a4818d13e6108c21a843708720fd42ab882d0c9202a43a987f10fd2229447a88351016051417d8791084620b432483150f121e4421181ab1f0249ac1c286ad077e2f4a416c1ab1f811e2620283ff04ea09dc12281e90d36095c1df882d10c2243c3c48bd7036e2bda4adc4391ed6043421b854f08060ffc4ad85490f2242b2088c145028e04448cd819a92b706ac08643cb821a10dc21c854f08060ffc1e5842308563a646c68f108797043421c854f08060ffc1e5842712b636344af43cb886e10e42a7840307fe0f2c2ab8d8d1e5d49963c885488797155c74f42f7821a258421b84390a9e116420183ff0146155c1e592430f2215242a1871d0236129c932842f19760e040d6926b078a174c2eb83bf05a649b43e287c705ea0bdc93786ad01c549be0268092a4db1d943b786e6a4d713347df840507fe1a6c34882450d5a3e044b88e0524d301bc1ea8b76a4cb100c1ff87910a861c742668549080a1dd41c081ad03061f143e385170d5a268c37e872d16de0aec071806f0096024c1df925d84c61a6a1e5c54f021a100c1ff83cb1b1b1e440d58548912b08348f544cd880a0ffc35285cd0d210f2e03a854f086e04342ab84030802101c1ff84cd084606ac06080cd019209148828e8312e2460c1e983cb0ba215243ca8264899b028c187810d12c210dc1fa854f08b2100c20383ff229210bc6c68775070206ac0c185450182073c28b849b019a032412281210902439c732803f12e2029c3f887f3114a21544678835112a19243238273099a1bb410582150e4a23c447588dd11fa22cc47d859b0d8a1d72921cfa508463f0a500c3d3079607f413249f3918e233c47a88a510161fc492149639012029a086c961021a258a4bac75702be25ce32491a101510dee1bd838305a525be2008407118b0a6c14c803a90134684324410d886a109c211810d0b07155c794410d886a108c92e80cd12ea03244b983ff140227cc03a896912de00fc10c8433086a10dc1fa855722fa372c6e680a712e21fc43f588a511ee) (ReplayFast.packedGroup 6 0x14643a7895f008e124c7c543f7818e10fc1f88e7b1f2a3a5c21d8f91087a3e5c088843107ee0fd405487f10fd6229447b88cf0fc219243a7856301ba37fc2588f930d4e1e444168818960b086404249cb8fc2233647b87ea913735ac6b682d290cf0e5420d44b1807e4aea1f8c111018e10fc21d8e7b09623f1c1f880d702ae32f4750920102b2107c2b48f4b01421394075928687e310ec21f83f507e60fc47de87570c92233446b889b0a1212044e583f50c92233c45287f107ee36340558e07007a011c4338f9e87e310ec21f83f11397035c75043f18ad2107c21d843f087a3f2465f843107ee0fc406e80a91c0e1fac02e8d8d007e23dc3a787e10d56020c04082191f8a402c7cf89cb1b6a48ea258c11101ae12c2464c0a117ad20de14b9196896310c4063843f022239ec582843d230636c406e85630f221aac258836b037a49948f7841509d6126c9498691048a16dc41b8ea502b23d3a41bc43f07ea0fc413a8831106e23dc42a88c910f219241dd875700ba38126d8c1570ac6107c26f91fb0a2a069c6d8518382ae3a9c0ac815f1ea23f0c05081a323052c1608880d716094a3e44d88d710d14a3626f8514960b031c21f843d022239ec94f843b04da10c43558819036a4a3a564c4c50a11206635587910ac64a340e281c9160a2b2454c871106ae042c3c5881903354a7e94f80d71d4d4a7e7e783f707ea03744ba8e0d1f864a9c6c6501da03a3ca40ae8eb6a03b05640af901ca4e7067c8c151e58eae192288dc03f0432029c8f28276814b00fc0524e7b819e04426e1c79304c21a5a184c29706c20c226dac4e1098a12ec2568bfe936325ec4db826f136136c63c8929e89631aac3c884b10e2e1f22258c6ab0f224a343e387c90df21dfc36e84e90962150a486c3f507e61d5c93948c1852e0c2245cc6e71ce20e5c20d4867872210741ef83aa8223031c2199097018e10fc2198f6f018a044241ac8ef11710446063843b086604440d590bc8223031c6e1809f087610cc088883510ce459c0af8f2090cf055c4338f1f02ba2f5c759486782ae05640af92b4906b055c04f8e7b1e4205648c190149017215441b41118192031c2198dc308760fdc1fa81111bd639d473c8e7b12ea39ca088c0c7022210cc1fb8867018e044441a843307ea202c21992b6906b10cc6e1809f087610c41fb88c11e4236c46da91711b1a02a43a787f1114a15ac41a827504ee091410c80c122de01cc03886a506f61f1c3c98da4918339ec6e148679e4a02a43f888a5106a09dc10590689017363432488c911ee20c413b820b1d91044606480c70866370c04f83f707ea04444058deb1ce625d473c480b818e027c6e184330192044421d83f707ea2434063809f1b8610cc064811106d6202c86080c7086610c41fa83f30c92232446588cd11ee239c46b87e11182219c44d8d8d1e3e142424085650f224a74208840309d2446c3bf87010df21f243528f230432478c8dd8f07007a0ec288dc7c70f8a1a9438f8f230432478c8dd85f51e0e00f488d480b88660fdc3a792b30eae3c9401f85650f2202a43e387eb0d4a23dc4059174a56710cc1fb8f1f007e15943c880a90f8e1fac35288f722d2202e3f092ba822310ec2198431022247ec73a411186da0dbc1b5843b08660fdc73d8f2122e2363401f856b01520c543f487eb11ea23dc40587e1022240540b69182822310cc21d8db31b5e017421f83f707e6044273dc43123f5370e04f843d087610cc1fb83f522f23c9c8b981ab12ea45b46e1815702b24aca6e1c3f5086610f48bc8f27087645cc0d580c91cf600fc05387f1114a1fac47b87e10fd223d440588351b1a0fdc4ba916d013e370c13b820b20d5371e23986e69b8710ec21e843322e6157c02e8dc31b8e10fc1fb83f306d60dbc18a836d257e0446088820700fe0484960c17d039d4afe80d816d25654af62c085f4a4e749cc32452bb843246ea470c8e10d914ae6027816f01d6041a95bc75721754ad65eb9012921b459c790897522e1206648688a910314ace8c1901aa55f0e441f0883ca3e30ad48f88256a557011c2c787d2a547141494dc89911114a0e46488f7111149e63e392830d2d031e0639094a4d7011c57b80a68fc702840d18bd6818f031c85b408791ce1f8c042c08700020212805c41d07ba4042407c4872479031e063880f0eae42c2407c80f01ae4aac40780c7254649ac2b3900aa4d73ebc221915ea017107c3a7900b24d6055c93c526ba56a4a6c20f843107ee0fd493584430d5611bc1ee80a91f5a1fc445288cf0c8e16447ad526ba56a4a6c21883f71f561aac054846f0fd603741ee88f71cd645743f0803f00ae4a5a805d29b25661394935900b02b2110c7a2526ba536107c957926aa56b4ad422184411f614ad67d5844522c14ace94d841f0a32144c0ab848124d54a6e74d84431e2d49ae1fb83f124d6110c94d526b87ee0fc493552b18922122c73852af890205f428e49cb808e0fdc1f885190a26055c24089caa55b0e4402983b0a4731c7491c52ab818e4a9c40752a98d4e11ba258c11b09614a9e3a7855b083e137c6d152a583e20992951c0cf101d0c1e14b8306a0231ae4237480fa15e203c06384392546031480852a3886a10e440780c70e9e10ac0c0925f018a3eaa92fc4df24bd4a86738841aa53f150c91bc71d246d))) (q (ReplayFast.packedGroup 6 0x5129a4c19f0181195621285a10b520e94416851b0caa106a9a3c15b268b1204975534389da1b9a9a0c56f03d6170437b8599916e224c2cc533f8852198c433c7770ece20b443386e6a67b067c96a533b86be22c299cd33509614cde8df933593962802999c7f726632334500532f832602da996c76b0dcd4cae21493298ee2198a993c4790a7612ba1ddc4bb07754c963e587c90e7a1e6a991c1b501810d8e1b187470f35489e2d19226915b15d42ed487b8b3222b443d532187fe1034333531f9176206a98ec24504e54c6e23984aea5b3111496c53198c6a1a7433353178432020c98ad2010739469e26b8146826b04d48d352eb89a64baa989d27b01554c463f480aaa61f0e744378862a61b164c1cf530b8a5e228c43a530990e24c1e46680aaa60b21bc3ef5303808647d496553018f22133297fc04f020d4b5e35288e70f224b5a97ec7910a854bee3a58308a5f346a405b52f789a2145497ac48107394bce3a7864aa5e31b842d952ef8b9a0f1a976c5910bdd4bae2a88504a383114c8e052e98b020eb2973c3ab25cb1c1c2d652e380de00ea970c41511cd4b7e080870925bb0bac15352db8fbe21bc1db52d980ae470a96bc4150d214b560b392b2a5a71a6c1bc92d18b6e126c1de52cf88a201d412280c0a59b011c965c48707394b2624786e6a58f2144487524782ce491a962c4eb11cd4b0e37d85f90aea16b2364c7db0d914afe3c887c6a57716dc30f52b78b760ee295ac05701014ace075814ea55700fc05552a78846014c24983b0a53f011c1ce529d8942394a94cc3d3197d4a4e227928b8b9a1a52943c057016d4a16094813105a549d622783c8a4e7015c8dc526588a201d4060524781d6040291ec0a7000246e291dc74706c60c1a914c24d235947ee0c988e1001a02da8ebc62b049a19f28cbc55f09be114c2a4518d8b9a2dda73dc07510c1394e03183b69b87015c3f491a923712ade211921692e700fc73d49698816475a455c04b11550f2e1c483ca920b025c91d48fd8866117a407c097101d23ee1c492aa91ef025c91e47d387121f4a47ac4571b8523be31e927490bf012c42f48e788a64992472c4572539238e229897291c3026c92345598e26156246ec4c9156d234e389918c8b871c4c2e145c58e2617122e3c7130b8d170638985c0873b0e241ce43a187120e821cdc38907350e7e1c4839e8e4b1c3c39247878e221e1a3c5c7110f151e0e38887828f0b1c443c243bd87160ef20a4c09b0291050604d8140828f026c0a343b587160ed21ddc38b07750ee61c583b8918717945f941438136050a05dc09901750a7e146829e816b026405a40bd813202f205bc099016d0ede1c583b68153025c05440ab812e02aa459c167232d22c614b9284901b2034454c4331ca52186227896890ab114c8fd485190c22142401c8ef10051f5e42a87d69047215441147ff90aa1ffa2b9c8f70ae5211647b8844803723dc00d481d91ee2072073c8a901cd074e46e81d2915b237445948a591fa23823e7c8fd0f9d227e47e88fa912723f4458484d91fa2132409c8fd10252056482881490a7229442947d191ce1f42441c8e711852206473889290e7239c439484191ea21023e6c8f50f9921fe47a88d290fb23d444f46c991ca1b2243dc8e30d9115ce456857287fb22041fe484790fe0ff2422c87d07f9210e44183fc908321ec1fe42b5908e0ad240dc8450569200e42182b49003210415a41d39036074a073c80301cd1f3e40080e680371f3c00d47d78fae006a3e8c7d100351f363e6801aa35b10fc04c91aca42f01341d64547813a151a90ac71b24510dd623d8374a4271c6c90a520f8e36485a905c0a1242547b6171920e95771c5c55d51958e3647b2118c71b046105460508150829b02840a641538142054a0aac0a102a90f3e1c983ce878f0e4c1e35193813e4652060c09f01810c3614b830c86170a5c185479b8e321e6a0a7c0a1029d11fe1ca847e81630274058472d8e2e1cb21d5c3910755177638d85dc8bc31c6c2f045d98e3617623a9c71b2325176e38d85da8bbf1c6c2ef43cd87260f321e4c393079115fe1cb857e87530e441d443b187220ec21d7c391075d0eb61c883ac83af0a640eb42258e3a0892256c71d095912d638e84b4895f1c7425744b38e3a12ca36cc6d90ea5184e309920a981f0e4460748d789021452451c8d71145480643287e0a3df113c20d482d89c620b28d9c19d05a5465e04f9272a30712841fe83b710fa23dc4384f9587fe102c28a4f938e9e145a46cc8a511b13a5e2cf85a70dcd245e1c883ed075920f61c8883c821f115426f855f122d02e6031809907161f843fb88710102020c05b80b9076e043c1a981e91cf51f4e02385970fa501ae0358e96907b0fb441e4f918b6e188a74bc06d05a52a5e0be812f152d39ee0a2808105c220926dac74f0b0219326d8c45309be157c2a2426984d208726b6d1f70c8d35ae25d8080997f0e4441e47e790aa1f9a3f9c7f310aa224422f4cbd8eae141a5ebc05d0289233e15a86c923662102424c47509e120b627086e69033011c3e9480da53210ec21e9172844f089c16947eb856a218442447e38f8e4a2c3e443f791ee20321f8c7270f95031e08880d7018e10fc1f88e7b1f2a10ec7c881111d2e0fdc0ab87eb1f1e056c3f18f428fd7107c26f855b0a2a) (q (ReplayFast.packedGroup 6 0x64c7cd54eb8aaa118e21a8462a9d310e422f54e7a4aa117aa72d2550735538e10c820d1c59538620a84030d3e198a9eac6ef27a9537e42588f8a46b011c91a54dd88723df2a6dc4150816536638d87190d21535e03180571c8d535602094d380ae020aa68c1590151533e03b8b76a99b015ca3b531780864c5aa65c411082e0b1403d88c4a82309d4088895d282130062c7859119e12ff69c38bfba346238255ccab911ba2fe65fc84bf09762ff25fccbfb098a300246ec4c711ba13045fc54c98bf6483aa63c06b012553165b18beb0bd62fcaa61c4a11de553063f480a6a97f112c355846ea97b18ac21b8840a85f50bc23054bb831a1512a5cc17b0702073aa5bc15b09ae050aa4bc8cd292d52d68ef8504a9672224a5454b189a610d442254af9dd25252a56c7ed119a47d4444839d08ba12042a78516a95710e4943451d80c60ee228bc51708061472a54c55708b9202640480aaa94f05b490554a589d6068c2a254a3873a4a3c28241338266528615180fea4af155492b549f8fe21ff40538001016d3e4e02380a7119a22243f691f508060e74232845f0902153c7c9895ea93b01741db549b8aae121c22e9499a4aa0e72a4bc15b292b011c055421f85b6087aa49c6410479524694d84608cdb187455d46658cca1014336548f8d0a52360fe85da904f00ec46281f705a5087e10f8741904e0dda39fc73f0e82106aa45c3550f0952262f288d2a90f0f6c037918ca90b0e44211841aa90710ac0c08514a903184c4d183aea8ff1f243e386f91575503e0228591281d20661c4881885ff1cec17f46f38de614043ae4bf18e621e125f6c34d06e52fa61a5837296cb107490b4b6197d22d945b085e516bd2fa65f685eb0bd22fa25f6cbf10bce2fb2a3ec4352463116c918852ca8f7478c8fc91f528f30fd4445845ea8ef10e422f9431237151d631a8668a8e71ac48edc42108dd09a63f688cd23ea476c134839ea8e3137c229841aa8df0114053546d8d46115c34a546b88be51a61fa8646a8cf10dc22f54658b22467aa15c38b2855518e2dd8876a8c3517c95b48778bde1f5443b545fa83223f2a2ec3690f3551062689440a8b72104463864884d301743f088710102020c1dc82e104d14f369e692b2a8b31054333545782da51562728514a8a7105428a54518aba4bf2a27c2d7119d513602781870161512ea18845ca893125c964544782de4acaa22d42308b9510e2728152a8831d3c28c52fd88a64bf297cd2f90fbd50fe0b381a325654dde33686670e7e4ddaa1ec7d10fd950ee2d29318a8731dc42b58519082a198aa1bc6390c6e1244a1ac48b0dcd50ce97c8886a85b10e4a16845ca8631ffc448542f9082221aa16c88723524a1a411c82311a150ae95b862b27b950a6443845aa84f01049cc942591fa508e3f38890a843006ca0fc7cf100150763c88378a807500c1dc541b8ee2144aa0cc8731115505e3239415a50623f2a09c54b2823223c22f540f8c8e50368d080a6a81700fca04c8fd280f3ba4053540589ae2112a01c5e72375500613980bb27ff46a441753fd872615dc2ba803b079a2ddc2268374a5430e4c95053fb8ba20b4a9fcc44d16ed4fde8d493dea7eb00a404952cb80864b2a464c6350d2d06be0d788c8a5bf014496f53f38e120a9a9f8c39f10d621b441087e703c24fbe0078082a7db0fb460751b1a36207829f5c62b10864efa8e5d1cb03c14fa63f38082a7cf15d437353e589d2139c9e348438a96210a9f1c1f703ad4f86024859707414f7e031843f016d4f764398846a5bf03ac96f92b8a71b0f849c653db8f221a42950c44f25414f6612680baa7af054c9ce814ea38711148e153d585b21c929e9c2cd04c94f460c68142a79f146428a87030e7e1b9a9e6c36102a54f2e44f875aa79313bc27693c78b4216a437353c58cf623643fe53c3896e0eda9e0c4a117bd15ee0fc857b03ad4efe2cb93b8a77b0f5465f53bb831a4aca9dcc62b0c8d089e1118226a76f110442053b589de0d7c18353b384be0984169447b88f649da9d8c26f16354ebe0b980eb02a54b6e21d84a125b54eb620d81530e920c1a9d5c7e1119a4aaa9d4c0ed094e11fa9d3c07100e60b4a95bc43d256d09a60f582690ab124161c58904a71f0e4c9c753a580f20b4a9d1c0b7235602aa9d0c4290eee125428d51c18c6a02848e0539f8a36054c9cec36111614e6e9ac86e6a733084c8dd5397808e163c9bed37d01554e562c092f2a31b113c8c65393809e02c29c8c5cd0c454e3e31a91eea71b10942d29216a6f74dec8d6538b89424e0a9c4c2ef045524162438904a70f110c0c980baa70b03fc385810086131d0c1845383887a16ec1da5381808e164c9bfc0a726fb26ec1cf537b8fee233405353798c724dde31b86e6a6eb03fc08093738e160a9a9b8c66908361d3c2688508a6df0ee412285b70d294db63a78502a6d712841db5369a4f622129b3c82d0dce18e420d53658b4a4a9a9b1c391084a106a9b0c44324e54d7e1018082a6bb121c98b535b80a60eb2945c635089e1a74945532f88864cba9acc0ed08fd4d5e1059335a66a2f5a9aac3b9246646b298ad31501014d4e01f820b14021fc43f68821244247d40a28085073a003c09084810213077414e810382120084081535184164d3e50089cb02894d36007919ea69700fc109930d2402) (ReplayFast.packedGroup 6 0x48649ea49f9885a02c24f3c0eb02991a3e21d936a8d171a2c347841a93ab1cc44ca8bec937b1cdc3ae492b8dda17ac47fc2e30e491bfe1a895b68367046c0d946b78eba571c47f4095812a26f21a7c6fd0cd9025604a809d244629ba17cc6f505410256537809f0d6e1a7c13389d5012a29cc17c86ff13f20d3c50781cd0392296c264892a869f0d3c32089e714ee19744de49e785be1bac18a873706e62656917875a8dff29cc050921f06b2480c18592110f8a0b2436e81cb0aca24ac25784c1149d0be635b809f0d3e099c4ea8641061e1dcc1c08a77141e1bac16f834906e6216444f875b0e6e1cc44fc921f14f5025635b809f0d3e099c4ea86af0c82106420387bd0f4a1ebc5078a7b14ee19ac1a487110e62574418786ff15760be44ca89f904de0cb404a46ff8dd21bfc3ad89e712020b5c4b6c7db06e50be614782f9141e1cb4ad78abb16de0b541a08995125606d4a7b810b12d9574604e8238ab9f0284901830b05721b34396429f8dde0a7aae6c2e72b971c1415355c9830656f2ae3d22d054129260508a48ab8b1cc43c355c386be0c324a6c35f0d2d025604a894cab831d7444f88eaaaff1114abf55bfa8624e1aab2c55f039d48fe26b9565247e02a2adec7750a3156ee39d8786a75700fc02b93ab010556e62c0937cab6f1cec2928786ab6b0f5c8c655b38dfe56ba3a0c05f00c2200a10ec2db0e820872ad8c1b5038e1522ad7c2ed0e5956b617686ff054d56ae21f936eab530ce428d4a69900620a412a4947928e29a42808a3aab4f105c20385690a2901fe910807e94930d7c90149578efa19a24a3c94709fa13fc5244947928e13ec4ab55a5a3ea211aad1c393072a54921e0c11d078248daad0c6fd16dd567e0fe826aab3b1e540d68548ab3748cc95b5599859212ba453c7ff114d5156a2a80a8ab2f258413a559584e60b6c13a559382be02a2ab7c43900ae0864ab75591814e23344449466ab1f082c139552b80b254aa052c09701491dee03a803a8ed3146428a841b0ef61da42469280ab1b4b6412693feab1746a4a814ba588862e929ffd3ff04e555c602e957111f956260eb803aaaff55fc8dc558780c64ada94dd29b0a0d4be697c8080ab0b0634ac1c121039d482e07592d509da482cac0d38509320402abfc7fd11b219f2abec02b0b6a2dda9ccc041273155ee21e954caaf3111c1ec957780de2ddaabac5750bb155ce21c805708be55c6a118082aadf117ca118144a37701748dd9305256d55b612691e7a3ce02a2077c0ef033a053aab5c075231955a60b881aeaacf03a40958104aacb056c0a151dfa3be02a2ab1c1bf0181118e2a98462821b117c0868464aac310dc21a9142a8b3100ca2c555f809a0ebaaaec3ef088e0faaaadc7570c562022909c3bf0c02484a2e1c1eb0b851e2e1ab878a8b8715bc2e1555988ae01d42e98b76a807010c444888711162194437922128060e7aaabc43708c1394e21f8e52aaab18ac319887a921324243c35553a9ce53fa9b7c063235221bc9b791b8aaa30174250930b076d553e021839ca9770f8490b4e5390de46a40318e53016e126ca5d534b80ae4d2a328c429082a194428d554d80ba0ee2aa5c20b01055526416851291af055c46b528f873a4a3c2815547823612baaa2c41d07a20eaa989c50726262272aa1c4210ac21ad42375541a96a02aaa9fc15b101d54f61058084aa7747d41cd553989be1574a0d53a5a96a02a23c1c7310f0501de03b93a4aa6f109c1d554559dd223f20bac17528a954d68fd87e8aa6706e42a2553182b247eaa97c051076154b6910888b08c954ae02d883e976f10f41db4baf976e131c5d751ef872647baa94c05708724a1c3fa9512aa4f01d422883c8a5df113c9775525822e49daa91c5cd0c41511602b8439288a020292cc057007e4962a90c4230761547e1dc951da832117aa8dc04d0761546624d9517887e394a9fcc43908b9021e04387ec9ec7139496a4ba583264a1a573cae71eb23d8c2c78f6495cf2b9c2c985971f952b9e7d185911f41062e215818b01611c3e93b93f9095d0b9638782e50216200a572c4af15712b8e5728ba515c60c445734ba595ca0c4c18b8b9a9743015c97c8082973f155422e4aef852a2e945778b9f06362b8a5ccc5cd0d2a098c03a84af079d2b965728b99063a2e82577cba506320c5c5774ba5852e0a545d28b9906462b92a83c297052a541aa61d4c31dd90fc63b683f09757060c1a1485d90ba2eac5cf83111749217642e8ba106322e6a42ec315063e2e62415c82b10b954560be849300a6041aa89c0430101544602380a6aa1f10e48dc52678872015c93391b8aa1b326c02b8c20a5ff0a5414d92fea62b4c54a85c043008233c2a84c1830eea145aa83c18307021dd41a05505841a2e12a3dccc7196e3074a3d8caaaa07221c22f55018b2e164478651fba34a46a422191faa9ff163c1cf54fd8d3e51d2983c59d10592ff69c38bfd0fee001498354fb80ae018c6f4537d808e4df2a7cc06328ed3cde08c803a9d9f105420586a517cf172434a4be18ba60f3a5eececf0b2e3cda558c76d0e0e145a05ac0570169087e1a4826f03d2087a557caaf17ba2ac425e8ab497bb130425f8be6955f2f7455784c917c153de13781e9240953d621c80baa9e716445af54f18096013c07154ef80c610fc05e54eda262)))) (q (q (ReplayFast.packedGroup 6 0x4f4e16493d2ac9b21ac2a5864cac971e442ae87c8ac930c7c14f4d358092165c69a56478c564242b22c29b052a0412b21c0492935590622f896192c209ca095c04b025603a4080563f91fa495692a9508ac7b526c796563b9ec63aeab1ccf631d59539ea7391d8ac6f05c40a95635a3b210cca735479a3b201242cb91f528f234d2b19c48107354fee1ed885f27f62dda1afc35f04c94b3e0c692ce836306c413092649a67114469955a986ea00eaa2dc62b28b54e7e95c816f0856139469195a9273d58c613081b123254fae1c493eaac5f52f4443562d89ca146a009c81f00260782b15c0eb02de04020f1c09b03c551b62cb8646a80f4f3c20d540382de279a8f7c42b23dd4ebe43f882ea6cf18d4a36511f89ca4eba811c4d702b6141a7fec403082a19a2699c71b0e3a01d41e74d1d9a3a05640af90229a3b3ff40ad911e99af11cc24c49bb815626ec1ce4ccd886e10d48bf48f9886610d47354853808e2056a03845e8fa31c6c1e746c784661f42361c42926cd0c962148663082a144a157c43d29390ab6219805d28050a3e21a81e389ba21020cdc4d709a640520a3c29b052e054a0a0c1e3193e033c6998d272c561dc402380a705261fa48d287f110a658ac27981e3055e1b1c15686c3051e0a343208cd71a3a0c943ac88f9102a22cc6668147028213740cd4cd7808e029cb15842902ae497c68e8159116658b466b4d33ac561df42148047014e060c92f8d271a6658b621a94acac4b589434b562b9a5e58a62439234ac4f1ac433156258f0214c29a1c4ef2685588e2c08818ac3f0e74b0ed25508c9586621a949aac2b100c20a866aac1f22242314fef9fde02aab05c3ef16ed581e36686db0b6157364458462ab771c7408d82d2a8db1734a36559d8b265862ab3c4290efa060c92f55518e0216c2aa1d25508c553de08c960ea39701248e54a73887a29ca905c16724154ff616d94f68dab1b549fe523d887248f291fc15b247d54de21d9550a87310a4a1c52dfa5be304a96bc45325ad25d604b8974853f0b6414f494782ae251aa97c5652b394a7621f929c91bb048446e4133809604caa65c2c3299551b612e946caa130124986457380824c321c7c38f0ae5039e14980e683a70a440e947cf85261f3aa26c04b2acd506e1a695c48a3b10fc28e52c586a256ea2e1c5e70b85468e224954297c3113c5f0519b8ad6542217fc35105fd35b60d192c48ab3179c2ac4d359ada0e7a691c42b28990cce19995cc99ab0144a9b4c13884e54ba1ecc117246d0dd638e837483c7011c1c4809905260a44b0581e31a6a304c66c41e387b2011c1c4809905260a4414680db2c3a10a43be81e3014e1fc43f488cd104223643e6888900c6348ca4383db1a7a111468a8cd9049a33540ee8663040618a431185b70cf5335635894671a4d078e2c081e319b1304e2c981e292af468c0a441e3808e078a455d19b08bd1f46214895687b3011c1c4809905260a4405387e90f9a585402380a707b21f4469184292836333405084e5271e34f4466888928ce587a1ecd41b2c0e011c1c4809905260a446098cd5014e1fa446687cd1112015403180571b3230f445583d929d236a2455c39307320a2c45556218726106a8f7c4e523dd587e06e8d26a33749541cf47d1a836011c1c4809905260a44031843f0fa250f43fc8157016e06348cd8ccca777055c9dd541ba836056468e541b85260a3ca4a87e90fda46948fd91f5028e134469996071a5e10a42af929f0902506ab0ed6071a5d586e272816d0a3157de3be95f683c7029c3f8882103c558661cf9617a4aa519ab0ac0571849584e269852e9157012c0b3812f2416024c0d0819d009603ac050803b03de22acb04561189025812b07c11709525602b06d3850931581eb0380dd008e0e2404c82930522582e61280570f9a5302b04c04b01d604bc0b380db012603fc174822aac0f011c46b8d26ac0b012c0979246a87b0a4c1488047287a52528d7d1af0d2117f62ba85fd0ea5580e94294a0ac03137caffc55f0a2957f602388d78872526a0f1c291051a01140f14891a53e235ca4a47d788720e2404c82930522015c021845f0fae22422a3c0510a8d2d961ea921687bf0f7c5b255fb89c64f1aa89c05d2a2557e6219954cabef13940bb851aabeb05ac18081a1029957ce0d184eb02d6053aacdc59326f94716031843f2b364712af8c24d23d557be2dd83caabdb2224af455eb84724c62af4c4392951579e023949aabcb113420d55e390ae0dcaaf0cd6b076d4d76021935cabbf1314aa75303a6061fb2aeec48124694a061ca9280a553112c95451e3843229ec8f1539f8856061c07584e5273e511aaedc043293557661f9845cabaf004404155d58082082cab855d3ab561f7aae8c00f03c1571e1c584d30876210248bc053122d50fe275943eab6f109495655afa442222ca5454b380ba1a3a9f4c3dd28e54ede21283dd0b4a0eb29b5c05d0fd24cee437868ea5f710e40ad92ab119a52ca963c15b274948be02683d50755488e109921f808255ca0bac42b02e9052e0a592faa397472c1cf5219841655ca908c18d1ec52aee22180b694f74fa44364a7787ba32fa539c09900c650aa537c4730959296e26993b6949f0f749ad4a0f8b024a9a197c32f26751a661a8873b05fa4b1c3c246938d321034349429f853e) (q (ReplayFast.packedGroup 6 0x312462282d2adef01dc25583ceadb7011cb6996daac9b163cb26839eadeb15a420f8518ade718ac32252f980ae4be2b78c7190d255bbeb758818addb134c28156eb8b2e163c81b56e985460b4ab17d62f28cd5b9e21c94e9286202eab72c3fb0a054e461eb9390adc7137c72956e1a87e404ab6fd4b31f694dfe2c0937ea9ff0efc55c426981b609a2833c7170e321f22134c26929fe0384833506f808e5b7a833d06f008e419cb6fc39f10da5b7693d8a0092e7111402b87e90fda46a491080b7237225cc040540d808e5032b6dc0e1217d5b665738818adaf1f4c7ae54ffa9fe5b5602396d3814e233444494e8a9ff53fc436927b2a2153fe134804729fe3dd2134c0db04d15b463a7918d8f021f1a325c09710d6218c436854b108249ec32584f9015512a635d844f0b9a4634a6784a904415b3e437929c84d309a4b66c7d31c394bd697a919aa31b1aec8c656cb87fe1512b64d19b08721204a4cd49908bd5aa63fc8873253953be0c694eeabc358a4739555b81b637ea64ec15f2ab509a613480e1193a5782b4cc15b275532763e98057008e280491a87ed119a48844448081193a121c831562da87e3cf2af0c269289b011c05387ed23ea5132a91c4872175463622785cd231a1894a6780790e560b4c254c25b0f261a4a134c047014e1aec07087d3103248d42c08481233609a425480470fda488402b80830406020446688890fd221bc64e8121090212ec0be951702064164ad6952289531fb4910804700ae020409087d3119a22243f491a90ad603841c28c9d095241aa960c18d039d25ce0858353049e25ca64ec4c527f112a622280b7031a4b02134c8190b021f4c02380a70fda48842b586bb070a0fc4070807d0bc609b4af0866f1eba326c64e82691eb6113c2e6962d040609f404186950d2601547388793079e12a4110562dac5a188a134c04704d158b67ae9235090215ac1cc83e72d8e3d840be879109be133428a55e181c2011c05388cd11123dbca338f78aaab5a24431553d919a2194448544da5963dc29a0c41f0ace52fa935c075079126ee02385130a3212040ab89baa4871c44389867882ef13940bb8518a2430174af05011883e159c8084f9382e658b2063c0c71f26423a83ed6a9095d3e4e83e96990fa6031c91a96c70902121c822904309be05f42af8f930a2941f606390868213003c08440c7818e430406480c72d325a0c837c7d31c4d409e2af96c29ad712b43688473025651340bd82a6810f082c043946e96030abc02e8d6a818f5a6402380c7160251e4b0f9235102a49ac240843712be153c839874f2d852c060639699008e587c91a96c7102a49ac24084370a9e130c58040c7ad3241bc023902728f2587c91a96c7102a5024935848112be153c3a780c70b9a41d4b61906ca0eb06ac96b5027ad3241bc023961f014e48d4b63940924d61fb42629221204e41dc8af94872a7a3a1a813c0c920ea0214105903883c718c40f14b018862462c8c281ab287e05f428b919b2486409c890879f0f3a0564580507b87021f1a83ad69f1d0141beb4c804720de41d447d9479102a10dc83e5075a0de1afcb4c8399019208b41f7955516c6538c105907aa0df5a64023934111f651e4b0f881520de10d4b4f9074a683115cb4c83992d964d0403a80c907de2ddc2db96c8a68319bcb4c80c926815b2e22b866f2d32028c1cc80c903560fbc9a0926500ea55645bb823d291e2eb2b64c047014e205491a926b0fe210d426187d5230e3a1c10c85f2ad8f10d42aa9252a3c318ac8f056c5870205ac0e756c382fa145ab60c2192375419e2cb858f20cd136e31984db1081177e0fe85dead7f1c042d956ab886e5aaab5ec43710a55aee023955284d310cc13440c7818e416c0c18516aaab38b49c08e8aa68355549a0905f041651bc8f587ed10a609149108435028a457cb5cc0552d5d55567378e2d1dd323f4774946e8c6318c4aaa56b78c061afab4cc0c52d31078e22081e2ad6b03b424c56b38abe137c4715699ad323b72b58c17901fd5abe22a81ab01815ab6343868d0c415aae315867aad5311cc080561389360634b095341808655c447e820b26815a660629698a85310dca1456a7a9d6506434756a5a506116ab51c71d0e320de2b50c7570c995a7e0d58854ad3b16ec2f7569ba9363b7ab4ccee528f23afab4bc75702ba141ab4ac10f1dc10df61be81ceacb703246f04003890e155c1c494eb11122194b2d839d000652c2b49c88b29d55a4611e834497ef14ac5fb568fa5061932b46d5cb02055a2e1cf91f70c955a2643794b2ad0f1d3c28b568588e6089407f5683a39640c2b40c62b087a21029f7c62b087a21128e5c04323b2165c105886d23961f9c9f7567f89422882b3ec4ad144159eea4d90eaacf31d2418556778bae0f3a9a0c05d0866010c444888711160ab4432886f2442553c1cf954d2682020ab0fc4870aae587ab3ac8fd2ce72224432954f11164884443886f0866527425d9512ace32194965566f808610cca4d566da8f240cab35c3ef16bd59a69f781dcaccf0ce408156658016296ab27c09b2c9d598e2ab8464acc351e470e565f8eae59763158648acb70fec432889907370e6c3218502acb31e5c3a656578856061c28d56558d1a0f3a2ccc56f0b321702b29c92b11e322ec478565190ca553ab27c4d72979) (ReplayFast.packedGroup 6 0x496c92888cd03b622244f184bf27f15e2e69b80532f065e1c66d8c2700ae084c9a78439184e015c66d91d32442222cbb280d5052a0a6ca8a94a919055d9666d8c2700ae5e2cba88a010fda48848e98d372f025d92bc5ccdb184e02cc16182c52ec201ecbc092231a6d5e1ebc38cdaaf13055c8e75787af065e1416182c1056e0b140688c5caf0b0114b695783af065e146505781884a5e02bc2c05307220a6414d809f2e9200ec02a80752f0a5d9461a9409008a3082bb2d34f28163516bb28d44af0b0b0c16082b7058a031462e5783819a3282bc0c5a507a60eb2bbfc2970536067c0b5814caefb1dcc11c577b84162f5aba4c09f2e915de64448887119a46a491e5777a8ee0004b6957759a7e093465054ad808e4df4053815729595dc616182c10dca0b14bb85773884a169433157718b9a4f6c5cc576f87e6528abb6c7730cc55dae4f5831113fd5da618e8b2e9a1f312c1058d0eaecf313c1058d10aecb30d41058cf4978b0c7c18a8bc4ae97124cba5576387f61422bb0c09d07220144462575f807e2052baec053092659129fbd3f70fd15d6e8d4888729515d6602188d6aeaf12fc22e575580a600eab97c42507a65cbaba9c429271d5d4616182c1056e0b1462e574f8b6e5d3612e84570c6a1a8c34a52e385320a6c1c992e2ae97061c97f574980d25c92ba3c6f513795d1611b89f8828f13940a3558982020bac083526b80ea11441c9809f24d62ddc1ba85d12b111b0e2d186c2ae8751bc8d0d1a1277156a603a84510726027c935957d2b515d06005801129794bce2c092f30a2558de07583032c6d5cfe3e587c70e561e5416945798af2176ab9ec7090dcd5056a0a965ca82f1604a0b573b807e5642b19c5812c654c1e2d19306a82f18aca0b4779884a014c2d286b30762123c3bc5739884a0e440c4877d197e124c95386552e6f102c28d5735a962583ab99c2030c4157ee27095faae3f5c7ca595731808a10f440a572f8b4a0ea2b96c875114614b28ddc04123755cae02e942b887a50aa8ddc21323755ca61c584d32af74f74a5948778b76084c2c888772af51a3e000868e9047208c3235727813e01a4690972587220134462572382b25c8602280aaae3f21ccb49571d808a2052b8dc9b303b626fa08bc11709650a7e0ed829eae274a0c9dc57118bde5c16441888aab3b0124ace5617ac2e476262ecc5d18b20b4aaa8c3970802104c33495510ccd57be2c995ee9bb310dc21a8f349baf375c6ec82d2adc711e425756db891a03b4080562197e62fbc2f48b62abff1c1c24c86e10b6155761ce889189023e422adc41f2242156c3f4886311214be622292f88513036c14480b504d23904134934b2071513626b9016a87b10cc22e4827904e07ec16943258ee215ac192541fae3614629d0d70725394e6e02b886310da47d48d487e711165c4a96ec15b23f536ee08392dd020102d605a96db1b754ddeaae962107d502d606d80b4a24311242ad96e2816b038405a40e7887e448205ac0b501ce409ea91923481cf02d46dd80e7204d4b060e08106a04f011cb8840b5808e4dfc05a463388524e8428d8767273502d631980b49b77036c6dd8f748ef308cc332877926ed3e4626f817d2bfd36ee05a8dbb246a121ca268e049b7f105428d4dbb808e029c3f691f5073e1604319c6b302fa50e2238c4371f9104fe2c08f90816b036c05a413984d2390205ac269016a3f2c74580e701c245d2073d235008e496c21c9704816b03841448269016a5b5473c40b584d2011c1c4809724b6280402b87ed119a48d491091f51112534c05a943d01ce04e43f691f5073e16041018481119a22243f4886f024205f40818481098e131425d93f92a2e454409f919b2b5904fe3108627077e2bf2073d235008e28043f691f5073e1bdc92d922129a60b843f491a900ae09a41c480970d525b4c8bc90691b7e111410281d90b1649cc05b87cd04a2042c23882b51002039c452813f0c66210205ac04714021fb48fa925b246a233444482691b7602d409cd2cb098a4fe48b540b5890204840ab8103008e1fb48fa839f2442534c46688890fd246a402b8269071202d409c843927f252b405b854f06670ccc9604139a352028c04b906903b21f3409c80b7088645c41208339204d02d602387ed23ea0e7c466888924421fa41348389012e534c8d48057098a4fe483481d90f9a04e41c280b48273063409c971c9b77011c92d8a010fda4884a6982e123ea0e7c3f491a9246a015c1348389012e1aa4b69917920d236fc6dd8445040a076493980b70f9a094408584710272507ab8ecf6320315c6e0ab95b8a51b156c946571981d65c5e0b380feae2b0f6c1e4561dac3a0e7ab89d2b508724fe405b81210a9e4b02b88c8d71c751b5e36b8498ae1f47d444594e8851309a47bb40b580ae02d4041824504060a22b86ce2902b6383a9b7d2111fd90d761ae8696a56712dca8b511f887e114c9b7425984b2447a0b8c1712565189638d87170c494e760c693dea23f096c1694f939ec6447c9ce8f929c371f9c95a41af835e386ab85c1af1fa15c26157970790de1fa2b82c4c524a55c0e2e686930f521882134c0cd04d15c060af815920255bfe278841a855b0ab447e56fdad562364b7dc88f28cd5556aaa92caad17165cb4553698c564da2a06d40d0c995be603783cc9893))) (q (ReplayFast.packedGroup 6 0x5ca610682131c95481e24b8c128d9b1b3490356ff8dc21b6c278568b80925a2a9c9c43b2e5115f601c81d70dc21b6c2be96fe98171b8436784989713302c5c285e51711302e2f585e918150f161ba803b078a04742594185830a4e4ac13c2c7057208a2c12c1931741478e02191e28caf4f9432b9362b0474f7ca18943cb043055c47b581f84264eaa984c03f26121472c0ec63508a64d8aa5ec555285950a6a5e9428b037102c32a581982fa19549535817a83253a2c0ac2452d55604eb899556b023394c20a95aab01f112423757438b2e5d0a23bc4ef09da3a5a0a9c47708ea054a9c9c42d27256036a6987e110ca15cac05c5eb03b65922518c29505d20b4a456c5fb1159287e51884c1143d4896377922527a9602690e93d4af530134bd451bd808246f2bb8c4252ee1601e02683d500de024a72bce57300b082cbfdc219206d395e72b820d1c4124d62148934ae8f0c64ba3555185ba2fa29c8c3912aa147be353939097f302848f748dd91ba2fe296fc16f25bd475e22291d6aeb7157cbfd53cd81d64f32b35c3512cd55ace025975aa753139c9d4447b835a5aca08cc11908f536f604a8dbc817310fc05c4b99889e2e62a08c64128211da60c48768a5a7114c96953ad81424eb232ac3910ca94f3e20a93ceb0071fdc466946e80ff082c01f946f233e1fb4007807eb003123c74b57ff910e2e7abfec19309ba155498541bb89ca014c2498f6323fe06ec92357fb89be520a959c86f25655fe6031879108a64d5634b8691048a16dc9aa57a588725e929fdc06f27f55fde31584410cf55a061c59680afeb23344449662abdb2334af64505a9221412bf9c04728115c1610688fd0b225c14b4e5255a4aa117ab0ec0490b265872aa5c0412a951b0e2ce86c2afe30144bc057ef8ba65e0abf6c8170331535610594d4afd70934a3b57e988be508c95a44a987a612a28d8c0412362534abf3c043237e1f843ef922110ca21bc445839d293a12dc22e57e590c20074bc048438c56210c9dc57e38dc216b2927d24f24515f868d78262ace34b64b3887f6afbf4cc443857dd80a65e02bedc56d297d5f661268894881b103433157d787ba4aa2beac4932fa7014caa257d187ae4aa29ecc44527b15f3e1e397cda99e4c6abe5c4392aa60004a3b57c98572098abe3cbf309822acabe2c15f2e415f0e3c0852caf8313242fa57bf8b7618ac21e867aaf7b064c98557bb8aa24c2abdcc86f2a2d5406a808ec4af6f134c221809927d55ed6372927686cb0d9413557b3858a1b942574bdd97ba163c2c98ed0a7ff4ffc8dc57b18096482abd7c493273d5eb6272953caf571a240fe8578ac6f13bcb1b57a996ca0f5403786d52f295e9e4168632af4b155422e9419253924d63b88934af47160460957a19826151c32f851aaf3f12049b648a7a372229c296579d88a61e4434d55e5818e038a944c4eb01420e4caf2423789be4a220c5c23703154e4e11b9392af3746a48e1579992ba09d2a7ec01d00f222b41d649738fd246a496c8972a94f068ca5352bf8aca4afa9f3c4e709d2105422987910d3e53f433386910ed64f9a958d2b12e2d5e5e2b094beaf2b2d94972922eacab14ecb2a579382b64aaabc8c43729515e3e0578ae0aa7310a4a9c530b8886128498595169ad735ac25946d7884211ac33446cb8d961b5abc6c6e50da61262bc1c6370afd5dc69e38b64a473137c97e923910a95c5e1c8842328e15ae68e196b1a8621192b35c73b05f95456214877129f952d60ad80aaa8bf05640554abb80ae2aea9cdd45f2bf1325e66d939b008a025413496d31956330464b8c1d2e7651bc40a940919961fc44668cb10a9622241e9886128d2043400e92e8992f025402296d304d2325c655539b812a496e022940f07ea205264bc29b052a545465d8053008a04bc615975b01fe325c240815709ae496a98ac07508a22dda0a1c3f7028530ae0258c2aa4b702ac2ab94b498570a5414d812f2e2d025661580951a41473e36986e5052a0a6c24c8106a36f10e49394dd58096473a615cc2b19ea37446158cf51a6e011c05387ed23ea542466d4dd18bc6367606680b49a8b0124b0c4d0b88a64a4267ac0d518b1329614a829b009e5ac2615d25b1a7202546158d451a1630840218ca518a62054a048431086e33d468886350d3a5dc26a2cc2b00923294ba8881528125b4c21b8435236e09146a28dd5198234246e84d45af0636746a28c352d5e01549a751b7984e1dec68b4dd5a516332c6ea8d0983564992652cc2b05860b040bc92ff018a098c240839d23ea222c22f9467087210cc6658cc125165e0a615c295053630ac684966b02f24bfc2408c27009e03fc021954f02420724435939b262a20846528c9b001e46dab35cc1718a6488c6284d09808e5b4c9c08c9a985703142f186e30da616c46158ce318a6308410c89712d8e4d3c12296b91a1130ae16182b70bc608bc22c85932cd6084c1068c2aaf170864ab95787a8ce50c496c5783986a3514ab98cb08ef7082c8f54299813e0a6414d83930ef5496e025925aaecb18d42149470aeb704bcb22525b812a1b4c3728295053604bc07f964502fa1262928c0cb018d278ebad91b8812b34e4bc3842500a65e0cbc597812eca16941c882c3058a02cc03d88c5012a0ec491b80d519b6309c16082b718ba010402b8295014e) (q (ReplayFast.packedGroup 6 0x2bba0dbc2c305820adc16281b7051e0d440ab817b113631a42ab873b95ee02a21a8c28f036e1b7c1a897668dbf0a5414d8dd486a3025427b83c10e9e5974468927b06a2320ca378d0289ef33ac1058c2e87830a5c14a838106810d462a5888f2f210a3e04a82c3058a05e4652804f051e04bc8e797672ec2031403d83d3181e160417fc557302506de69f86df0da60254320830f0efe0a5c14a81b7051e0bfc12181c510b90bfe36f86d3061e1dfc1218aee851f32940978d03041630fa0dbc0950c5647940a3c54b2df504f60568d29012a190435f85e3027a051c187918f052e0a545888b0f06220c6458983c1036d051e0bd8d1e827b178c04a80ad028e04f43158d3e828f0a5c14a8adb15a61ef40db814706320c6c5674147852e0a54597832315a104f62f18297052a04f40a38b3f165e2b443d687bd0f6e1efc5a68b4916962d0c39886ef27aa13fcae04147827a178c04a814706a213dc3a787b70f3e1ebc324898513062d645aa88c705fe4f54147984e89ef04f40a38351012a190414b829509ee2c4c1a0823a89ef0e043d6966b04762c9a1a8c5e3109e2144476890127aa13dc5aa87b706a113de3de87bb07822d442ab974686a32d5456f8b8f0f7e5d1c27f8b7e828f0a545988acf0f5a1ef43db87bf167a2ce459d8b330e760d4437584ff05fa537c3ae413d852e0a541b5813d165e0d1c0a38b3b0e6e0bf4426890710b20dcc8f68b390f4a1eec59e8b330aaa506a0a3c3470f6a1e7c3d78b33167a2ce416f837310ae49242aa92c4827b0dac2f1809505ae25fc1a3837310b6215c42c922d11da212c924889f27aa04f43a7879f0f5e19244d089a51722231c17f828f258904f604a80ad05860b0415b82c5052e0a541a08d6f086e13dc44d9747028e26a44d58ae119a204f4a2d44f785f226a44d58ae1171e516c3dd84f7170125fe1b585e3015a0b0c16082b7058a0a5c14a8b1115a22c2c5a58341130235bc44d843712fd26061b582970bc62c2c5a582d7012a19042b58b4313021e945a685552836492c5f649818ad60a5c14a83410dbe0b043e2879b24be10ac121497f852e25fc4c084ff09f250ba585c2d70f3e1ebc5a68b4930122fb256dc297052a2b6c189976895b70a5c14a8acf06222b4237fc2d924490f063de87af16ad06de14b82950f5a1edc3df8b9316962cec5c78b81062e4f5457088e9036e492437f8b0a83bf0c8c0ef40ad9b6e34e405680d518b902b63528d3718ba323cba886a51a2e0adc161822f0dc61b4c14b829530c616b4bc480ad2ec2015461383c119f616448e98b1d166a2d143f087e5015e49344ae8adb0c9a09dc18b874f06d60d0484b43c1aec2304c1e0805530c61b4c15b80c50e5a3004c338c9b16ea2e1c8e984bd2a5930069118cda815b0adc161822f30c61b4c37185ad2f1202741f48c0107262c7405688c505320154a3d8c272a16478cab98d74af13303c6008b5eaea3035c62e546987a2303a647c0d118bb323c65086ab1a523174ba894e9052a0a6c44488cd014e02a401e978898bb0b0c16082b7058a31743558da10d5634a43528d370d4a323cc368c27140200fcab787f1102a619c2a59468b0db345c62c86ab191e61ae64b8d2887bf191c2c083deb0d3029ca37804719e1312616182c1056e0b1462485911841619e66085911935323e6479865819a345ab93c4351029323e6478db78c821a846d0c0951a51323e13686a51a72033c06397270dc61b4c2d68c8f056e0b0c136822f30c608f458e859119b5323e13680c7188a323c6db8d831402233444488fd1b42014c14c5863b00a0b0c16082b7058a31241068c20b0c310e49ff585faf660f3ab43c7f12fd2152c24096870c996176430801d07a64bbc202863d07560eb42398e96b0b70d4c085883eaeaf015c21c87e110e2222495a9757076d611e1c88397082616c42d986af16055fa6023924507412c0e1c884010cd216ca57ccaf915fe13ec5814b7188725fa256bcb71308e13fc27d8ad696e32dc45c084fd15c1611ec238ad8b0b3105c208803ab0af101c20b851ab0ab378c77a82131d81614e023961eab8b10941d849458a4a0d5cae249419282251401d58518c2256cac27c9032589230e4618beab09b10b4331584b8c8208eab9bc3ff2e6d395620384170a29385e70b8ded02b23952c24d08102be0574756584796d614045c0567787fe100c2a4501da03a426a84ec079089e59da80fd01f1d723c040ae8f2aa03f42740ac815f203d36fe2028dbe981b0ffc5bb4bef8e2e1c643e048c391862fba5c5ca870bd6267a5c4cb8917163032c22cb630bce2fbac21c03f21b107ce315897483df07cc0f7436583e202fc1b25841832650b2c1fc8fd307b5064a8b57b1825e5ec2c1dc68704c960e602290d8b06f012446b58358ac2402a564c4d71592408ab89d71328cd60ce11d8546b0634f1c953582f808260b61099824a97b064ca5e5817831a2aea95bc063302e4adac15c43f2a2e5fe424d841525f9156e26f855aa6ab018c21f935483df07bc01d58298aee00eabb7c4872ede526ac10c42909be1dc4a9c851909026082bfdc6a123b547ce8f98252a3a3027c22b91d0acd346840545453880a514a9e5c6ef27aa07969e588ea83bf01044188833103a4884b34400783ca001c0ef5729ae52410cbfd8e28ae535ca4880820b1cfd) (ReplayFast.packedGroup 6 0x281e1c9839107c927be50c89ef0622281aae0ca212b46247aadec4bf097a24ca523ca3d148e56061ca8393099212f44919525147155e61c88025072a00dc0979580aa8f01bcb8a553b849a3cbaa86c0a109ca5d4aa85d1f5111650f2196c037029e0cb40aa4b3b8c6a112c59d54df8a2603f428c547b82065ad407f5469a45250c4a335289895e4a2493b545b80ae4c5a907d27d241e1a42a19c8652ead50be7c280b51f41506666384250759504e1cb9828a80f61145f553ff858e1e4c2ed4e1ba966386c43c51e98516093400091e8a74f0f4c97746f38e621bca90ed21d274d2ec605d965c954b2a9426284c91761211ea9d8846a7e311d424c427b82160d2c41f422984f608a29eac4c5246925b64b688f2a78b14444c953b58dda1c929d3c34906e11fce3f980a8a6ff4e9c06052e3805e007c07f52c5806e009407f529180925262233c467251f18341f2527d8d2207f434b524b884a0eaa45cc6350d3a1a42246c48d092a22e2916c6b50ccd489696c824d088a4f1290dc24d215947e6adf8462a3db332c8e851e3890e4a3a8f0c4e30e7e146a8e3c1ab039d468621c90d89e6f15acade4db7926a1abc6db4dd78aaa436236ac423245e122c2488b6500de0f54026840b082e138c68f92e30daa1b9a6eac6830f89370e1c092be9b6f4c1ca1c4da1911253aa6b7d1a90c56210400891c29a7f1344b7a4d39841a57ba69bc82d280d347e38e871b078d3446afd96149a074f1c3314cf58e9e5972675d3d3095d338e358844707ae476a1d4c42309c2138c74b83a90922102c20a882d0b9615fc0158b7699a320b42458e712909332e270841708161b0a663d3e5303932c602188aa99370004a304c978ec21dac9404c9380864fc2647c2c7057208ba634c42b01613186023877d26fe198a29ec53d2a8d31760f6867711a5316620e83a8989f0c341a04c4989be5722434c86923ea477444595d90a0530fe11a89f8985f10e446b94a9183b0004a194c0189d6053a5c9c09d084e5ea25c8c62b281d2e3e3c08696970f01bc1ed809296ff082cac64b75880611dc1d64b59833e059c99e93b513cd2d5e1f7955896ab11e429d84f096a34f7ca1888fc84530bbc0f88228969b02fc90d495783262e9426e89568287050c3fb4b4b8aba60825a4c2192b192d1621091c69687015c8f14b3f845a2d8a59ec0790bae2dda59dc6a10d2d283e50781e08a0b155c2824b3989a64bac1908502966b160499547f580ae534c3fa91c29667014c9db4b318aae4362597d4132cb92cb6ab9947708be2dc4102820f110e46a405b8353021629a2595c21330192c3e11a8d22961718d435186c695df0174ae9808295bf10741ee83ac95b7056c2ab845d111223340544ad389ae528a567c7572625293e1f79526943f123c08049ab88a61a7c94849a9810a13042f94805809a07bc93742ab85ba201442c82ab024d047608e8f36934b11cc38749a189025e8a446c4a107f60fd42aa888d114614b433894eb28320ed2446c88d29d5261621c84371d4d25be1c292be91a323444b749838b025fa2287c50f09312606286849892df25bc6d0497f85061f2a442c62b088a22124b7cd1704d2316406a8d16923b56ac3f449098bc602d2468c0e11a2d213e50f891c909b16dcb5547e38f221f8a36cc74f24f91b4e68b986501c261ac67a46bd89025aca35cc07508a2582a147c4550abe06ac9384147828e5972044c28f019a02221efcdc314010a3e1478d290d7a0222147c089192e33d404440ad807e5b02044c0ad019e022209ec41d149d02b668b82c3058202b404482b7058a0f7c42780890d720a3c3699579027a471469243df815a022435c828f0da655e409e97751a7e034c42691e107be35c42dd86d887bf18ac1ef484d918e234443f979b24f65efc00080a718ed04f604486b90da655e4147813d05860b04056826b19625dd40568ccb0b762cb41068c9a8da70224369884d0d6a331a426c6d3051e0b0c16080ad01120adc162884d0432015c145884f8d6a375a426c6d301121ad462546d3851e178c05686d3109a213c6278c49182e226e3158647118e23448d4927b2386214600080a6909f086402b828b19265dd44b8484d99963074c338c511017468450046d3851e02b409e82c3058209ac04485e3015a618c40586d30b223444a86828a8da702b432085e30da61b8c2d698632eea2caa405c6410bc61b4c37185ad1996307464d862b10ee47e4658946919551b660568d3f049a1114315867b11aa2334926986918a64efc63746b9815a022435c86d8851f022435c8d36827b04f4044428b849a11149ff413d85860adc06e8228811334a409e80ad05860adc04a86410d7e183c1148d3f01120324068809505160a3c6308c5118de314c27bc0bb277d0a3e04a828b09ee61a43f887e90a96257446c965d06a20a3a27bc09519c6350436f859702ae59a2044c04d297602244b740bb886e18ac463887f2486234440591a9049a475c8e180bb04ea56541a697410a521d0439c890886a310dc3159243235209348eb91c3017609d4aca8731069a5d04294874112110a3e64d93bf195506de2e1856f116e224c2cd413d9a52345c09e80ad012a190435f81b702fa02b404a8641027a345c35f81b72a0e0a3c691984b01290a3e36f80950c82345c09e8297052a090c27b8ae30f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f244dc827d072e0e5419e833b0ee649b4c1088d104da259c048897b19b5274e13e83910726274c1f345ebb0f617ac2f38a8093671c044d949d384fa26d404787af13a527860e289b984fa009401b89b91282278438b80ff0ec617824f0c9b504fa25044e9c50d30cd26e613e83910726613c4da850d2f4526d601b81c704fa250401289810201186e30d971493670e5c1c89886931b0e441c983e507ce024431049778e2e1be4940496b936626d24b3c401004a57940bf80b092cb0e5c1c896be920f0cf48c7450d84fa0e441c9890730fe0b1491b89410f3a5e34286948a928b0e4c1c883e692830e441c9984e920f09f41c88393309e1c6439e85e130191d6e503827c8eb305ecad64747882210243c785428de71efcc34452b849a011c9bd429f951e29f44f8829f135d148e2928a6b0a4625da292c52512d614844b345258a4a14ac5264619849a47e22f4c411081260ec2a145e1872e0e54c4241e58dd60b7c0f28724896b1bac16f921d0e490dc69f091f728d90cb619b918e84ff1d1c91d95c304fe0cb213eca2f06e209f401c87a504fa12d451140399416288c51b8039096b28ccaec8a230726130c50e83d92bdd03d6aec8a22807300e4012802d006e1ebc51a84b506420c7c4a089e101ea247c07e84c5143912d63d78a35096a243c3ed8907113e1cc48ce8a1d17da0b6c16e898d123e1864ad044b5a836251428f852112ca12d4510437186e21ea413e8a23039257621b8c27d144660ec51084bf0392247a13eca2f06e2263490a87bb14661efc3da87ab141628d451b87310bc2183c2f48a5904fa274a2f4c6eb072e0e441ca8907113e570450e8707093247f427986410eb109f61a68731072a0e4ca0d827d0f0917861a6873105be1c7c1ca8393144a5bd4c4088e9116a492462e941b0f0a274c13ec51f0cde12b413e8a210a5625921b8c7bb14660dc42f485e10f6a28d22f0c7bb146628941ca83930f7e1eac4958a0b146e23a413788b52492274ca0d85e10a3e289c256967f0b8517a63da8a350dd61efc3d58a0b146e09bc398834d13a626e42f0865b144e5cf42f489e111fe0c7c9e5964911d234d4924862b0f090dc63dd8a3305c600e4012802d006e622c3da8a350f7e1eac5058a3706e22504c44850f87220e54383850e86e30d3439886eb072e0e44190837110b62164476889f0e4a1bcc3ad85e3143a19048fe588b8f7628cc512988b311a260451a588d85c600e4012802d006e1efc3d5892b141628dc479980b069a1f6c4f0837101fa0c844a0588b8f7628ccc44ca1d2b8312e426395c0b10f196430685aa8c130e5c1c98608b10b0a5438286e6b107620c52357a3b07661144914a09869a0d1c50455a3924a291cad197a2b107299c25b8a56af47130cbd158818dda1794392498187220e544c0587f8e065d1a4f6c9ed03b629d2c3eca8b0cee29fac3dca750bd229b2c3cc39707220e4c30085d90d560f92c3bca5f097a294ac3ac39107261abc35a83e49e6f568c25e8f3714a203ec0ed89e489eb13d44225873a1f243a42dd90fcb0e3164c2cb910cb0df269c2f28996b0db0e441ca870b093160a6209840127e6198a4f7ca8913d60c7c50a49dd93ba27bab9ec397072260a24efc397072a0a54b9e49dd93ba277ac35c7170e321f0a9dad71b14a928f65438a7f0bca29c251cd087049a3dba304c1f50c12177217cc31f05f124ce51984c1144124a615e82cd045d24965238925098e1314533492592523cdc4994923947224949da8922947328e49da84bf147928e652684c5147161a63de87ad30cf60eca45d867291629342648a56b0cf24a449984bd124960ee208839508120e4c25692770236152225ac3950726046c25a548b898212fc53353b5897612dc4944a8d8e1216c252cc67729150bf639b8347062a0bf2374ca8d276a29e22d9c39707221ba437886eb0b6629d2291c52314b1277618f831513b95bde16296f6ab030d9cc1d4f3789865602624c1831e6d25be356896e969b1574624427f84fe2d32c1ac44930695fee023839eac57112cbfd528d883e4a321b2c04f2c5509f613e8364a8771094a1d453d88f214f259ec44f167935064688d40817300fc05c541188b250424b9c03f12e55cfe833973eaff310fcbfc53e788064f9ab81c6a52e055bde15e96f6a79f10149e757a188465e8291cc55d24716196022959089b7110426d53ef87164fbac27c08f07cd5c6e260892e92f75c6c4bd47d98fb2049a90ac3970726289c90a898cb09711a41f258458e060e441ca8498aea30e541c99750b0531c242d95821872e0e4437d85b286bb0d6c1ae5767872e0e4cbb34b8b971629c2c0ec391205917861cb83930d0a1782c06c025006e0412c04d77908c95e8e25c8a4c93031c0c4c0579b8182486e7b5921b21055e260e481c501fd5dd604a8d74aed306f406057678d061762bb0c09104595d4629c84acad6b5ad454357478e321cf4940571587220e4c04883e89ae70e441c98d730b76363ab7dc39707221bec2d856f5944a179451956b58bd2267ab59c9cd138217a44bd566b872242a2b29c99f03b627aab05c2810c4157ee51995ef897a2882aecc91f099228ca196c4110659574e26b968093eb48cc93949df93be0c644fa49b3936e0c444d9525d8e360b2c167871924b95726b29855894334eac98485e726f9) (q (ReplayFast.packedGroup 6 0x3d4142908281eb1cc44e689b712221d6c07a4287807216dc2f589d3145e186c23580d307220a1c3d68a330d4a295c841836b01a60e445339137147a222444788cd12ba51bc13a82770416291a533c36b01a60e4433b827512ba296644794672145295e18789d106620a7a523c0d307223c4473280c3243528f606983910726519c22f8433225928ce06987ad050e0dac01c846b0c82104c1c88409072644a435f913321c61a6c21982452b2e117a517c9db14470e043e549dd8dfe27aa4edc03908d226324e9c0d3303926e64d7826f143517ae2db8039147a17ac30d986e8cd7034c209840107221904916866b0cce5dd434f86af192e35cc6c249b581a60e44690493381a61dcc1c88d651ace325a48fd8750071240e2f1939091a3034cb35475b8dd60b7c39288eb113e0e1c0f2875d09a650a23a1c26f142d02ee31580bb0c8d03d63758902807300e42b28a2f08220e54204839301ea17a21a7c4331ca6540a07ac7a501ea5494a994039945e0d3c24d80390f76072c499891e80730d3c24d8a2f144657ec3de87a500710d3e1c983952cf90cee06983910d761ab48a342d181a60e4487186a521cd09f60648fa4843b61f44ed41898ec64a0206fd71b150d034e06980df012209f206fc9d301a61d0c168833b04fa1f2c1a7861d1465034e3ad8393072a034ca9289b50e86298c52184b714a9034e19d82d10e861d6c3e3827d043a037c06981890e4e100420989b90cc661ac1ca8393148e0f8c4ee8d0f11a1291e19d82d10e861d6c3e380df01a606243938401082626e4331986b072a0e4c6de89dda5021e3c2568923072e0b4419d80d303121c9c1ca87430eb61f1c8cc80df0802104c4dc866330d610441c8803308121264a6f876913ba427a3adc0d303121c9c1c883950eb627fe2b584988eb71d6c3a1892f0e86290c25d89fe946b1e3c93b82c5250127fe168854f01be100420989b90e86198c1ca8393090e27fc25685610aba09f44a2925122b245ac7e0983d287927fe3a18a5481bf1d0c1ca839301be54944da8a4304fa281c52a84b714c526d606982d103121c9c208840107220e5424c80f70a321d6e503827c81bf1d0c16883950726034c19d818901be49dc393986b058a4a04256878f0aca1f1a06fc21d0eb6037c0f5818901a61d0c4da8a7e8eb71d0c19d8a1481bf087406981890e4e1d0c3ad80de843b1d0c4cf40df8e8626e449782d101a6062420084130cc6102410e826d01be295425f827d14c6181423487a70d22031c133421d8e8626e453880d30bc6165c10e49b58c0a09f23adc397072a0d341a38a8b233227fa0c4c74305a20cec52387c281bf1d0c13789da81a709f4200841313720b443a18663067610441cb8391072a00cc3ad9377146a11a406980df2b661f1c51984810dfa466424c8519031248d44da4a338e861d6c51a95b30066104c2088401072209f49bb808f3019186e235861a8e871d0c519861704f91d0e3a1875a94670e441c9827d08d60f9413e846b1466071c2b5839104fa0e4cabc83e6946728cc4f04a4d80862dc2481c2df0e4a240ca0d4a3788be3074a4c4a3384fa11ac4a084810d5e1aec30d8391004a0e5401b839307ce28cc24c986d15864e140ab88f713720cec0b380d102f60c2c4da4a3385a20cec519856b0f8928ce168841108021eac6d149b9946626e4306827c937328cc51b89b9148f0b4419d827d0f962a1c5039751276928de51982d1067626e43e14a3585a20cec13e84690f95277619d82d113b928ce168833b07220e4cb7d827d1466612c3e54a3384fa0e44c3a85ae943b009401b8a1d01fd289e209839706622c0a19dc2d1039a0cec0128037143a5e22512c283066a463a510c395072615042564a1d88221004505c0fd0a3261b2503c469128127c62098401050e0a0c33449d384fa11a44a2433b804a00dc0e481c502010b4619d82d104fa11a44e9870313c30e541c995a3148e249453384b72a4a295a4e9c33b05a209f4234846b082200941ca8409006e0e4c4e987c920ce1cf4ba385e1058a49dc4f883e329162784090810701ae033c0dc84810a8a48d41c98c1718a231dc64480431c3527c61ca8393058a49dc209841108020e440199377011e522a4f0d48b01ee568cc4149d386760b4413e84690f4660ec0e4948a85a31ecc3ce82d08e8711ac13e42d18e861be438b82d10676104c2008397072a10243d887af24da11bc15b82c105862344136866d0e5a181434880d7019e09ac11e89b08e871ec420487af0f3a1044c1d85430e86274c84d8a631516148452a49d3867a254450a831313fd259e509831313f91d0e37c833b08021ec420487af08de19b416885ab0e860cf4ad682d1120e259a4dcc61104f926d611f897b12d63b0a3a1c0e106750b4619d82d108d209f2168c2d10e7a1c642f08771192e6114012803725825912168c7610ed60b444bb82b70e5a1d84168897711a209b419d840108121ad4237877308261844916850d81ae08e2168c33b08121ad43b88411072a1f24c1d98450a86143464b82d103922b92286c391004a07148e7433b936a143413e8945011e0cec3b897a28b570e5c1c886110b550cee4da850d13c2274c3e4833d04fa2514048833b13722594ad6874312cf25ac4bd902a8e8702bc120433d852e1d0c4bb433b93c226d44e990670a1a) (ReplayFast.packedGroup 6 0xbf616881470802104c0e1866305be60a417387c3072e1c241ca91990f96071c49f893b062a2562168c14703860b7cc1482eb0822009401b815705a2040216fc147038600e4012803706620cdc3e58a070202051c20882d1926a61b2016c1c3005a255449f81e512b10a1e20084130cc61c2415f986b144e60a20e1c147052a0a7c3b98c97057e572a0a3c29f0386051c1438771123e0ac464b81c520cd0ac61c882b0828f00e401280371302051a0e1c28702ae00e4069839107260b44057829f0506070c23586af226644a4a2a8f0c83870a1c16881c3053d0b6e1f58038838700e4012803705b6041450381c30f950b6e20084130cc6143c05787cb13e20cd411c42d1853e00e420984010722009401b83930cd619a436b860d07d2023cc23870702090a7e0698391005a42aa143c02d04f90a0e2f585b700720a0c30d865b2d650a0e2f1803912065ad4140976084fb00e40698391004a00dc08380ff1282281c235827d1b0e36240c481c90f9509f6208840107220e5413e84990ee2146213ec41308021c0c383866283bf0e441c983e5007100b601c8391072600b40ef846b251d077e0168641150e2724b9e89eb03be5ad44b286ff151227ac18789ef06460a0c8c7895083bf00e41c886150b5d051e503810481eb251401c402d81ea17ac2db803901a600b44e48a8714e21bb42b781470b36224c475892b133e2634140850c828f0a1c0168a89139203d42f586410b6e034c20884010722051c1368243015e077c310911313b61d5c28c913a83bf00b414389c901ea19040a3826d048602bc4a88a890b6e00e4069841108020e44101809113b61f2c531851906d613fc8888e5d03be09da0a3c287005a2a244e480f50bd619042db80d3082210041c88147053e188484091910eae254486f83210a32073450a41479392034c1c890e313b625fa016c391007211ac1c983e701a60bf435282df01ea17ac1c8802d21021d6c1688a3d028e221c3ab886f21be034c1c9839121b600e404780c90ad63deca8c948a805b00e404782fd01a61a9416f846b050e03d432083910726044413e862b0de600b416d836d0cfa1e043e2833b028e0d1c06889751e0d0db606983910726236c46c87ff111e519c891922901923e6a19dc7570726190401c846b0222023c064833b06420d1c3f980d3072203442b58f08868f034c1c8856b225d0cee06983910726285c48d941104ea13048918f9b2f7220ba16dc0d305fa1a9401c827d01ea11ac1c88d63212e28f40a3888f110e257446c835101923e2a016c0390c360a1c33b89b90f5609140698391005a10243e2948b14425e6a13ec039011e0bf406986a50c3611ac1c89137147a221c8d4827d0de60b6a13ec3910726034c89691ad04f90bf616f80390c3611ac07a85eb0c8216dc0698391072644a48718a3322660fa435f81110cde117c16d8887235246b40648fa085bf17ac069829f2cd50a1e2f5874f050e09b416f875b028e0cea16fc3910bd6034c143829f1b0616dc54389c913b60a0c3e4987f2b450a7e2db86bb2c162722143c0f50bd616dc06984130722102417e829f1aca444c88a86a50d221e443d0974721360a1c531876d212e154c888429f85fa03d432085b70072034c209839108120d1c235846914e20a7c3d186911b160a1a14fca87053e272450a87c905be1cf4c4085e111d227ac45a831d0ab225448c8899e868f0bf43a780f50bd619042db803907260d1c1c3861b0f3e1edc16882db0222504422f836f06da2224447924d12ba192432682730c5e156445a88bb11d2242cc408785151d0e1e2db898d00710d1e0698413072210248998d77226e1a94348878d0f4648ec2f0976b14290bf63a782fd028e244217ec0f50c8208ec4e4428780720a7c234818913c1079e01f8aee83130e441ca87030312126207ac5eb01ea079c14342b1af1a278214fc0d308260e4420494d91b1d0a1e1878a8713920ce44ee41e781a61dd401c8411072e0e441c383950812022423587b524da36146bb87891af21a946c08d8f0aa6134c489942881eb0c3c2f585b7007228bc30d828701ea0cec16882db068e10f42f5833b0072186c32082df053e23a447588b51096492444f82fd132e26b44be88d303ce0ac4ac08bf1135d0bf60f585590b82171448a8a7913ae26fc36086c50c5a1d7432388c72b8e1e0c17e8a7d04fe27ea1a3c5b70bd6274c51780f506760b4414380390c360c3c53a89a7142e27342ac820913da22f419487db14060d1c1b942db8bd60b6c3a189a685b70b6c21eca112b92261a16dc1ed04de0b7c4cb988111e2234a07ac287007216dc2f58a2f0c360c3c07a824505b627344db89cf136212d216dc66f007211ac069839107260a1416d921b01860f9a16dc285292503d601c85b7145e11ac21e862b01ea1e0416d867c887b034c1c88393086e10f489142db81a60e4446c8a58853f1ba42d9872481eb0a1c01c85b70bd628bc30d830f0f8a03d44e889af053e286c5478a7d05b60ca4504896d125503d62a782870b6e17ac4e98a2f0e6203d4488c0d3072200e423590a281eb09b42a7866f061e190451e8889111e221c926895d2352597413980f5041608f40698391072638d485080c324523daa398c7310eb700e423580d3072244cc35d90dc8e6319bc18780d3072228f4444924d2cba))) (q (ReplayFast.packedGroup 6 0xc3c1858ae286470ce4ae542fd8ee210a44dd94ad082a2cd217cd2e7242d0b8e0c9844302b64e8a16fc7071b8d0b6e98a85cb24d50b4687080c71f050b1e8a5855122990b065ea8bd1097a2f3a0bbd443065605da154c8ed106a62041549488856318ac912429f89564fea143c17309ca03ac9eb8f630856498a13fc4292bee3e4a13ec2e927e509e6245851483ff00940fc81ff007509ae0128367104d09061638b3d0f3508762c8971111f90806219951e83bf1544250852c83b70e2c269918283873a341068e2e831301b410041479baa1f2a07bcc5f00732d44c1f94f9022600e207ac35523e5037e3f4946e81a7111c20e83d1079253f41e3403986a629a201bd805220e00ce10c8213208900b616b82f8804b00b4012803907220e4c23483e50e4e0e544ff8033005a00943dd8039140e24bc25d8a42806700941c98395006615942564033805a00943dd8a54804b00dc01680390066184430b872701be03d4069802514aa298c25f84b7125e03ec52140d3806e034c1c88393052a35c46be8cf10942051a07ac0df005a1c5c3a389b52501037e0168717072a0e4c2568a35307500ce01c8413082210041c8803307260f9406e9376806f00b401c83910726024430e83ea804b00b438b80d307220e4c39392810e8e0094826905309422952012c02d0e2e1c9c01280390c22100420980df0cc610441c883950066102401b897b028e03dc24c80f501fe061c3b48240828f279452881db132103deb298a5d096e28fa07ac0df082210041c88395093203dc28c40df805a00e40698413072210243ce87b30f5e1ec437c80df0bd260ec33680f50c0a1a440a3829505820b0c6c58d7d043a33c4291897b017e09e41354147805a034c3d8879d307617a419e87af0e2e10441cb8391072a00dc4bb926d03121d8c49181b90a46055489c9003213605740e0895081eb00b43d8879d30761be438b80f50e5a248c15b818881eb00e4209841108020e44019808f26ed037e01686f9067a1c5c01c85ab0ec224cc32f85e112d500b601c841308020e441c980df028e00b407a84690386198c2fd83e4838700b406f839707261a7c35785d881eb00b40a380f501be1f2c3e286af2ecd00b60a380f501be00e401698750f9500b606f803930ea00b401c8a07125a2a0407a81470f865d442608a52828f03d406f802d1266051c50981c3052a0a5c4f4831113f9070e01681470386297c06f80d30ed610441c88409192e5d1c38e8789150a294c2908d80838700b40a38a8101be034c3208039072211a44c097751482325c38e84b914a5051e06f80d30ee2190401c83910e36325cbba8469056103d606f80f50f721dc40a3871b0385051e07a87a3005a2a1406f87710f72051c0e1c2b1192d051e06984110722102438e87891b0206f429240f581ea037c3d681df0c82071413e40f581be00e41c8839301ea051c503808f0f821abc1f4414781be070c0ef86af028d077e1738413080219a419898288387037c2098401004a00dcc0681470d5e198c3e0850f01fd051e0ef80f5807211ac23487c081bf00e406f987901a60e4406f803908d600b41c989c1050a03d486d90dd08664e6c22f8e45110e21bc28e83b91ef6000406194091dd503d606f80f50f7e0724c3440f5805a2a0407a8a830dd6037c4e082850072186c4cc846b142609bc4ec81470f5609fc3438a5f13fa1afc18a87370bc6183447f8a6d11d6602c44f89e90eba13fc196894e828f00b45098a83150200e430d899905c60e441c98a850f8a0d340a3832106e6216c23388ed125629b20a3c1c7129d03d606f802d13820a1454080390c36266417189b30f3e1edc5368a85125623cc3ed80f5120e253a07aca13069a2fb41bb896704de0cbc4ec40df939200e41cb839101be11a407a83e3011e051c8fe8924828f037c07a803907c602440698391171642a207ac39301ea0e4416d40f58072070c304871b01ea037c23480d3072217ec1438d41028e27840c4903d0f96594c5128a75132e297479b8a1c850f038406f41c38072037c234802d03862a0207ac0df005a03d4540803908d2070e52f8395072661dc2649525125903d607a80df04da00e4234871b13c200e406f846901a60e4406b8c6f047e062451140f5814609b411e40df80720e441c983e701ea034c1c88393038602bc1438f050866547407a81c3015e0e4c069839100720a1c7828433011e00b406f428782ae00e404780d307220e4c05487e9119a21bc4449467050e44b423280d307220e4c2aa8557224e44940e2964a850f00b421983b52b7a11720e1c039011e070c96240f5838600e4012803701ea023c07f83910726034c01682871e0e03d4891815701521fa4437851d1f36032c11e428781a203d20e1c03901a60e441c981c31aee0f9c0a3856b038e55e20e1d73d00720e441c9898d07ce1c6c06880d307220e4c0e18f05028e0a1c21a8565224d0a1e2a780d307220e4c141d0d9008a41320e1c4330072023c01681470a9e1174443886f01bf037c1da4147852a104420089e10312282a016c29f0386051c01c841308020e5c1c8802d0cd619a43068a8c805b0a0c01686af11a100b601c81c301a6051c16f982905ce1f2c23484010826198c14389df0f861e341c9878f101a153c397828307220b4417e9097209600b405798391df5) (q (ReplayFast.packedGroup 6 0x23f4c1f888f11161f5491080d1122e38ec2c087bc8823151c32d83ed16c50b66468802d81a200b210dc75b1ff500b606a882908220ab40cc8459076600b416c8e1f207a3384213821b122d0b6603183b311fa60fc100888f110e222c2db87d5235248849ef818d08b205e416c8427122e160470e87bd84320e561ca808485b308b41f48e230b5e501c10c8b61010a1eec3de9582805b05e40cc822d105210cc016845f111648849cc8e30805b20a420882ad033211641d988fd041a60fca7c92231112223c44387150496091c40e895d0faa46a49ef811311da109c48b85470b02001c2fa8277051a1bbc16c880110760a84016830f063a4824bc748ed87d2398c474c5af29e520a606a819908664234414845f110e46a491490d49053066421997a508be10cc1c58889110e46a443791ad0a3a09142db90cd287e5e744148fea88230ab40cc841101a2035447448eb998e245a474c8e900c651843208095085a027422c83b311d640f46739049122e331cbd2904491d723a49118e3091d310b40278459076609b447e822d1112223c40e895d02f227e4474902d1c3a245c10c865b07da2cfa474c459041a488c0c2842d009e27e471a8e33122e09dc2c0865b000e0c7456e44118332034406a9037211a104486a8b7f1c7d104633780991c7e10442868463219923460cc90c6855b034415643e388a60f8a156c19911a2431c1568e3a91a323f4444886511a254241568e1c91a359bc71f468f88c6221c43784330d1d22d694e917c8e4f114c39385c927b5066606880d503310e6e2ab8487073522760628f6a8333066444e88b511a238c4af480990cde178c208902891a310cc22f8887235221bc9ef851d031a16dc46895d52f4a4b5c71e48d1a7be0634bd292d7206923163ab96e523c922d671d88b52111208e2298822916b5754819489d818a37ec062889d1ecd224e274841a8333066444980d11c85227ea3c8f529127066406880c501aa224a44ed5d51ea506662f180d50331224e71894691bf5212e2ab8e3a833303140cc884b1ece40a48448d191a2a07b4af4484babaa5e1c7a941999a7a212c82491051f120664af4484ba07610cc8de92211116212caf490ca909752a47e1483596fe3daa1c3c043273655c41058386905718d434e911e905318a404d4827808655ca411c4e90c7a106a347c68f29350e1e02184332ae207ac1c346f38f021a4a1c9c457085218d434e833b0cda53641c993070de5205e9578df484ff09fc75548059ec63af21c8c09d07211f36444924d0f7f18a40c38493254e4e546df47b988a6137c3c4842b013a17ac31e8187091a514a3dac63526511ece0638f76882718d434e841308ae53623d8d417254d1eae219929111fa4acc443479f830e124cbd0479b886601244554785997e4d941f64783ad4e414a3b4d52d2a951d760c696248eb703ac60091088e8f123cb1b8e968e874a0cb2f463f8c7e106a39fc7130e2a0ed22f4c0eb279a17a239ecc13240e4b22010c02127e904fe445922100ba010c9af8889110e2194437839f027e0ee2393c4530c121c9a398c0c31ed51cbe2e497828e4f114ca6c91c908351c962bd803a85d70d9495c82eb2b95026e04d94048dff3bc476591bf1bd91bce3be866289eb13d432246ed88662cc2375c18d048a4b4a374c60909e114de29b853f0f911b5e2ab98388d8b0934bbc845e804b00948f046c3804a34da360c02510091a2e0128826823b009408e41ef804a07ba336c02523a10f1601283c48cd700948e04669804a5d9230ec0250d85186e012868a8c2f00944624609804a1cfa2f5c02528e117a601293ac8bc300949b8441b804a106a01dc0250075095e1b9882b04ad176611c86668727009434e842923a2332c1c945c58866590a2d9cbfb265d16ae24885a71825163e47e85912d1d15c626e97bc87f300641fc882303c1157691d86928ab346a444395e88a4b155c95195e88a4746a49974521a3f6221a286c6350a19143e2c7968f08bd143634f97f8863f1644106831e89734f1c48b44b59342193224cc74b061511ae26985530a0d119e0248d38887b121c2ab94a28827009431a842d23a21a74665932a8813017426f88550aba102497e4411808201741c5888705220666443819910de1c4cafc4409831a126c05b92332939100638d96f087cb50cc8ec433b8c6a1acc22b974d29b2172419d42e5890250ccaa742558a2a514c7ca8be7105907b604c804108660e2c4448887235221bc8d693df2bf25274ab8824f0ce60944089820f108a296c12a41998132010402e843307162224443888b235221bc91091ad27be57e4a4e808303da0d4c089820f10061fac40b88bd0b8215c442294b109ae066212ac80309ae5fb210dc581299a2d441a9939b0b7a0174a3088fd1116488444787d50e2600e412a821b1052021417285f487c71e44907439789be51421cac4c10be90e4e11c9458872332fc2498187254e606cbd043879156526437b859886ef00fc598436d886a60921a6d42308c50d1e0af8cbc867b5b7444e433b804a18d422b809f085247b499f43378eae192448696a4866b155caf49445110e222c09281232352488405b91b901060d4c1028a688663015c21c804116590c7e3268007063e09da197c76126590cb601280eb2ea90a4e0b389e685230a4414987cc8657) (ReplayFast.packedGroup 6 0xee22cdc0450dd90ee68169037043e1bcc81d83b928ce221c8d49229281638749c680c91ec90ee6a338887235248a4437888f11b22224926809708660e2ca05862b102a58bc9dc965d2486000439a86f1176e0ee424f85bf0b3622bc3ee8c990192307a40bc7572ec625d210fc951043e23fc379802d102e2554446892d1be22344016892a925b00b402e892d16fe5a9c24d8ea3021e3cc2446c02d12b251a44464959805a01744968b7f2d4e126cb4a8e9292ab108c01695d528ce222492693b90b021f8ca5d8ee2902f00b479c95d5102d087e10f8951805a3b6210fc8ff0de600b410f8ede911b596c4a747a5911a1e924a7cddb271a3a9210fc4330aae11744459221237a221c8d4802d043e3ce46f8922911a30324751421f8866155c22e888b244246f444391a9005a087c914965b1d251e96219855708ba221c1c596652d4d087e2ab802d1bea0f8410f82c181923a9a10fc02d1bea10cc22e888710de46a403197a523724f7ca8b8f35031a126c2b2837917ca1e943d68aaf0582023410f8b5c90a350fc75446f391a23ba446886f3205a3ba481b8851255e502c70e485181922144219940b1c5238ac4a2cadb287e383a428c4332d4e000440a46f391a21bcc219885112835c747ac485191a21bcc219885112825c74957903692833ba4a058df890a33ba442849138866375a428c4331ebe155c22e8889119a21447b08adb2c59214642896a691a31bcc01689131d3223440648de6922700b44898e951dea03246f1805d12823bc4b5382371de5250602e802d086652a4b5388871de621bcaa685b720e924fe32080950725244e49780c9122623fa49dc76b0cc5244e016891292675e7cadb492f805a3a4a496c433237a4c14a4e492589365f0a379c6f3206e3ba4492492baf4a08dc798483b805a3b8a379c6f3124a20ec9578906924b1bccbd28923069f137c229855f069d248e0168ee0923f114c03191a910de46e49ef8245031a1a549688db09237116407149158efa08e2489d5d51bc123fe0168ebe8de723fc3798ee920652446a1f8fd291ff1bcc47f88ed206d242e31a89aa91ff1bcc41d88ff120f3ba481648ff87c24e3435288fe92074b8468548ff805a23ce11e8bac8de700b44798ede877b21c445083bc8dd7018c8d4886f23721bac9ef43bd877a14b42db86f291e700b4771883b0866117c443886f253a14742db91a927be063401688f325ae3c2a479c43308be221c43785572a2e14742db806328ee09141f086a50d262f943d381cb2f8d23c6466946f1c3923b6af6946e91a300b476295d51dd520ee22c802d105302cc07147e3805a37823dfc7630a311ef696d91bc87370fec1cd47b989a6154c94d84628f631e3c74b4783818a3d4a3adcd5d1abe0cc48244731a5625d6a2d9cf552b3a3e22290c04316550b9641187e285b305fcba241998a42118a0c5c0630b6500b6016818b02ef3d8c07584e5030e10ac02781b9037e03fc28c817727ad062e0c582d900ba066406a80c505ca1d6c39896a71f051cc60cc818b05ca1d6cbd287308eb71b4c01680d5030e10ac2af925f046e1ee43a7941521cd1cc61728199005a03540c582d921c241146a88d4f0f620cc2172c199018a03547b397a505b200b406a81992116010c172418b85b206640c5802d01aa03147fd8f870e62439411b875a8e6300b40628199031603547c387310eb75ff488447318086031406a8f8705cb0b94bad42d981a203547188199805a10cc0cc82d91ec6063422f8887235221bc9ef87312f5e0314a1f94b31f3d1cc601682d91ec60634219845f110e46a49ef97af03321cc4016819905b25ebc71a42d985b257543ad8199005a03147ac82372e3e3d823adc2d900ba0664016843308b20ecc3c195d511fa51dc4448887049a49348d4886f27be52740c6849b00fa061c3de8cbf09264a9c3df83ed25fe16042d5859f0c1a19343a796572e6e1d6c41647bd9faa42b45d28db120a51e0e01681990316348c855849304da0e568cd823a85b30b6406880c51bf50b66219845f110e21bca8b849b23524f7c0c6806328ee09340cc802d01a20b64708932f1c790b6611b8db11cc90666b3a80d11c3a10ccbf380d128f239040c5c02d030e013c3208c3f012a066416c818b19ce0e4481e418b805a190404a839503320b643d5818b0f06061c0278c3f1a4611641d991bb21064fb43cf83910cb6536c6b047ab830e013c61f90e31ab20e420c5c02d030e013c61f8641012a420c0c3804f031632fc24992a70722023c08182bf27e51e0e0c3804f187e30b41c88e448eb7536468942d983320e540168187009e062c1438c3f1a4610ac22c83b301a2031411683ed197e38d4c028b630cba497c16c4395805a061c0278c3f26ca0664841802d030e013c0c58c3f050e4d941d980d1018a066471a805d08b210ac1f38d23072a099c90d90ad106a2ef43c1865d24bd0e5604e866905b33dac7f297fd214d0666b3a8198855b1dc45f78db68333013c0168187018a03440c58287187e02746fd8e1d1c623844a348e430cd238f43d58193304500b606a802d033203147b3419983320ab401682d9113a031406883b308b2109c48b858111fa222c910888710de223c3ea84331bf608641ca949c85b300b40cc80c51ee900b606a802d21120ab401682d9214a109c0cc84590766)))) (q (q (ReplayFast.packedGroup 6 0x155c22e888710de223c3ea82010bc600b41d982c11d4e3a5475085bb270608342f984c10aca094c118812f153d0b06064821c851b087407b8201005a1e94bd282c0843b044c07b84330aae1174443886f043a00e432080950402178c01684590766306c6f38425051a0c7c6fa86350d460d3c6f784532b56376c04f88ea869f0804016843309425e941da974f1bb50c7e08984330aae1174443886f040200b4ac380cd1bb50a3601c811301ee155c0168201076611642f183ed1bc608b41068b5d16c61a7c100802d1bea1e942b28dee84af115c13982450eba464a129cbe301222dea07bc0f704021f8a10ed50b2a1103de0328201005a3b7c089963f01ed08461008922819710a43b887b50ad6032a07bc201005a3b6403196a7040200b411b8ee081eb561c77340cb8b5216841d2954880cf032474a40658192080449740398aba032c1008113005a23f42c8888f110e1f54437821100ca09b4033803880cb044c47e888f0faa164410880cb110e21bc100802d00ca03d4c1f851d0e2a16f407b88fd110e21bc28e85b9307e127c38a806328ee2d441a9888f0faa1644108895d11122074926820d063e17d42c78277000e1c843a88373051a1b2207ac11311fa223c3ea859104220804016811300ca3b5447e8889249a223c4ae881d041a0c7c10e827304ee16f41a4825680cf23f4443886f111e2364444924d086616ecac3862b28c2149cb7997bf0cf2019c3a883550f0e2afc12940658402044c016970518be318c03240cb840200b407a854d1be63cb4100802d01963a9435b8f3b005a080403196a7069e3cca35bc02d0402032c752806328c2044a2a6c1130a9a044c2c888fd111e1f54108888710de09b4100802d00731adcc1f851d0e2a16f462b80388d6f08040168de1040200b43cd421184221c8c2fa454d91fa222492685912771149e47e888710de223c46c84330b7618aca3093830cf2149cba040f5840200b42a68ed480cb164447e888710de223c3ea88d9086616ecac3862b28c25a74bdf867900ce019410880f48abb08040168ee48a9b08040168ee50226083447e85910b1e2224447924d103a25743ea831f0c8e001c13b85f50c5e1bbc16b86b68403502c100415581d646a443795ab235a4f7c28e840b048a06342db81710aba0552100c1130fba4adc031883b11fa53e4c1f8201110e091424d85b723524f7c0c697a511a622bcbce8453082a1e442a648d39dd210cc4698adb287e3f7a469cee9022610cc83c8c9b102920ee3ee883b2f4a044c95b8ee911a641cc286906c91a7044c47e888723524f7c0c6983f09365e9495b8ee9207636c4457483b9dd240cc21981131dd21f7495b97a511fa221c8d493df107660fc24d88af031a36c2457cee9206920ee83f90792d7608dc82b47dd9dd23d4c0648e1c8f1b122c9e3878d0f821f1c1c1872c8d6703347b8468f9faa50fc82944098b521684bd343e58b025fea10fc15f0fe507b692d8e408287344428d4113843e044c41d413f82864f7a089c113043e23fa089c68f043e044c3ee81ed07ca1acc1cc807d086611641d983e7027e23f21f2c041005a10cc204890707ca58f2204c8af005a10cc48383e508123cea457c041005a10ccb0b967308ba033475294252eae544c43295de83db07b4489868f022609b445741ed92261f74347821f122a0264020805d005a10cc1c588d3110e0a4476f8c5b03d9245601682371db1244e089821f120f033449748d3a9523b7a1f2c04107c922be04c804100ba0e2c9cd88fd0e26221c14883308fbb1a3c10f802d2e3e3b823cdc0cb1d25047e09a811e8d1f087c34787e2843f087c6ce8112843f3ba4483821f28161e6a292c4d70a491e6e08997a50f361f7406d8433128a38a23eec0db1c551e6e81b97a5046e4abc71546ff8926466a379c4e518911a3e06d8112843f044c066821e8b8b08dc744421f8226502caad4113805a087c08986f31d821bfc34785c51de11a3e0168e95005a3b04347842908660ecc47e9291110e120443795171f22530a37fc21f02261bcc01688fd019259cc6f1468f805a58d477b45c18b024aea2c5d49b1f01044e08986f311fd0e1e645836f82fa36da192c39710aa05f4b6d81a724ed044e457821f009251e4379802d08660e1c47e888b2442044c192949b0dfd0c960168df31be237d422c893f01c50826a4d8f2e8227044c10f88fd110e21bc8d488af0de600b4192851d0b6e3b8c9ef818d005a3b9c96b8208864b044c10f86f3086601244694209805a3b843478ede8227087c47e888710de46a4447895d08660124a4c84810f36162c2c088af28f21bcc016838b0fba026403191ad27be1474a8b8291048e092c38985c1022622f43f5820904ee0dbc489832523361a7c7814913a336427a3eec21f115e1bcc0168ee301921e6c2c08459005a51e43ee84291d4e18d434e9319122a198a457c02d0de657544578de091a700b406488d1a9363a7a457c6f3019251a4497488d8d5e0c923eec0c71d491bcebf9821e8bb352dc0c683788b3718d42ec421f805a087c76a821f0de622343ee91050b364122446c21f2e6240a23eec7dd043e2234774823720892236446821f115e5c7c70f48af808a244a446c7dd043e4abc84647dd843e420a39ac0c91f451bb626f817d12690ee62e088d30c5a191a10fc21f1dd2) (q (ReplayFast.packedGroup 6 0x559c20447858b020a322f8c0c900d1102611c951481cf0134097817d2db6124c95384ad081101a607381df085200b40348e49076618d4820822d0b1e23fc3ef886f07da52cc4c4878481cf00b40348e49007e345c05185f121ba238c48297df28de0e4c91a87ed1efe48840734905805a01a482048e380d200b42f890dd1c9213ecbef880f2966056c47145f1a6ca17c23c2c5eb21ed17c634e86352ee61d3c01680691c9200fc02e84fb014e1fa43f687ef10de48848ee94b3010243dca1f8ff50777056c564406980d200b42f893371c7101a60168e3900d213ec214802d076618d42f8839907ce0eec02e822d206e163c4c484b10bd61f7c99d906487770174320866f0bc60eea2f8c06909f60ecc3c285f080d32414051802d28de1fb491091f52ef601a49668e5a80d313cc034869d0c6a5dccbbe943a920b00b481848cf919e4ab2475c19f0525238e87b88d3a87e3fd2415c1df09f603249c6869d0c6a00b485192cd120a218c0ad886f1ede4a740aa882b20291bde075816726e916660d688e28777544499a906f246a1fa43f682070dee21bc91085990776544a467c609289113fe06480d11d3913f6b54932e83bf00b485d806980d200b41d984ff00c613f436981df11a6233c48386a3117e244c02288eb008a018c016891505c63fa248ace750f424052489ce271fb2419401f82e2920f39242c796991fe923fe01690f927323922467c02d11fe42fc3518635005a05543f487df119e280471348ff8766109448b86d3087e00b46a58e490b1e4f2401f93ab27762e8247ec045296a3fa2457c1550fd11f8e01690bc83bf01a427e86d309fe00b41d987e303be1a8c45788bf217e10fc01680d51d6637ac764982f1e41233e9cc8e38917f109448b85a100a618d422994d9241e1e5ca2483ed249522be01688cf0d4618d401680d51bd63b249cc81550fbd077e1d984fd0fc6109448b80690da613fc21f802d1a96077c724858f208202740208ba1198e063487b81931fea4f2496a47e381b603440ef47a184265a6227ec4ff016600b41d987e3117e234c1f488af005a428c01684fd212e057c50c937d0b26389a27ec0470d4600b40bd8af509fa056c70a8b2b1fb113f6351817b15ea08cc31a815510c64a7cbfd84fd0a0216045f28bf526421e849aa48eba02e0b8c8b748d381b61f8a467c0d51e4522fe3f180d50a9922be05a91329127109431a869f0ccd13fe01684ff0fc701a432cc02d210d16f60168f9b2b363d7227fc0cd1edd01a601690bb00d21964212826d005a0ecc0c2909701a205e41f6822d0b1e245c2a38ad50cbe2d9c2de84ff039a2d723dac551167101a6034854d005a40c4a3787e910de4a7428690bc8cb300b485d879b0cb216e42a6465980d2018c0168659209e1434898929d10f203443f391d31cb519660348063005a03449ae8e388b7316e42f8c02d214516e60169381206113ee01690ba80d309b401683b30b72028c27d86590be23edc81b946f0fda48840348e770b1e2f5a034c4250c6a01a4333977d0cc517c60168f6f0b7203243f14069ae9201a402684250cda027c2d087b512d217c232cc02d217e00b432c8f6e907758a485147e3805a4ce471c47b5884a18d422b866d2e925364907874527ca4f2427844fb89f61e6e01690be89f700b47b785b90f36032427d479b805a4ce4064879a8cb3032432c47a5abc2396a32cc02d1c72428c02e9523262d13ee1d9842509f6196c48b44fb805a09b42c7822d162a09b4016858f045a10941d98917005a19641d28b25162e42ec28084fb159a071c58d479b9cb64e047134715ac0e1e922bec4f10afa17c623e803a83bf18d42dc854d08961a8438a81df1bc63bd4ad587df27323b020efc7150b7215343cd81df1be21a84225863500c656ac3ef954b206d077e2a686a10c6a112c21093550be2198c286879d26aa1e0405981df0a3a16dc34a87b51711077e21f887511463b7c77084d303bd17c62a686a1089618d4ad588bf01660ecc116875d0a1a1e1c2d485810d4218d42258421074a11a43ee871f0e5a17c415d85b70d6d1f7655e898f095a11e420d479b8e2a1e6a3dac1f10d6d1e96b7f84f10da216c23cdc3b30a9a0fac3c3c56d2c551d762ae8751841a377a391c0ed01d613c2390d6ff08351c5606e854c8ddf0284075803a8dd71e049aa46b7afc21a522dcc6b70b72035c364c02d1edd1ade2dc8e928c7302849e4841a8bdb395c84045bd969e2d9c1908ad48b730314067854c8b1f163c71c45278b26149a2c7d80521f2084c820455db00a61522a6c02d1db9149e0218a7b073d0ed6a249358871f38cc0af8e3a86ab056c7084353819a0a221a7c4150dd50c960af9080863f04bc192421d8bda0e3c10e43038c6a1a7c34842c18e221c54a3e428d88521a7c3da40cb8d3e032a129c48729c908c63cb93548423154cb76420189ae5a5a0a8c16b06060542089c639112503de33684e309c212e207ad4311749019623c84ac80732a840488ab2805b00b410088fe805b044ca138433007203dc2ab845d110e03d401686350d460194bd295ab08a60842016c11301ee10cc2ab845d110e21bc0329587005a0804773421d8e461c8446740f581ea019401c850d2f4a0842032c065043903d608980f70866155c22e888710de080401680f5051a087408980f70866) (ReplayFast.packedGroup 6 0x3b2c7668ea911fb064c617483d809220f475096191d3d20f6024948712110ef634f878d089e01bc15b863511f9066606d82b70f1a521c227806f120a18d434f8199077a20f43c886910b6e244c7488ecb1d523b0c21c850582ba135c2438504922701244898ea31d2a164c10683ca877b0ef47488ecb1d521b2476143bd886a351492a8f2a83333a647628eeb1e1a3c2477d8eaf087208340ae819929520ef44478d0b122b257498e4905a87e2412489c04912130c1446b8f2a920b24144848f311d9a160cb0e4909809604bc90597192c0a1bbc0c6829d090207444848ecb185e3a42484c049239a0e742c991f52b9a3caa482cec51dd63c347848efb1e1653ac10685531112223c44c895d04ee584459c48fd809658143778c0b23aa075a41ed01d07791e363c6883d00d2036c15b8edb21421a74214863518c210a4a8887ed23ea08e41f2931891c70e7c2c095ea8f1b01a415b878d00d20adc3ae90a1008e01a4470c8e12da63d6a470d46f008e1fb48fa930d2f0a3eb241ec069056e20f489180691e2658a48a5483d80d20adc41e88e1008e01a4b1496d31f5123867cc904d11da449241ece9b1e0a3c54c1b8ec68f1b4164789914f2702448a3aece9b1e0a3c6476383058872495215bc425271a0adc3ae83d500de113c91792690daa49d459e8d1f2a1a122cba980db115e559c11c83052ee202244e243058ece18d411c94750d061d341829203232e56623aec2b700d242bc3ae878d19ee5e1465a478d8c82025407340cb851a1a7c065856b0ee216a43c6924a8ebb190404a8c7b01cd0ade9c680db0eba0f5459e883d025e0adc1159806915f4834449d80704560af4257483d884a2d9491783d500de49d42d0844f1a3e0b7c2398b3d009a4e34097980704560af417484af28324f943cb95b125c51d763ae87e380d242ba3aec069216201a48178edb0e0b5fd4a3746f980d23b6a36cc15b03311b260ae81988d8f1d3c4b74627886a10e47d545c98472224a2ded5b9051916e64448899042114363ae8df089ff18d422993e7083513eea1f8f4687cf057c0ad8f42877b3c2c76685831e523adc243804915a50cee34f87731b85077e12294ef06f1062e0ae88e082db16dc122869a81cf08dc073411589ae056caa0406980d203542a6811500d218d435186c703be08cca1d802d214618d403486a30d8e37440ef41158a9a062c0b681df022a00b484b8069019a3ecc7ae815f2e421fa4437833b084a4e3433596df1c050cee2f184fa831705b408a81df005a425c034826d0da61a8c31a818b271a1694bb9833b02ae057c6d68e7301d656dc9eb840b09de4d54a2481e70f3a1724b99433b815218d403486a3115d062ea1f802d00d2425c0ef85e301660cec351818a8677057c05a912e831700b41f387e9119a46a48d6824500c610fc0598909226244bc269855109420ef20b6c11502ab13940b68934822b00b408a8eb31fb205540ef901311fa1fa443780690d4600b431a80cd1e8e2424800911f271a3854a59901482ab00b408a8eb300d21a8c31a818b019a3d1c19d87e92a2208dc800411580d213fc0ef86a30c6a033408a8069019a00b42868f6e822b00b476e802d212e1b240ac802d02aa459c832819b11fa1fbc8ee81150b4a5dcc02986d92b89045605985e3022913fe016818b1dba18d421485eb013e114c03486a3005a425c0ac8f6f2b561fa4055804520610f9ea8880ab008a413a19dc43f123d062e016806907660cec066818b1d663f6480a90171e8e5b3c3f487df2a224e6448a8e10831709b4369802d212e0ecc0c58e9d19723edc0ac85bd01ce20f20c5c02d031600b484b815902aa42f219dc06904da1b4c01685e306764d9427d83e71d66242480044fb9d3a02d47cd43e780d20cec2f1802d212e0454016818b89fa3c8208ac02d02b204540aac18b23f600149884115816a44c2061c15d1d6501a601683b30186077c0aa806907ce13ec08a90f689f700b40aa83e71c92017403480c303be1a7427d86350876134ca598551094254dc43a8879031a031445187ff1efe14b499787811fea4d54205944687cf030c034815503be0ecc27f8115885a18d404e84530836139c34e94d91046013c06281792996489cc2687270e0a481c38186f907ce040c083861f0c4e609c08a44ff80d2055406284ff00c600b4818802d217a38e43f185f089ff00b44718f5c80d301a42a6415581a2030c0ef938d0d3a13ec034802d1d923c1c02485b9090e0e74431802d0c6a055427f45b9805a3acc76481df271a3c1c024869d0c6a032474e848709fa0e74790911f10c5030e0169087005a40c406180690b72153431a8429013a17ac06288e3805a380c7da882b80ba1ef23f1c8790fce552a061c5b900d200b42a680c31edd16e60169087085201a401685b90cd61f8c85e802d02ee3b246f58041041652cc98294d28fc700b43cdc0d11db916e631a842900d2153404e85eb005a42f427e85b88be352cc71c45b9805a3fa2034c8e30be201a4415802d0766244c48285b91f3632e465b80e68b7301a441589130fc61e6c0dd85b88fc7238c034882b12261f8c482802d0766245427ec06309f924560be86df2002334c0734905805a0e644824913805a4e3485180472a221fb48fa89078f0a0e7a482c5b9217d23fe214941f0cc5238e034882b0146))) (q (ReplayFast.packedGroup 6 0x3b8c109891301970a342d485a1105a5d4c00f80ca92273a64c128eae91c7095c6998641012a10a433684e309c260c40cc8777019a1574116869f07de2d8a45fc8bd0eee095c45f950d12f63ae4a5e8ea2917f1ddc12b8199019a15743c2c785192522f645e877704ae06640718641012a1a8c77182131d2610e402b804129a61f7c8d491b9048a232477048bd8eee095c04f86691dc11dde489806904ae22f445f88e30d3a190404a8635122e114c33494d9003e00c485097730b4a1ddc3b395210e5e50d248bd365224d238e320809507261a742f18041085218d405a88e2917f24ac45e8257033225a445f80e30852190404a8069013e19b433484e309c2367c25c9126917f25a445e804104ae10a43208095033201a43518a010fda48840668959117e084c4b294d30b02245c7cc48bf80d222fc894495980823eac4ac915c92d325a412b48bd84ae066445e897701c526067fc8ba51f0925fe31a869d29b210a420d93070519238e6308a010fda47d44714977922625da2cdc4290b3525de12b88bd0c8202541c9809f0cd200dc4b489650b024a9c85349698f0a41ba45ec8bd122710d40208dd6917b06643208095019a1a8c45e8669004e00c412c82fb0b02190404a88bd0cd2009c01882591226084c4b2d34d269d232617d8669004e00bc26f844f0c6a536421488c90d2a1e5c2e9825b0eee16a438383ef0a2614e493a42fb8cd200c4013802f089e18d4a6c84290cc61ddc3b397ef04b7137c37384a724ea11fc24583ee84b3113c31a86a329b24a2c2e6825b11725bdc1e787970442096425392270c421cbc17d49139402233444494e91ee922f62ac946f0fda48843f88821008222f410991d329a6003c5078f9e917b51bc466888929d23e7cbf28fc48ab30df405a42578332095c70e82572066095c75f81990ab2038c01f825712ca40d42ab846511122334955979302ae5c2a2acc03f12ca095c45e80cd121609142ac8f52917b095c81a45598ab246da299c03f2da5095e0cc853304ae38ea359d367016916162aa892484af161449582568be701146eb458584ae14cc4b485852446015c059897f22f65f9489c80b526a243fa2c2c2570a660664034866f0d6625dc2c280e304ae14cc4b48d09048a225484445858426372c6e690ff28de2254489808726a21fc488d800f00b2016c3ea82dd0692467c3f58585117a13242e385f292ef25a42998977130225fc8bd8e7b227126067df97e51f3925de12b85330d66244c4bb853312d225fe2278791060617348634977a1fe4f54043496da87e3842492c43930712426b148e5e8a67155c29945c982b6135c05245339226095a1bec2130b26324a12ed50f23525ffa12bcedf04ba134c2a9843504ae25a44b68075089e118c443887d1dc6173448488b884bb06644b4896d04ae09746998075013e113c32080950c6a2494bf293631e6213a49f281b11a1206ac12f92852b6e1724a24817b0ba62f84b7b853306fa4eca492c96912da095c4b58041124a173483a8ee0924b587c786425d813e113c31a86a304ba4d9c34b92651e6214fc2a09363149d095e4b5896d013e25a422781990c6a178c10980cd045a25dc2a98463111e222c4ae87d52442095c9b18ed5263a113c4bf4909924a0f3a12bc96b12ee118c443887d111e2574020890909a6154c21a896912da033410980750c6a3bac34f825692ef25b44b480cd12ee3b647708641012a027c6998cc7067617224bfc07524ca558c29e83cf16e616dc4d4497d80ea113c98a8b6316ba1a14ab149778aae58724b6c19901c625a4351896b12da25dc749804111ad25ee0208b2b1d2525de31a8e990872015c9118f0d252609144f1496d92d625a4351896d12ee5f94227863529b2190404a8ea31e62015caf488872352543c12286950d2e174c3cb944927524f1cadb49779d26084c02084392b5e534a4b6c4d30aa610d44b497e5084a25ac020844f0c6a1a8ca6c8641012a118c4448887113246a443e896d1d46015ca228ba523723ae412286390d2e198c3c0874f0a5a12ec108496d88c6222c91080410426534c749496b833237824b4c96900d242c24b4c7050df1259e21c94a9284653521a6c34d29a925962a9843521b1256610994d2890b015c4ac420580ae474a0ecc1930aa650b20cbc3890082015c04c855308c650b4444888b032a065c43292212a9e0e7ca698485041e08140ec942092b30d348e94955a70245a24a8c15b1fd110f626b815b08792516024961e927f0dac8c6419981920662497d535292924b600693a28ddf012c377491f857a4dd2484d54326191e3646b90b08afb60dc782419981a2066215bc57d09e211e484e41998f1a521c03782b70332242448f4923924640c248fc91f0331248ea439381217d06660cc82b71dba409c85141998f1a521c03782b703322424491492b886a5c72491c199123f036c20449098efa060cab3950d051a1a7c2b5838115621f1c3e585b116de1e4c5f081b3039d22ae37d872c83331e3415b81991212521c48f88ab30a6247e7ce87051eb1244e57b946e92130664b6a89088d9705ac025812f24165c64b0280eb270a06840ce82a30d96335c84e82d29213066415b8439077a2416476902c91573d7c9c08fbe907b10e4023859311550ef6b8e90508333066415b878d06760ef476c883d1d22) (q (ReplayFast.packedGroup 6 0x182427887230ed611d46dd42b7a51607ee2e6825b03f61ada12ec44f056d096e22785cd11720f3c3a28b5482df05a42a3402b813a10b49c7844f0c6a05bc96f825b092e497432d934304ba174c015978284bb014427684ef09d61cf43918be1044a247c94440f78d3e03da12dc04f02de27e209bc0c5019503de0658641012a08a412b844f0c6a536404e842d271e13b427784eb026e066407b825d0b02489c116825b05d61c04383846b0cc242941f78b670a022d6a175c25b01960274216938f089e18d4a6c8641012a097411493430aea10b404e938f09d6113c31a84ed0d6e09c616684af2139096e065825d04b6032c0cc8229013a10b49c784ef089e18d4a6c8641012a13b412e922704ae2d5c9a1425d8196190404a822904ae03dc227863529b20274216938f309a0bac31a80cb309a055c04e842d271e190404a839284af113c31a94d9013a10b49c780510c725714c26870304ae10240b782fa81ef113c31a94d901960274216938f09da13bc27581370452190404a819904ba199c7fe8581244e1c043a7934316ae11ac07b425d889e18d4a6c80cb013a10b49c784ed0452190404a82710ae6168c2e9825c8cc3601410990e288d7324c109846a8b47113c35b82cd25124272235cc93300a11acb94457384e2032c227863529b20274216938f0452190404a984d05d71024175934288d7355c6aa8f85032e441a204c44f0ba615fc0ea86b684e3032c04e842d271e190404a8635015e09c432f839385f60bae38182ea85f7113ca6c934311ea174c2bf88b10d2a00d405f814c84e3032c04e842d271e113c31a94d90c8202540cc984d05f62d5c12ed34304b71c2438392b88453035406540f78c6a536432080950c7213b49a192270aea1a5412280f70872015c8dc87f70ff2226491091d3227e11ac89d40f79f3a1ee47cf40cb81ee032c81840f7819603dc3f1414ba5964804aa540f781963b740cc814b04ba03dc58580e281ef03dc065819904525f94945824504b5097607b928b048a5f94065819926ce097412dc0450f4a029c3f887ed12ba47d4ac7827121e9052e07b81990296097412d80e284bb1734227809f00ea0e4c334985e829706640a5825d01c50bee22786350d3a53642d1859d0cc24d0c9c74271a596437212ec0f704b7032c114d7e50bc61acc851414b819603dcbf2819926ce1e940a5820b21ea58a486e414b889e03dc2e688b9251648ec9b382392fca032c84b8045048a1a740cc946f0fe21fa43f6895d1042469491087a5028a003c006919f03ba160414e86650f3a5ab41148ae302ae059c843814b217609c418891a682974004b14901281ef15cc0a5819904b62c2c07180cb0296096c07b8d291a660bea12dc1990812038c0cc80cb02965434204844f01ee3fa431a86a329b209b4369825b212e01140ac80ab0fd209747b7440982960334204414b829615ca12ed1fb2179096621288cf0cc5052e12e819901c6052c12c45e182f6580a0a5c14b019642ea0a5c76701ee066412e822d0196163c0a5869f210e109402280a70fda488431a87730cc616048cf8507801e552a0a5c045014e10943368075089e032c84b815f107a141c44a911b048a4994991814b15a22b3418a865d15c1141e065909702be1fbc8ee84250cda134404f844f0c6a08e4a3a86670bc21d3c2c08507098a01fa41ec0cb210d1dde03a93488ecf032c85f46f9848a4c8a07bc0cb01ee428a2dec4431741097612e857381963b7212bc42504ad097606581991c72032c85f80cd04b915663f6922129a5097602280a70fda488410994d31edd095e31c893b268503de0658edd0332095c07b85590d3e09722acc0cd0ab103de0658edd01ee09660cc8257819638e207bc0cb01ee15cc436927b28dd03de8b493031401032e0cc80690c82025412b825901963b1c71280f7072614cc7ad40f780d209640658ec70332389467b82570852190404a90370df241342de903f2ade03dc7ad46f980d209640cc80cb1c4a3b1c12b839907d216f481f822d300a262433496c720b916f67638533019a3d6a065c2591d7e190404a825701960e4c12c819901c65f942f186b32059032e12c8199019638722cdcfd3174a3d52065c19904ae096406580e3013e19a401f8815086a40d212ec4290c6a3184b11859a8197113c31a86a329b228043f491a904ba190404a80ca84bb09740cc8641012a0334351950d1eb23f548db8ba5048a2324829425d819a2c2ca8685331e7a3d5c0ac85bc84b3066412c806904ba38da17dc09f2e71096e58586a30c6a19a426f82fb119200bc01385a90b42292412d425d84b225ac12c82570c8202540cc825d0726038cbf285e30d6638d212ec19904ba038c12e804504ae543412c8641012a06643518b0b0df21d9cb9387768ecf113c31a94d90cd2137c17d88c9005e009c5248e350b52168412dc25b0ece59623bbd6d31c0d1be65858045016a20f49868df71bfe21b493d972284bb095c0cc8259013e19a4214866d09c613844958d330c82025474293813062397a12cc7770df21ddc12b8641012a066445e839301c617342278641012a22e44bf8027079e126c018878125160914a8682591dc210d445f805704b922fe21a8e8f09ba155491848bd8332238c07188e3117e22f412b8777089e18d435194d9086a54340208641012a) (ReplayFast.packedGroup 6 0x100218dceed064a43aa188cefd246a443a183c1c5039a146217dc55521c10bae1ae817685cf2ebc553428d889e01bc0cc8b3d026a024a0a7c19f029d0976a7f869084b72b8c84b413b82762f2c5e3831917b501a659e806884af153c0e742359f7a5b5489c422995e62b741378af083f748ec4a6920283b328ec53284c7124d066638e87d0832f2aa45dd84c11765062eadd81b30a8249f20bbd27d04c61a5a09dcbc517920c445e640c3a12e5c040618f1e826f1e442b287c881ef2a4456384c71595032e1b5885c80d356ec03b9274805703dc03490af019610b404e8635089e4e3c015866909c2076409d869d0b9a46bc09b897e8277032c0c280f7033238e40158635089e032c0ec813b02ee49740c3d74b072105de0658051005634cc14c8390827703dc0cc80cb0056076431a8bf9013a19a4216938f0316126481881770b1e08b41f780411fd22d0409d8f6f0b7a42f20bbc58f045a061c0bb418b81ee34a401580cb030e0274216938f0c6a2fe424c80f7212e06640ec858f045a05dc1f78d33089e10b404e86352ab22d04433831b16cd05de1f78ad48057032c0c280cb0056035404e842d271e05dc12d807503f505de34e844f0c6a17348d7809d085a4e3c27584ed05f604de16282c3173100ae0cc80f71c72032c0c280f7206204dc114802b019603dc6948256805700ac0cc8137045205dc07b858f01960274216938f089e014402080f7212e05e41758f6f29a61f841fb818b23621604a70418b802a42ec7f4818b217905de0cc8137045203dc2c790a31ede015c29390be805708a409b817701ee34a401580ca82ef065c06540f780d208d48178235033201a471b80f70196097411a806902ee190404a8413161e4d94020809d0cd2189c859828d04160b9c3c28f9885cf082c0208ba103263f9a146cff31efa436c5d29241120d05de07b8177019509760348235205e08d4065809d01ee19a43208095033201a412e8c3711f239b492a83911cb109760cc8069019603dc11a8b0f045a42d4109825d27da0604208425d87d21a7c5b142358196027407b8641012a10b431a844f271e138411a869d29b218741464235833208d470e80cb013a18d407b8bf903b204dc11a866905ce601412e8307086a0c8c7ea8f592b162e92191d805008655cc7a94307a0a6209c7b042e7a08a10d4ac5859a846b032c0c282e701960274216938f0c6a03dc5fc819903b208d424c822d064638ca173c0cb01ee06640ec8e31046b032c0c28199019603dc0ec822d026e08d410980cb013a10b49c7863501ee2fe424c825d06fa0b9c849425d81960274216938f0c6a03dc320809503b2113c92e84e109c64f1c14642358196027431a80f717f204dc0208669046a082c7ba8feb06da433211ac641012a076431a8bf9013a19a47c28ff9220e2e943fb8865120e1eaa0ecc2352a2903de065818500d203dc817813701960c1c320809503b20972183c30701ee066470e43078196190404a830701aa0bee17d847503f50bee04e842d271e01d417d825a860f032c1ad80f72066032c11a8137033208b418380f7013a10b49c78641012a00ac24c84852cc6601444391a9206a12e427fcba51fa112e61738f56890b42048228f550d923f4a1b2c0432c3d0c1e065809d085a4e3c227804f02f2065c38a82eb29c1065e216809d271e18d434f80eb09da13bc0bc804f089e0c1ca0181b92c1a0d9207bc0cb030a03dc0cb8069033238da0cbc0cb0c8202540cb842d0c6a0274229841b09ce208c242869d29b2489cc26876b0e4d12160658641012a065c0ec80f700d213fc0658069033203dc09b842d032e02744118641012a0764242863508a6106c2738cb50971121624284ff80824214bc590b4890b3e647be8fad0b26082c64941d9885a18d404e84530d4608d4a6c84fe832f04dc07b806904520764858869d019601a431a81970b4a5dcc609874f090242cc1a6c5b908c5065e0348f6d21660d346a38d43032e436a0ecd0b11eda42d424290b2832f07640cb40f78452032c07b813704bb190404a82578d3e097207bc1990452032c09b825703f608b407b809d085a4e3c24c8e330a020c8e71f820d05cf1a7c5908b47015e2b7418b831306362cdc5a98b8d05ce0c8a280ce4b1c2637f43648e4c83f70274216938f089e18d4945869d03f5095e09b82290196190404a84750a0200ae015825688eb0274216938f09da13bc22786350d3a536491384753099140609b82290332032c1f7844f1a3e2cf404e842d271e190404a86350d3e1adc2e993430ed65384aff870925710c1e91d894d060d11d63b58409268511ae15d85d30d6d0bee04e842d271e13b42778d330c6a1a749139459309a0274216938f015e1a7c31a865f0ed60bea1e1c1ad0f320de207bc69f01ed0e4e02095731ee90d6e027817913f103de114813701ee032c320809504b90ade03c86b684bb113c31a94d9013a10b49c784e71046242c3c8869124fa174c13186e706b61dac3e186fb309903de34f82b7089e18d4a6c822901965fc404e842d271e03dcb7f81370c82025412c85a9089e536402896ff013a097403c86b707863354a2487450c120e4a12ec44f04ba1d14304927d07271a5c13182b906b61cb43e142b78d3e04dc07b822901960274216938f089e18d4027817905d6613415b871485d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45b45bf8fb2858f134c2a887570a05021e2e080331c7240c441590ae80271104105804107f2004a03fc07f0b8200cc0438ec91bd6082c16392991e3d0b1e63f8c7d07a6134c2a882c71e4e4bbc227956b10c21734c2e849b1d3a01549498691088609143c088a6858f31f4315958d1d3a1144a93931500ea126c2db85d1058e231c417864904e61d3c122837c858f110443e887f0a5e4b3cbfb408780fe170401980872532038c50087ef23ba1fc446c88210a9600fc1e9809f2a4e4c5473d83750b6e0b1c8b6906b09a61544105834700a6425c1e2817b03a207840ee8581053a5a141d742c780ea1144220862b2cba5fdc33c874f048a1e04bb495630f8d021e2e08e3880ff170401985f100fe108c65f92a7092605f42b586150c22167c2d3945323fe39547ca84e10fba082c67d8cff0d8501fe02988851b263c4c6cb905922960b1c04b803f1402082c26987f10fd21fb43f78821244247741a3909702f601fc043848125d6140c0ad8643201247acb1b8245289222c4767880d2bae2102458d33d01c5021e105803f010e020c084c121021101fe105800700fe0a74090971902064d1c804488580ba219c3de8ec88be337ac7338e2728de1fa443785f080274ee442180131195219e9b58a008b8303442e0483d89423e9a397c4a120b1170601980c90e5e521c309883d1d923a7479384430c5604bc126804d07c22e1c1018273051620c4417800f0002207443f81e10b8219ea309c3e10c0e601c309920d2a8e5be41ff85f92975184e026922f075e0ffc96192688c0f01bc1f086130c0e3034a5d484d8bfa04bcc03483d825e1cbca4380c9009a0f840198b87040628b441e84230daa149a41ec83d09a61c9c8f490c28e4f025c7ae8fbb0e4e51ba41ed0631f6657c48b6472f80661e6439784a1215d1f8e78984a10f322f7a3e8d0630f865c1ca3747c3a2964a747d947ab847a065a3ccc4b3057a35aa3c2c4a10e5f08f45d9472788824da20a7c4392d7500ce845814f217a1e140198727230e45043978e868e4f00cc3c2814f0e4e433406290a71c7a2d0c7b947278e4e00ce01990bd0f0a053c86680c51c7a40d49118f7280671e140a7822d217a1e6401987a5847a2c823cccf311d0a40dc5008037119a259444485812cc64a9c8bd478581a2433c3c28727a17a053c3938ee111f6429a3c2c0d1217a053c86790cd009a1d9c03783d514565ea41ff9269079215ec1e24767805a3c5c92d905c8e7b4ba444d472f818e010cbc58fc6806700cc1068e2a8e4f44fc79880c7008e5b4c7e246d7841a51920a7d08b0dae053c85e802d0e4e36f46e9915f228215ac0638fc70e5e02740c080d108563a1c021970f2f0e553c1cf918b0902160422794830a2e514c270876d08121b0a397c43910a63cca393d0bd0dae429ca3c90348e1304bc5c345c39ec2170c83c46d7a17a053c94c83568d83108ca838c490702419c1ae45279892090c5d6414fa17a053c293917d018a3f1c83b80d112ce3a1a293c527029e42f406890c51c7a598c44488652596429a336c0012fd519961ba907c8a4f053c85e80c506ae0f4c607858119aa08d42938dcb1f7a02ec8bf4527981e16042ab8664846b0f4c2e6844f2f9a4e9a0a7d0bd0a4e053c799917d1d0e00fc11a9141018e235c7e342359e6600b48af80e31cf619b20a7d0bd0a4e053c36082351e523c2c1b28dee846b08d4484803f2da658a47cf46c1829e42f429380c71e1644e43598e5e829f1b0485e852701c60f4c73d814f2a4d1b2613993af2d55053e1ba86c91e5237bc79a85831d9a598c3b48a2d17ca221cba0964f038e13440a78eb68d931b5c36442c9895e0af416481a527a64dfa36bc4370dae155cc32906c8daf60e486c803f1c551b268bf86b31d111b0685e8527005a3c5c8aa8e6b0d675fd45004527a17a149c799917d005a457ca43866da31610dc36b90768a4f42f4293866c8d4747a4101824d1136160431185b72d56235446d88cd0ffe48f234fcf352286579c8bf45278192521c1ed869f08721a8c766906d20f2155c29346a38d460934359858328de226c8f487f10b02080c46c884d0c451ace21c892508c2321c330c88f0cc2221a351cf3511da45fa34fcfbd1d423f247b084370dad1a7601690ec8b8710e46838bb108be223c2e188868cdb0d5c85e4667aaae604c444888f110e165c926895d11b23e7c6bd835186a25972332d81321a119865d885c392ba23641a84357805a42ca0f5c62b049a111444d91e92386475c91493d92b2a19ec0f585c300be0d5c98f465f84ce2f0232cc201278614221bed2652ac606940d4837c84f709ec42b463984ce2e5a313c7ff0649187683098391e3916f632a83a530ad16e60158ee68337066c26e90128b472334a88459d8056430a2b9c0d11c61149e230888723522224466824d2479146646b91048a0306340c98804897300fc8d04499808e5862242c0451fdd0b9e55282e6862f2bb45ce8317174511d601f80471cb510b632c9084882748d489b4359b0b200ec1ac874c881b0ffc2064411807e5c9a0fdd67903f5070ec0281c285bf1c7416f43e9889a5bda1d4c4330c4d0e462ce872e865b0284196437d97de36921b6c0991add0d761e983a884f70b7413d435b80da1b02192c09911090b3e2ab976e84c70b3c131432388721fca131c2cb04c6) (q (ReplayFast.packedGroup 6 0x3b7c10881630997000c01944758422058cb6380328423004c1088ed8877b271c4e19428842308440b18033086a004c1de8097086a154c2698463307243644448cf100122334a1495930152415c825815b0d963f52108c16300660844b6380031dbd08460098ed90066058c0098435042239741a6c03f1bad084621a855321b200fc71a416382c6004c01990a3018e0844a43834d1d923a7478f97b71e4d0d3606395110fe21fa43f6854b23ea0d3483193bf22d90d361c484d30e4e110c1b692dd20d6406c150d61127c108460098163214616bcb7582111e463b2419f809117d5084600996ef21450796899833f209d058e0098edd214611d405387ed23ea42ec9658e38824f3c6cb8e905e8027058c0938013039b00b485b41638d9e0344009803302c607341e985550ad62f920e6c163024e170400941638d9e049c009803302c60f4c66a8235018a0a842aa84631112222c44c8881090208441e985e3145228b45f29735037e07343998b0d17a61ed40f28bf309961e9c5fb42a19d023f048388b7f2309058e009812700661b3c2aa80c508ca223c4ae8759045a0a845be81c7039606fc0e68add15422c245a9827302c646047458fcb12ce40da0b1c99b133a1554232888f0faa222444c80a30f0a12041d28b8502c60d34740416385ba1554232888b2442221c8d4888911320d340b18fc0869b5cd41a687b50e661bc44ca95508f0b304c5b68581098e17d23acc2a1167d1b3e36793bd0d9e4a6400981270d9e17060198555045a0a842e046cf8026049c01986cf1dc91b6e3e4932506d2073a367c4350d9e17cc83846cf886a154cc1c903885436014a718e8a824f049c06882a0824f0a840098033024e10d401685551c6e11844459221005a03147b694d5205d1b0e016902f12ce3db20b0cc131b6a145a093c1612532049a294d1d70a524f622e0c56b16f9058e5d2824729aa058c6828d0130b620421a5cf5f0b223efa0b0c5c10542004c019812707a6303c66a8581046a15540b098131ef2390c160c967207505867b88d2f0176432a093c5c10542004c019822d0d8615545be80a3086a1184443888b038e072c0df81cd235248842a38add15422c245a9823b02160b741a5830f06e6216c42b8859100e204c093816109ba2e941608f53193e3dd4a9591d28d87601471f820d1c391a8eb5089a11189170606282a08a1b08342c881e0854300cc00982a10b82143430a4625918a080424092471d6117061ea88f28a1b10d4016850d0a4f1554c1c902e8a1b10d41ea80c90b821554c1c81ff290e143494c8f5f0d4641ca286c43521b20024c1c809709a650a481d41ff87aa01bc02681fe86bb1644ae891d28543004c019802d0c4a14341508c17183637a42aa94eb07a6223c44388d90d8637b4211835d0a4d1b0e43e802d1bd2038c1e984351cf64c543618df50b6e6052150c02d0d9e31e463a8ec70aaa53ac020820b1112223c44589f3113220744ae922104e6552c0428349001e016402d8121024a07840ee883f0b02165414e883900a64a9cb8c82a11e2a080475846cf8a1a0f4c2aa94eb111e2f944ae88d901c606fc73d931524ca16dc12297f72b1e3b4a361d5272c264992286c22d0a1a038c5b183ed08a201d421a845f111e25742aa8b7d263a558a312c411086a1554c1c8e1c8c2b00b476d45f18ad6155411f8bb48a1b601428645e58e9e24fa270d22922f105fe1ff922e8027004c860406d87020bbc3ba81832b665a42009c01300da163c1168b2102fe42fc11d8b6320620cfc1d2919a82ff01b4009822d0b1e179459080330476028c2c7822d061e05fc062838115ba2d4c85d855109c2072c0df8aa116120b745f48859102605840c98f6e8bcb004c036858f045a1e9212bc15f04ad01b6009806d07aa01bc0268b930b8207febd483ff079249a41ba81ff0bca11cc0fa955e8bcb0894449406d81a201b215cc71b0e2e0ae46dc4257a3be0d1a036c06d002600cc3cc8091047a095a2eed0371f6e16b602293a1014d095e5d982570942453a177c56b0eea288a15ccc070bca301212bcb211766083439741f58da25f8a0cbcb21172e09bc5d4406d809a004c2d6955f032e04bc53780330126008403681f50bba1b3c36d82572b661cb4178971901fe0ae43ac4257a98a190a0fac033280e1b0a0cbc12f00260134a4080330b5a557c53780c909022adc3f187d109a6190c46181f504560ba417781972e32090c2f8926102f6095a2d6c013006616b437086cf0aea12b430a862516de5884361c785229d189600986150b5a1b8425685750d9e00cc01086c32b661cb417882b9197e1b3402686252e3203fc3acc17b278a425c12188c110b91b0eb108643a782453a312c04d020a04043ac81c702f6071490487ca8c2b04bc009804d290216b437084ad0f55095e12b92c70fa117c69e090088b5b004c2d686d10df612b409787aa8b8308f44e244e1845a163c5be437d907a2f7a19fc5912a09096ea31938a810f0cfc12d407fa2d2418c78f8b9122d9004e01985c100fe109c04383d3181e335411a80130302031424584e10be21854ac68dc91b8a0df230ac3d30406082c3128cfb06f917c665c8cb706f9138661d8c3906fb15ac1ae87bf1d2d004e1e98c0f0b0238e4062837d09a6004c22190c306da231c9dc40139eba004c7dd437da0c6) (ReplayFast.packedGroup 6 0x89602385191f1107d67dd901b22da4b748b9416fa1ba48a47cd41699efe064c7fa406da7ee02a2009c01300da423a0b0cf631ff500ce0368013006605840b290fb0aaa3bdc21a816f1dee5b1c9de90e482c301b400990fb0066440c0b081650aa63bdc21a816902df610c728416981923e1c0b486d91ff505a603783d500a604bc049816701d65c649c282e9054e07fca4386130779059687d802d21e1058687d91031dee10d4af390e480db01b40098033210e05940b490890ad6060421a855508ba2224926849302c105a6019801300da421c0b2842d0ae6154c0b483d3181e33542c08235302642420b4d08708c6222492681692c8e4234159902882d3421c23188872352222421680c50da605a40fa816f210107d67b38ba524463f4c131805101d658dcafa82411826491c0fa8225213a4a12120c263089e125c24794491ce2174c20481770d6e0e94120416fa49a22643ab84b5058d05a62278463110e46a4444889900a210d436989811f0a35640b7816900ae2aec8dc818d048a511ca01841505f61a5434b81290262174c2eb93ff05a50ca61e9823519a90bee07581012e32120419482c721010596019801300da421c0b2834d06d2437c17d80c51c8a10d47bd845d110e46a45d28abb24223fc21b4d087069a38c484380c7086a2e7c444888710ca46a48ec954f0902410c9cf859a869b000c841416581a201b6009806d1da903de3a5834080db0da407b8033081e10d40b28013069a038c06384850ad61b0403644859c8a0becc21434d81ee103c0198013086a12141a68e4a890b154c21a98431c610da6207801302a700b484240f78066103c0b2801301ee3b5208dc02d1dd903de36980f70ad60e043ba87c730d61044177919b02a6032437e8183009604bc0e78369090a4fec08d9546890b56cc396971924c1054e8cd802d090210d4249925721b503de0a986d301920e04097817b02c607fca4386130db606fc1de80f70a9e3e04492904281ef10d42a9849902b603dc2428f5481ef056c96e8193112e4d1407b44999e8224947e943bd825e05ec1c086db037e01bc37781710af6102c9344163805a43ac6a48f7d02c643bc1f0835b0db23fca1adc17b025e028407587992bea04cc1ad806b2366047a0b1c02d24b640fa0a9c0c90be2126486f8f7b05f6134c0a986d91fe1054e0bd812f00961b4cb0281630d965c640a990e706520ef224cc4352d7612641769743208517c6016843521b6579c87542db87a60b6a207c013210d07fe0ff8407081d16160c696c488230ffc2058c4882cb004c01981650be2421a207cb6507aa01340ff82f9081e15d493441659daa1c7c2c2908102ca104472545858e3e42040b280c9208616147c0471f9dde420487a84cf89a6154412b4363ad0e5442176d101290e44120b2c4d30aa6095a0b1c0eb009604bcb06960481eb00b484090eb06361d5c3dc401385da03140b184cf00260d8c0b280331c6a3dac21a845f01ea3f920b1c16305da10ac2728c4902c60a1c17646cfb00a2d8a31cc95d11b246a40f545f3a43618e2271d83920590d8e06882ed899e058c36780328367060c21a856b23361dd41c082ef0dfa1f1c1b1834101f60bb40e783690366517439684e318920ffcaa38f050be64132367c56b047a1b3a267c01302ca428a150c4bf15f5059606382a102ca3dda18ec31d03b90a8606382a1113e05960198163054205942158435030215ac267919b0eea0e04240961b0f8e2aac1a080fb0eb2073a267c56b04761b3a155c02d28f241820b2c2a10066058c3d295e500fa060c187843509e615ac8cd838105de120438f96c70aaa116c57f8bd91116059444088130556133a3d2c2a102c617c40194785805a3a6a3acc18d146d1b3e2aa8bb485430a84860452981f65a42162c62b06e10b0e21d957a85430a84b418e3880f70b14161807b0c2d0a8636780d1018e00cc15094870eb23a747648f270132110c9f593bf118e46a443f85288eb3058c06880c70d9e0a84a438047014e1d6412183db17591d663f691f50fe223642b5919b0eea0e0424087c727c21e0483591d71eb90a860b180d100663b7406396d7008e029c3f691f50fd221bc150875923350a8602380a70fda47d43f4886f212e54c494e9059054240223acc48127c24a7482c47338b5e090c5dc46cf8f3623ec85f44cbadd616bc0688bb90486466c17784812fd23c8c76489a3067d058e0098163099642aa332d6b125b1197e126865e8997058c86480330996058c3328463111221949658e408ccb03440b180c70066132c21a86652bce3a92332cd452bfa3b42313c487261e4a72265c163218109be9c0917482c7004c13781632149084601690a082c709bc0098163113a0844137801302c6034481689671c6909be26580c7042200cc21a816301a2189c7b8802d086a38ec0218cb100ae5e1cab9858128ee432c101826f2162155412285cd0c425c0c34987a717b1189e71d80430c4e554c7df46279686431a265c4cb0423004c8518211217517061c4862725b108460638f6f042240c471c805702950a0e1e394cf0cc9084606881638422058c00980330b820a0c0168f04850710d401691250aa60a0a2e0c2110066058cb6386148423084476e44758c4e48a2108c211018e058c01995110fd221bc3e196290423004c851416388ea))) (q (ReplayFast.packedGroup 6 0x7aa17cc0c90573425c0af82b9015105de01c8453081205dc8b5831f290e45d417c9135270241a217cd487009a0f5493484230ba60be20bbc40900721e442b2840f290e05dc1c08137257e51fc3a787750ede45a45b7842d300e44ba0bbc4090072103c84b848500de1e4422980c9214601341ea926924ea174c85d847b08462adc0bb83ab083218f4b9282de89330efc3484485a90e00e46b6848502b223ec80b4485a90e4e5c85f440f881e0e0495f87752175103e0648485081e0c7c7d944859ada030c18fc04b063d103e1a790ae881300e43c885650812521c2078381026e4afca3f876f16de601c41d440f881e4302216c0472c99103e84b875709e600e46b680c30812521c05487ef23ba08fc2078fe90776428c1ea8aa303822ba2207c487272e513428444099ada10241c092bf0e9e10b4207900909ae056c05487ef23ba0eec2848481025e05ecb338a92885b03247b7440f9ada25441a74409a15e13cc6b680c301923dbc1a7c7910aca10fc03680a9031a1fa41a788e6879b09343158063245255fc3fb8781249a33d43e343bd849a1fdc3fe924d12ba5974190827485730ae486143878fe223642a587e9012e59743a787c70f02475c7d395d31e8d0df680d90091e8e14ac800436f857202a2166d24f2cbd0ae63f491a90fe2152cb2f8fb924524542033ce7102ed00e60688013005600e40df80670c2a019c76e41bf825e06fa033c0130072019c15c82bf805a00ac09781bf21650ae621a802b025e06fc13ec5553072088e016902e834300b430e40e7805a42d2033c0130072019c953812f09264ef4bae817d0b52039c08182bf0e2e0bbc1534067812e004c01c806721ee43d4269855121ee00ac87e8441271a43e409781bf30e643a43cc838b09424e2c4388875108a228c2968675180a177c5df4067802600e49c6802b025e06fc0339173229a45bc8e280c91f69019e064801300721674015812f037e4e3403391691f6647148a54067805604bc0df8067034106fe212938d07aa48bc5b2980700de123c2d08753079a1c3c0d9c2cd115d06869c68799215e15442508bff0342056c0e38afa83433d1c8e2901680cf04bc212804d271a00acb8c95b300ce2d94c0383bd04f9019e3cc938d2c0a123c24b8c2b02ce1544269842503420e940d984a11b2e019a0d9cafb1806057c15c909726f25db20d0c64306fa2f7c12688950e5d019e21296050902125c24793a526f2057c84b87732c6e340a01cc013036600e40df8d171dde3194033836f1de1019e779806709a6155477581a111fa3ab20d0c12f0096319468b97b1031a06840ce930b044e2e1c77641bf807206cc0098641037e0254111838718e60dba1c3c641012a0e1c20794ea844706cc009802b037e00e42048f111e123c2c064812f009631cc74c802d049a3c148fc8b871d5e088c21644098366004c01581bf1bb210242c18f351e52526c00096b901923a82204c1b3002606fc0158dd90192155422e8889110e21948d484850932102474f8eb5049a064ca7a4499ac0a12041ce804908123b2a242cea71e5e235c0248ed2837f06cc76e40398366004c01580391dde3bac77a8ef91de61554aab888910ca5424760403983663b6406481b30072004c0158dd9037e12147988ea1060a3b32242c55508ba103e444886507971dc42b5817d2d8658cca1c425b890228da0dfc1b30072004c0158dd9037e3cd479483cb1d4106fe00981b3007200ac6ec825b29d6221c8d484091d3e09340df93871d6910262aa949b00025ae474943cb8cda526a12dcea71e5e30bc0df81931d7900e60d9801301923c8c0158f21007215ac0158f2718fe3c8463e804b02fa24d4a1c8ab10816105c41685811d9215d4106825b1e2601bc1e78375282500e67938e9d025e3c7c2a88f07090e3c8c76484d3013211041c48593041a54240248847079600e443588630ce21f5443e85f5098214b217ec02d2cf506ce064840f08120bf485384090026103c0d982fd802600acb63847105f906ce01595610aaa53acc1c8887005a10a42b587712c3606cc7ea8f592a62412a238c43908e10bf62b582fc885b04bc025842c881f1024009802b081e429c0238485086e526c8624485a2fe235c7e4440f8812103c21a855509c510b6bd8971903420674518440fad8e10220dfc12f00965ec40b397192b6606f40df86da8813032400990870812103c2b5877117de10b465b836e885b15ac3b88bef085a42f4126856b08521dc4b0d8bef0c821214bba9001093236da242c24d0ad610a43b8961b090a105449a8fe90933055c5fe44858ad61dc45f7932b0b0223fcbf486bd260d10b62b584290ee2586c0159173226e371480d8db702ae24ba207c59d1ede42f4207912f209e51bc3f491a925ba4f64800818d2f61103e126840f033610b4831901328de46ac9c3442d890e15444a893a4881f42ec24385512062134c1c4809728de5fa49d287e90b02057c8d48a5b212e4f643148773031a198c20192d4881300ac20784091ede42f4126856b08521dc4b0d842d049a2254818442da02e44cc9c385a30fed103e7b790bd00561024126840f22d22254831440fa06204bc025946f0fd246a496e93d9031a482cb149000881344dc8bb8369a70241aa1a6d14b238a45a217dc24d2dcd0b1e7958ea30c323ae2120d4af28cd) (q (ReplayFast.packedGroup 6 0x5e1482b442d8aca419c09781cf035a1b7c0d3844d27f60324077842d026e2224bbc88cd049a544489e42ab805a03241558fa91f3213aeaee919a855704bc2b2817b0702073c0c6802d0872527c46c842f063e1dd43e3878123ae0aac896442f90a644920cbc4f3085e00e4097856502de05ec1c081cf035a069c0c690670dbe012c03680c9032e0cbc037844d01de1f2c3e481370a6e1d943b7854128f60f3c151833905a627142ea863e865f00b474d8c2f1e09065e2798039025e15940b7817b0702073c0d690670dbe012c064832f00de113407787cb0f9204dc3b7854128f60f241e783390122567c0cb432f80da00e42b2816f02f600b4a1f80c9065e0c8e0ad855715fd05be0368039064608dca1f812f019200b40c484eb1b7a427c8ac90211e5a373c7e0980702b205bc101956d230913ae0c4806d005a00e41918237025e03242758c8519063a7c78a844d24d2601c0b785b704063cbc12686c889d706240368039064608dca1f812f019213ac037844d07aa49a4c0383c9033212ac27d8cbb1e9205bc2fe8fc316ca100ca9782271f1e05641a5966889f708dc0979807040650fc21c91e909f634743f944fb80de11340cc8237025e34c403f44eb80720c8c036802d031208dc85844e3805a3ac40888557292208021e0c55717c90d460af897507ea1fca191c0390aca04bc1918ed70782424a191c06d00720d44772943f09c6401c39a81590645138e2b2812f078308fc1e04413808e5b4c7e043c1976a4f545544351831200e403683510782104a25bc74f0811104e1218bad07b61cccb75950087830f042b2812f019253440ac88cd111208fc209442d885a53a47ce442d91f653a47df4413976a2aa457684c502fa53a491a8f9c878350fc1e08eaf28f23aa21e0c565287e04bc28f83c0881b0934bbb43c184862ed455484c5175a48d404883db200a1a3c2d7833e86a301b40c4802d0072032408883c118ea3a6c78a845f063e222444788871e3a49344ae88d906a10f0601c80c900da50fc016832f02220df60ac87f2865f3d147ff96d51d6107ae0f5915a8543443c77e81112bcd062603680390aca06220d1c55715d506261218557176901b6068806d210d04ee1ed9547065e55da036c06d1db903c62269269109a2d92046c7c70f9620dcad9813a80db01b401c842d02ae023426f8934811b10b4036803902d6055c2b2877307021f1c3e5878f0f2a02349c681e5096d02360b587730aca0e043e387950f96055c1e08bef011a03be226804b025e073c0d393fb2b66040c37e947a811b1dcc2b283810f8e1e543e5815707822fbc01580c9054257cc27581a301de00d407896c504ce49dc09a808d0312529420685f92ae90a8601582a106fa056c209912e8997418c0ad8fd8854345b40ad82a0885b01b401c86ed08590d361a6916c896f56cc627432f8956129c2e585d106f60cbcb9f442d807201b401580c9025e10b421284b7089a49a4c0385fd16c912de2ce8f6f01521fa48d484b5a45242ba242d7d920b110b6851952311ed104e8a5852b1f65103e0ad88d280db01b484343cd88464bcca9041e58aca068c09796c4827f03247bf943f1fea135c09f409b8eae0e2c26b809b108221c444b865882ef1d3c6e1416f825e01fa09fc43f00c604bc0bd81cf031a04fc00293a280db01b476e416ba87e030a03fd4870f2201bc2b283d5300e49d459e947f09560dea036d0c102ee00e4064806d02d601fc7d98fbb0c5605bc8cd8b4d0902108c7cd83711eb905be0649097090a03242b280a90fe2152cb2e874f277a5b0caee8f9a80ff00e40bb806d02d605bc1e6889b23d21604101804b025e2e1cc03807f099607921e6d16d23362d342408423082505be84b816f02b20a84315824d088a0ef48dc8001014e258c3f883212f310a86a1f901a82df01b40b5856501521fc42a5895d11b205bc126965d23ae179413a416f889a45b426f952f1b8a01bc2268199277a44dc9cb9177053e551a0b5c0c902de3eec0b5840f212e0e042b280a90fe2152cb2e874f0f8e04bc0bd81cf15322bfc2a082a082df05bc0ad943f1fd105be0b59097070211342b280a90fe2152c46c816f079a5974b6891d6879b05ac84b83810aca0f3480d43d98c0e52021e6cdc500de11340cc812f02f6073c0c681a7035a48fc9fd801522ee1b5c835416f91b213ac0d185490f02475c861416b889a057c3ab80a90fe21fbc2a591dd2cbe50fc80d84d70a1212042439137025e0f54934955f0bfa601a036c0c902d605bc84b806d1f66466c5a68481084648d47cd406d870215940368157079a1dd43e38781025e55940c690c3088a475c46c949e879b45b41e6914a80db0e042b280a9070e0f34036916d031a137c208919b030655941ec854482df03240b78fb3085a12160ac84fa885b159426f80c91f7602a43f8854b2cba1d3c21691ff1f3510b691a840989025b0a08cc4df0346529cb0d81192d9505be064816f02b2102411b96e0881350fc1be416f8aca032405487e9235221bc1c3922922da137c20491ff02dd1026a8b9235097612dc54b43878fd246a43f888d912ba10220b5c0c905f20e1c0b5840f82b613ea1c3c3810aca05ac0ad943f20360f34804416b8aca03240b580a907020e1c861416b82d6099c8618a3915e105be89b816f224510268a98d911b2a) (ReplayFast.packedGroup 6 0x6340af832e8277057c09d4337805a0cdc7d78f1b2f0a417a19bc02d027631d47638e9b09ee1a9478e413b8eae0cda095c223025659b419c412b84460d8cb75812b0eae04ea095d6eb281a04ac24a4363ac523b9219cc4131e590cde023895f0fe504ee40c813a844703441114323889a55da15ac04b0e1109be3f886390fd1088e85180c9044609bc01a8f1f090e1abc79286a51e4e18ac1b88ec884df00d411186a50d5e58a48b5916d1f66418c2cb889a84473b74b1482b4842f54443f691f504de5fea101c2031eba41ac11190368407080c7dd8fa708ce3eda101c2032fb2085a18fd0591eba14ac835426fadd609bc83442b5a25e2554831425b805a3db2112d46f0995088e8e29058842f080c1b49136840744cc8a7852b22ed07ae01690b083430cdc48683fb2536116a0cbc439086a3a820c8c04d07b105be7658f2f190213da0a7c02d0eb904eea3c8ec2825710e422f888910ca493444c850f0c920e6c79540f18fa64102046c33902061c0ca3d406d8b2e0d8a02fc24d219500d6068803480730e04840403580da00e401a802b011a03c402f8152811b017c03680350c82025401580390192023409d812b1df23bac77a8135ab3a3b02095c12b1696420a095c119086e04ac7bd80470b1504aea74888910ca04ac86f91012a12410a095d5e72105046611290e6811b00b47be8eed21b610e40238b4b05f9017e01c80350056017c04680f1884a03c2046c03900da00d4015805f005a10949c68565019204ac09a85571e2a559c26f87711dfa0464183808c826b3c7432f8e9a825701b401a805f00720246015802d019208dc030946711122334a37822280c33ec48ad84390aae068202fc03900da00d43208095005604ac09d81350aca0324097943f029e3c447868e991d5e1bb46368c7100fa3c24a3397eb0aae221c030805f17ca2b048d4809127b22df40c882170fb20ad20a7c985029e519c4448865079605bc0c4c8d100923a420b7d467111221941e597eb0002235c76f414f9d4e3ce41828ed2827701bc22681990aca04ea09ac03900da00d401580c9026a053ca338889119a54447b5414f9f4a011c5a5961f1f8504d620684392daa5c7482b412b80da00b401a802b019204ac4c28e9b1e3a3c14a3397eb11120004432949b07963c52095c06d007200d401580c9287e04ac21c840d005a44b4023949b1696456a049c24d28de47ac3f482032352024c02a91c2825700b47cc8fb11e8a2d2ca338fa9292e2222077c5d1044e04d4c03407f9b3607aa01ac06d007204bc0b78d17006a08dc0778ef12206353401690eb00de11341ea9269300e01fc1e485fd09562d94201952f27f6440492d904281df01b401c803502de06240978565070205ec0e781ad034e419c68b832302a500d601c816f00da032401a80ef02563bdc8728f872206011cb64412b825e15940bd8381039e0634064812b1dd63bc412d8e9482570324097856502f60e040e781ad034e0634833815302563dec86f8775257e486cb73412b81921f4c7aa8d17089a4fec0a7903681df13cc097856502f60e040e781ad034e06348338d1700960324095806f089a03bc9fd87cb0f9204dc3b7854128f60f3c19c88df0be62ee4b148bdc825700b47be8c2f21b500d60b78d17007250fc097806d019242040cb80351dee43947c391031ab63fec016843909be05f40ac90f1292a11343f688cd2a5e47d4444929f08ba120426284c30256040c54d93fb2b6500d60cb803902de01b476a80c9210200d47bd82ed8fa63d5201ac31f287e10e401a837d1fe100d621c806f089a06642b28d17025e012c023814f246a206492995910902130c2c084c505da5b0c7c893a909be05f43b1876d080a54bc095810302021b9c9fd95b3006a15fc55c83bf15690c7e01690db21d6011c18f959121e5065e0b7806d0192065c77b90e52bfa3e1a0cbc16f007201b4a1f98490192065c7758e951d5a0bee2438524832f420405487ef23ba155cb1482011fe105be036803902de065c17d802d025e15940bd8381039e06b40d39067046e1b7c19190b085f704bc2b2817b0702073c0d681a7031a419c36f943f01920bec191c06f089a0f54c0393fb07921504a3f42fb805a3b6c01682fb06463d1217dc02d08723f9c155c15b247e0014496419780da05bc0bd812f007203242b28381039e06340cb82ab05f63a94787825b1e590bee2b2838120ce10b4097817b039e06b436f81a7089a4fec17d877523364afc2409235228a415439a97d922910bee2b29067025e073c0d686df031a03240778fc1026e0bec8c2442d805a04bc2b2817b0702073c0c680c922b244ac12d8fae85570324155842d1d321256a3c8e90885b15941c09067019204bc0bd81cf031a10b40d686df034e11349fd806f009610e427d877523360bbc95f87c7090212544d1872d0a82024c15d83cf115a28dc786833f1d8913ee2b29067025e073c0d686df034e11349fd80ef1e123cac09b953b2f9510b60168f151d363c1412dd19b0872096a155c12f0aca05ec1c081cf035a069c83386df00960324155806f089a4fec21684fb0eea466c17792bf0f8e12544d1872d0a82024c15d83cf115a2b9c6048c03097e2b1227dcf9d11f63efa216c565070204bc0bd81cf031a10e4a4f88d9085a1dd48cd92bf0f8e12043c091d7246a)))) (q (q (ReplayFast.packedGroup 6 0xc030938d054e046417c8e9c854f04640018061271a034495782a722960ae478942a780c2000c95780d102324e3484b82a71e4e3c7c1668f24854f425c153916b22f2057c1b742a7a12e0ae46d58da922da48a413783bd0151096e0168faf06a23ea2030c003006a046435f829f00c1087e0168f8c80c3087c08c80d104b6185401684390d8a018210fc003006a046435f821f053f1dc42b5825389265b0a10fcf6f0232087c0688f231e264714793421f869a425c0af80a90fd246a425a90c2823300d4001808f01a2000c0158119043e1e1402680d104a506863ab85570341094e0168f151dfa3c6caf4855711122264926812f0c49077e8d4886f0a3a545c2db849b03be5e7210fc1190f3504d63ff939c823300d4015811100060464047802d212a00b409a821f22b104d601683512161046601a80030232023e2b5812f037608dc9538493197e05f455896c302061edc0479261054d046685d90970146057c05487e90fde21bc8ee8119102e25d43ab848107f6095c262802b006a04bc11f8aa50f5e2ab208cc02b1f7245441a7929d22e1000e064830501a2000a078c43329b9000e09a80350d5e04d400180f102323bdc0168eed290e3b04b0b8ef8823304642758252823303c400181191d2a3bc421c831f2935046607880030232614c7c04119808e03c409a800308720bf4a43811906465d0c14f4323b0a6440a078c0031dde03c487d42ed8c964f82129c135006a1abc129429fb0a6410a129c00304a60bb477b829f1d810bb602382ed2da63e1a176c0472da60bb214fce950872539a129c003210204d477790fb04a643d4023800321f600d4352856b21fa18ac4b184b72469094e023815f0eae02ac40487ef07f6477494a41358006420c068832304a60a7c0018ef5005604d477c432384a60a7c00180d11d2a3bd477b84392aa60c7e0248ec0853f0a7c182c00321050b1e21b8f88853f000c1298047211a5b4c47d85b300563e1a129c003210d023e04781ce84071024a4c414f81a21852025c43508e1000e06882031db203241018f6b040600d40a78253053e000c35790ad205a5f648544003806a053c101800301a2094c14f86bf047a0b1c025429f8056521c855902d24b642a2129d0a30407053c064820304a6034475f4253806a03440648edd053e094c0688c571d263b9c27b86af1dc90a7ea4382539d7e3b8c1828e92840700d414f86af04a6080c02380a7063e3d4c81d903919ba336413742c78ad60f6c0c1841123360e043ba95472aee11cc5d583450bfe172c38591990f890a7e1298203000600d435f856b0ee210a4b0d829f1ea640ec7e8824d16965b9c0c99034853f011ca3787ed23ea4c34bc28f7484a7080c0a794870056094a101c0c9029e000c01a892304061abc10bcf6f217e40c4bec90c2840700d414f86be829f080c0a780d10c2a1e6c0a7c0c9029e000c10b832f058d085e0a78003006a1a94357829e829f053c101c2112145053e06882030192053c76e42038192011c101802d11c1080e101802b042d0ad62aa914280970f6c15a804b0c060c8a197c6af00690c7e02396d528f256447e742c7808e029c3f691f525ea011c0888814854309bca37429f806a0a8414f83db082255dc30182b4853f0f6c03780350ad60224163844d09be1e241e4952f053d0b1e01a804b87b601bc025812f02fa217c15a93750c060dd4b7c42a1aa221fb48fa97fb2a221fa48d4831f0b2e45442708fb884a75b54b6c418980761b840eb400381a2032400181892149088e21c846309a60db4443418980063b64111800304a606247d284371281094e1118003005a00ac85581891f32521c7d0925b1eb106260018905044504ee053807f8fd246a43f888d912ba366403f9158825709bc05340038256000c0bd8223006a00b40c48f1502763a7c21c8f2b24aa3b2a0c4c2230256000c0bd8035031204ec0e6c02d02dd04ee097804b00de04ea0c4c12b000605ec1118381031200ac0e68fc31f7e56747af41cd825e10e4bc29073049a0734b738fdb031a064c0e7856520d90626b77833882df0cbc7d4412b800605ec097804b044600d40b78253005626140c482c700de04ac09dc2b507b6180c19b412b844605bc0018253005626140c4817b0702117ca188985025e0734617818d039e159409592551d5204ec9c38ecc84a705bc001817b025e012c111803504a61a94150806f056a0f6cb5b8337aaee5be422694f706ea2694080425397ba094c21c84951d49094e129845e854300b478d8c751d363c7427b8ec680070a8476f82a1000600ac1118047066e56447e14337adaa088a197c02d2f0a416a150c003006a1abc15042c7805a15f476342a1800600ac111816f130a0a84b0281cd09024a4474842a18542495476185051d510a8678085051d710736b0297b109021d620b7d853044504ee769824d1d2104ae79882c71e71000e097804b044600d4016812b000605bc037948707b60ad442f8603067255dcb7c8431089a0dd49ba81570fe604ea0b7c111085e3c5209dc16f1d3d000e095812f0096088c01a81cd00de521c1ed82b510be180c37b95772df210c4226837526ea055cb14813b213e000c84d413b8276141475d413b8eae04ec3dc85830b86199c34f41cd8256088c01682a1065e073409d84e2865f088c01a97b1066e) (q (ReplayFast.packedGroup 6 0x43ec87a8f7f008a0e2c20780ab24f61a940f290fd1fea135c192402180420054030806900fe07942b28381019204bc0bd81cd039e0634382808e804303240108003002a4e3403f80350d4a026a010c003002a4e3404b8069019200d4a1f80211f723d747d98f4702b6135cb9087e92d021a947dd402180d201ac030817b025e000c00a83e1271a013401a808900de0e042b281cf034e06b411394c7004204ca034c01500fe034404880930236024c0018015271a0344048807f00d6032401680688127000c00a938d00fe01840688035009a0f84064806b101a0244049816501120392049c12f01de024c0e640ef805a096cc1c8f5a812700b409d80ef22c2024c82e40ef805a1554111861c8123005403f806b000603249c680d101223bbc7928f131e3e3c8474e8f270716134c23a4091800600549c6806b019201fc04b809121d243ec82090f521fa43dc31580452b8e5302048c003002a4e34035807f0122026e8a890591f4e0e1ca374091800600549c68061006a01ac03f83e101120e2c0488fb51f723ecc2698726812301bc1ad80910fd208940544091a35248a40fa406f8e1a37246e08cff18220a82035c0350d4a0052034cf171e2a3a6c78d82231e390056030817b025e00d41c0800300d615940e7801500de0f542269807079206442a087c50ee601a435f406b800600540ff802b01350056035814f002901ae01a806b0d7e000c04d8015000600d403586bf01a20244001803500d61afc00a802d101a149c15f40e582c61a72035c00300c200d401586ff00d601a6037844f033201a2035c0c9002a00b4015806101a201ac2b28d6d02de00b40bd823d1fce056c0d1408f805a3d6c7eb84390555022e12285b72f3901ae01680d10752049c13e802d0ece457200ac0350006034400a808b1e2601ac0724069889e49a42e9868307aa01bc93a8381009a02240ff97950aca129c201967724da1664034814705ea0a32045c0c9210e00d403586bf0006005404d9153229e12147d3406b80d600ac00a8061006a0e04001804d011242f42b2879108a642bc03783d524ea49a40cc85d3094e15ecbca926d080e59dc3e2803b03720644010406b80560054001851f03fe42ba00ac0d11dba0324045806b002a43dc7fa800300c203bc87a85650702023a077c4231699023e030815b027d022e03580151fea13f47bf4015842e018400186ff002901ae843800300c201ac00a821680d7108c3794015819201841c0812f02f601ac04790bd0aca073c0c6802b011603bc7dc8fb31eba00547a340ef869e4f7cc0184ca81173edc21f808a811f079485e406b80c200d4035808f0a9e1eec28f817b025e0ecc3cc84a10a3e066c07784fd1f66056c54a8afd098e4e92077cf470b5a3f62047c06b00c205ec097802b0702073c0c6843b0116023c27e8fb91f663d7400ac6d7002a48fa047c51f0336404cbdd8f4681173edc8b482ab202d01ae0018061076600d428f812f00560e0402680892e321e6414e808b0a9e1774035818d011e134c85d408f894210ec297930b11423ee47ae881d041a1644003406b81d657d40bd81332c0a58dc0b8840b082a4974a24806b023e0754196408b825e0134b8c95b32c0a03acafa817b02660ecc28f87992c6e073c0ce85dd155e022c19681d1011e51240ea82d2811f370436b8cfe80c30324047806100ff000c9c6948700fd0186001808f006a0184072c6bf013710945b285a1025e601c08c81be80c301848408003011e00ac01a844f24d21a0c166408f8006026c95780030136023c01a829f0d7d026e0688061210e03c40168eed06361fca047c0030136023c01a409b81a201840158165013600b484090eb0636068204dc02b00c203943c88d6d0aca059484080031efe43d4874816b1dde3fd404c80630eae10fc26b809b0c52077c46387e9112e193405585092046160400284812786546c438967707ee4f42072c06102ca03bc030802d01c903be84090f521f643dc2678eee81cb03d4876406180c2039400183d500de00d421186d5156e0a9c15c922f00fe122c49a85a1038249bc3a992692df2269422681b281cb000c03083d500de039410f807f80060f54026803501121afc03f9807025a05fc38d85f701de2d941d783ff0806551ca97920c82ff0f5403792692df226940bf40e58006018401a802b089e49a434182cd07aa01bc097926f167a521cb04844f24d2174c068804d03fe5e5411585652cee0ba40c681b501fe03947f19099247e3b5a166c3d500de04bc9378191167a521cb04844f24d2174c06881ff04865e549c4822b0aca59dc0a382e9036a0c2457142b9884648bc24583d5156e01bc03f85f7300e5be4096870e854f000c211922f0916124436a806f009a00d40449487089e49a40cc856b0d02174c34192a10dce00bc01887630e9a0d64ae787c4843f4e342128b65025e06fc2d0926f023311343a9926880ff180c307926907fe2d92030c00300c24abc001806102324e34153807f0222034410f425b8aaa281210fc21f271a01f412d8e9f1d4e253c2ab96a52cbd01fe957938d02220344016813b00fe44746b491170cc252a209dc02d22ca3c6c8ac824d0aae602203fc02d00fe3c7463a8f150cc25e4203fc02d06a204ec8ad807f000202a41de91c2854f000c03082a705724abc7d942b981a2) (ReplayFast.packedGroup 6 0x38d200bc09301ea035404986d3002e378408d8459005638fc0f68e1c802f1b4c04980611c76009400b92a7197e05f405e8dfb013e11446998654817b03347054025802e4a6411b80cd1c1a3824703862b29d6222492682b31bf1005e00b81bb02fa02f4720814306fe08cc3be80251755050e11b81bb087206642a790d908ba01144438e211c1e54c471540bd846e05f49538493183637cc0a185a90b4201a441683750c65005e9538581253206ec11b80171c7e006692d8e1c802f10e404c8c19182a37c46ee8df51bde15540c984dd0c5653aca148889111e221c00c8011002e0e3492683f70faa46a443e80bd02925bcc298852f04a2093c39b8677094608720d9c5551cf906b66d3818683474a9c2c0971281270354066809280e7137c211809f1046115c22c919312b600a400e807325620eac1d88a0107da53243068e970fe21a4c23f854b0a720f32049c09303663daa049c0610126068c0d6802d1eda06ce29981a2835b1164369811b005606b40d98f77046e116401581bb219e52f47f641b38da6046c0d68237036614cc01f925b2e4e3d820d9c6d302363dd421c803f1bae43320d6c45900564324863925b2065068e0308ed9019a068a0d3c02d1e2e15549fc888723524a1c5d2818d1ec63ac20d1cedf046e065c22f888723523b840d18ba51d25068e0dd8eaa833b3a8c0ce8eb930823cc2049c093215a0686b9d8ed8812703340494143884608cc3be8183028506762aa8f3081270184049819d046e07aa0cec09300c206740d08061012608dc0d181a7218e488c81941a7afba43220d1c19d03463dc47bc84df0c56519c44488cd249a4aac0ab80e4834714cc0cec2371dbd024e049802d1eda0d5c2aa84b90c29024e030809303390686b9d8f7881cb108c24992a7272a146a049c1a101ca068c7538ea10aaa18ac2b592a704a616043a780928347012c2b58385197e015c1e9845f1112221c92691a9016e063402b94770846068c0d38ba51d99069e04c817d039e04845b88009100a5974a20962e83470104911957316e23cc46488c8d03d20b840918555240a2f641428ba681cb068476f4025884a32fc24992a72e6e615c2de802501c906760ce90c90096117c44391a91eee433c55d8ba526dd0666249817d254e47fc0348f950b5216844168029033106760ce81a180965d7a0cec29f1dbd066e2aa918683231554799417f8aaa45f2097c5550b0501860308e3100c2054c0978061210504be030817f025d024e049846482ff03140bf41898e024ab20b1c45100ea499499181a50372058a0bfd663111223345008ed481ef0a8c08183a3091e125ca2492a10c1203da0b7c05305b505ae1c0926d0685046602985cb07a617dc2b28119075a51243c79676827f4f4c22880751a66027c13282bb03fa04fa0b2cc8f2549058e0298375143e12ba0a7c45100ea027c9e9814f26c65bfca4696e3079d053e02986372f560f3c1ba8147a7c600ea09fc3cf06ea1a2a09dc45100ea4d24475832d03ee0d7a097c061025e3d9c48d86d300de19bc09d808f9aae3554047412f80c23d9c030891b027e04bc1e98c0f0b021d6c17f908e825f04bc846413f92365fc4846813ba44640a2099c439058d04be81492231ecd04b61c584d7012e18ac1fe82f727de235443885bb28564e0c33c800d09361e042ec40f5805a38da030c061019a04b2077c0532f020aec15e842501ea03ba096c0d5020f37846fd88ed1c3901ae01483ce80d3014cadb958927e6041a030c06900d60182010c749004101ae066806a81eb014c1ba8189095d03be1e785db0af21c8204dc48f095d024e941864480d7035407a806b01365cec74980ef07a6015c0498c6b18ce3b0c02094772ae62dc4091838527fa1aec5e94127891e4ea208fd34325a9046602983d3075e0eac9d487b12ced03d607a809b00d60464749806b07a60dfc02b8c5b18ae3afc35d804128ee55cc5b88bd3049e083c091920482330f4cc3281190d7615941e041198c5640d404b97350d7628b204dc09b01eb5cec74980ef81de3b8a04dc06b2fba3b94bee8f7701ea026cbee943f219d03d601f85532341026e97d8fec81271d0caf4406b80d600b406a8eda80c3033403480d50136024c69e80611da6018464a80570872010419a40f1805a42e2049c06101aa046436980930da603c407a811b889e0f4c68f84a8812700b402b84392446533422f8ec718aa3b341228887089e46a405b8ba500a6063475492d501d6059c20a84ef0d5a1a5c34a87930bae174c94280928233035436980ef01e203d4354845307a64e9c2e68d1f0956129cc2e8691235e1e5c1108e970c4503d60168c7518f20cc476340f1991a324404740efa4463afa072c2cb0619026e06a86b31d25024ea2481008123084c976408f866240da03fcfb100563eba037c3d3181e167c66a8427013a4e9c11a882305bd01a606a80691db101ae21b837680d338d40668068809b116402640699ed60186af68a00809b00ac85640218e96106a00ac6a50025000e0018015255e008201ac3810eea31242b587c50e3220b2010c021002a01fc06886150f360086010801500fe00d4026802d21d501360348061002a07942b2838100fe0084064803501e204bc0bd81cf031a00b47be82ab1fe500d601080690192005403f8003271a018401a904121d2))) (q (ReplayFast.packedGroup 6 0x209c02b950f11120854103820b0fae5c3caa78043073e40e42c3824b00ae0264021838919ba40d440d8801174a120c0e987cf0035009601181732e1e553c240808f08b209b40128173008600b43c681730046293421c845f110e46a4943818d0242015ca3b970f2a9e1204047845904da031c1cc80e302ea3294a7881790202159402780e92d46073c1f78b3d06f505d602188d700bd013e027817482e705cc0c294790f050616011808f08b209b4af241758b9a02742b286a525ae4c040de82e482e71164047802304da1eca084ce41011f116401581091c8605cc0c28173031605d40cb808f02120a1c6fd8e11049a56fca75419782e6062c0ce81091c79062e0848e3b0212251470e4175818a05ce22c802b0212390cb5e81091bc101fe062807e82bb00b422c802b21710556062802d2f0e3db2084c459005605cc0c5804b02aa05740c081750046010c22c802b08be0424a4c418b82aa06740ae4173818a0552084c4811112222c40e9221021240ea0aac15502ea05ca084c20b2a9604240424175808610dc0d3815c82e711642dc415d82ba05cc0ba802282e705cc0aa804308b200ac062961f1e5d05ce0aa843700860314b4d415582e600b422c802b02aa42e20b9c1730316010cb69923509020554214845900565b1c7c88fc88317008c50088cd11121fb49109235090241bc2c081551a6605cc1368641012a11640158399011a214c2328435098a2c14446918882eb10dcbc3804329363dc20b9c15502bb1164320836503a9055602195908287050c31888450cfa19ec39c856f10f5050e38887130cfd04ce21c81328273155c0d94133886a381a058c4e502e617a2047c08f0046005c058813901aa055445981328273023c06a80231c66023c01180171bc2050c22c80cd051200ac09c414382b2384209cc2411c8502c604780d5016104ce1448de08163008c6f080b10046005c09c808e8163023c06a8017004602c4a1f8de108b200ac1c7949504822334741960f1d1102c60478023002e384422c802b0266050c6fa80470161050e06682411bda0bec6ed41339c2e056c0ae8de481630b3c741408f804638c2046c28f0162043a012d75b2bc9008e0128459002e050c063808d00860e64369856b0316060404781970026526422f8cb10902221c2c0919b02ea520ca29851723521db4099882d00460054c3896eb208d008e22c81df0d7e172c11d857f004631a2099cca71aa62e94667408f88b2031c02186d32eb6120404781332931062e0128459002e050caf24067872e11cc26f856b08a61e243c8885508f6062c3b68066831711cc6b6879108a64afc3e083830dfa39c40c541df88b2031c01690f11efa077c8794153879e18041e44143804a116401581530286023400b8043034f15ac3b88202833b137c0c0893482a71bb404640b189be10a422a809f083618dc089802b1a12129c1b39379254a0994a9c81fd0dfa0b7c35c86af0c4102360128153211100e601c92be809f05e402785cd07321e441c086a525ae133495f81b9011a02c20cbc459087210d4168415386ca005a0a1c437086a442a012c0cd01aa0092047d75b0abe137c2298789011e48e2012c01703ca009422c82890056012c42940259d2607940a98017004a015c0cb804308be5264443848123523b84997827e804b005c0a981e50286065c02181e92aa606749088024828707940cb8153002e07b40d38153002e1b4c0fa86a90ad60e1483383f1089e050c1228729252623bc20c841502fa123412a41f59e6a140401241ed83be07a67998191285a06340c9963a83cb054c00b81e516960a220f2ce9302a6005c2af81e4804b10e4a169529004a4a1a0f2c17d0872010c52694990242120426281032d860ccca1641df8c5610dca33888f11b2490c44391a90086554cb0b8057104e29343eb9477250e042c1708251049e20920ead0c90056432a0e6c71904d5054e06a801708b2054c0158353019a005c0e68edf032e576a0e6cedf02a6005c2ab848725961b1c4344153819a005c0a981cd21965d6402195db009650fc21e8f50839b054c00b8043130a08220a9c437002e214c00b8edf086e576a0a1c0572372512c02b804324ce46e4012c4c52ca21fda00bc017004a38c2047c42b013a17ac31d81810abe4f3c2538396804b005c8418025018a023a012c143002e023c012815308b200ac0e68ef7140208dc4668da12211073676a8e7b14021fc4466854b111208dc22f83f5086a191c8228591220d06fe50088cd11121fc42a592a70b0251aa0a1c025011e005c0a1802d1dda5cec8794199b03232fa0a1c237253234cc228809f0da632fc953819902fa195207ac451013e137ca428d33286e54e2049cd0907a64c542e8826506ce0a3a047c017012600947b38459028600ac01686d3011e43c405e910d208e015c21c84590056010410991d3174248840c6888b10aa53ac884408f828619bc016808f1a8e350c198903e811f10e40a180f50da602f421c866f013a2fe4b8b808f08be488c44390452352166a0a1c02d028643cc0d181bf21e1050e0a19299033206fe68d81868333116435f80128287050c26f879f211d050e04e844d09be521409980f58f9a117a05ec42310c24e9c1e9801d004e1c741d592b10469024e00b891a80c3060cb00402580c2422400bc0170126) (q (ReplayFast.packedGroup 6 0x4c35288a908bd01fe00d801704da008c3208459002901ce051973b00ce013404f80230036005c0d5807f0196108c26f828f021e17ac30d86292d5e01cc03897b481972804466888901961dec12296af00aa4d42065c02d2cc6416a03fca01119a222401686412cc601ac0868b4d22b5019e22c801b002e09b4071973b00ce013473d8a01119a2224baf8465086a155c94c917e80cf006c00b8a01119a222468482450ef65cec00d801704da013473d9663012641ca026c01b005a428400d8ed90046006c00b804d00ce006c50088cd111253a4baf84351f3d019eb9d8a01119a222413694e92ebe11940868cab1f4a36342a7874f2cc63e7426f86a500ce144a026c01b1db2008c00d801704da0134baf864108b20054ab0404d809a008c00d80171a1228043f8895d048a09d446688890c8209b4baf8465021a36343a7807f0b9a41d203fc54f0aae44f426f828f169a586ca6f8837222a08fc065404d80360682011c02d009a008c71b406b88b20444baf404d805a008c02690b680bf1d54452404d803600b40118459005601ac026805f035a44b2035c01b002e00b401184590056017c8ad804d20c21164016896700fd017e02680230036055400b404d80460574011802d2e763b6a011c06b0046017c14f804c80bf017c01180ed08b200ac02697f11c8610dc00d80171bf6093400d80171c3a05d471f40ed8046017c0838e3a812b10e4706406b8046390202fc0c500460254720804d028e05fc02f80f5009a1164015801b002e09b409d80ed048a01aa076c459005601d4228809f0036005c136813b01de05ec699926502c6558c0dc875f079e07e407681032b662ae2035c06b021505fe22c802b01ea3424122806b00be55a4085c01b002e042c6f88ddf02eb0834b20410b8fe62054022970c80bf03d408581390036005c1368239045a1164015807508a2017c12292652ac606f40b7d3b1174d042e07a845900563424122805f80d6017c71d40f5afba0132035c01b002e10dc6fa8e2f038647aa02fc01b002e09b422f9641111217b446695930ea237c2026c01b1c69008e02680f500d6017c01180950036005c08598051eee05bc69d90390232535486792212d2505beac690d682330274398410b809a4a64035c05f004601ac7bb90d3244640e2035c04d01ea017c011801b002e3ddc04a806f2f0e042a02fc04d01ea017c02882d90302061c249879f00d21c7438d840b00d502be1df854280bf008c22c801b002e00ac02680f52fe2601402882d902de046402f8f710aae598c444888f111622643ea9221010a02bc4f981750902131c95e8c1282eb3dcc3da8f68815f006c00b84590056017c02680f52fe2008c22680ae80bf017c12682c0815f1164015801b002e0464136822d300a3dc42ab9663111e222c3ea9221010a04942b28b5d024202bc2c083a50bea131c5b540af96fa006c00b809d16f22c6c4f980af0ca619741b58ad926c62e040e786f1064214fc4ea8b8282df008c22c801b002e00ac02680f52fe260140b78175009659020bac01b002e09b4011822d04ce60142b28557165105be00d80171ee2015cc3041199eea093486a40f588b2006c00b826d01c6008e06280228077595430d4023809a05bc03a811910c200ec00d801701ea1144136823d300a08b437f856b1636427c00d801704da08b4c02819b03225d7c9a7803f140210d4007911b0fe241dc0118821063905ce10c897c82df013403a811910c200ec00d801701ea1144136823d300a08b40b984651636223c48a9562823300ec00d801704da116408c81658d7e053e136823d300a08b4590411981ea05bc02640f58076013407a801b002e3424122807510c2434c4b88ee481eb116400d801704da342401d823d01ea059435f9805164103d601d801b002e09b411e81ab009a34cc1e9931507a6025408c8bac8077031407a804d012a00ec22c802b08a234cc04f814f03323334baf8f2e829f05d40a3cd3308a2027c0cc403b82fe03d402680950036005c136822d300a1164279802b00ea114401d848f01da16d41e78ceb02c503b624b848f0056014cad483a500ea0cb40a7403b80a601d42288d33013e56dc2d0803b079e0dd40a38162807756dc0298425013e15ec8ca803b2646558c07693c70c122b5a0a7c425013e11446999379083600ac03a80ef029e13c4b7f872d079e18243a28259291e558cbb487c4829f053c0b1417f81ea013404a972f07a6549c23984590036005c136802b1a66114416440f5818a03d20bac4372ebe3b7a07ac095009a03d400d80171a12091422c802b1dce40ec44a97dd21a903d607a801b002e342412281751dbe1dec8194175af22006c00b8d09048a223c4ae8889119a2804ac78ebe811b5d7c4b89561048a3422026c01b011a42ac00d804d002e11640158108809b006c026801b106a005a046c0c500360254855801b08b200ac04681a12ac23c4415a9842811b11640158d330036005c136808d0036005c684824502ea598ca33913c82eb223c4ae8889119a2804139820b1d8905ce2ab817e82173f3c83f8967230904267ac978720ad023e1058964804709b41219077041647ac37c8acc8037008c00d9660804b173422792ef299e12ba011c1090037008c0b9808f004a006a027c4ff2069006e526843908be221c8d492870216) (ReplayFast.packedGroup 6 0x21416e83f307ea10d44af82450692003402c805b0c8e499468487770b1a06346bd8d7f200602940a487eb296e0c8448089bc8077006c0198a01119a222400a800b007653ac89f403b80761144011801b002e00cc50088cd11121fc44ae803f002a002c22c8d090d721a14344868d102a11944af854f0e9e49e201dc01b002e00cc00a800b007602348a3403bae7600ce00a804f00363b6200ac01b002e00b400a803b0066019cab78f6c80cf0054033403b802a013c00d80170046019c10c80332ebe25c49a78431086a091402a80c103561d9a019c015009e185200ac459009e006c00b826d01c6006c00b804f006601ac10c8015048a25c4b2084351dc100560118641009e006c00b826d002a002c11e822d00d608642b58b1b0066114403a9265264606940dc807f153a12fc58c4033802a108c2288075013e013c005801b002e008c22c8d09006600ec14740338c8209b40b2401580d6006c00b8023002a25c4500975f24b6091446684351a122224b31906c802b01ac02780cb00e604bc027801b002e01ac13680cb00e6008c320845900660224035801b002e0864232888b24420214090888f12ba008c005826d045a05cc699845100ea027c027864113e60dac139824524ca4c8cab1801502c6090c84e8be101ee1d7a039c66f0016006c00b826d045a34cc10c804f0046190428f8d090362091412f814f047a02fc04486870d0a59041398b07164e0fa41fa88310f160dec169924d121e2c4c16a82b30c921f6c765875717d901ae0118073012601ac50088cd111200fc00596d308ca155c7df4093804601cc04940cb809e002c00d8017004609b4320845902c9024e035801b002e28043f692210fd2469401f8815086a11440059805206e47ac0a28245001a49946848777031a45eca5b902480ff108c257853d04f101ce0df806b809e002c77140678016039a027c067009e01cc911810c80cf0314087804f818a01fc033806b0872024c911845f19be336c443811923525ebc02740938036005c0059805243e40da035c01b002e019c011809319423d4c651806b023253ac7b9409380163dd203fc09300e6006c00b821900fe10e4a66922308be091c4478887111625748d4922129560214819801b002e155c09280ed19d233b4c2d88572aa209da03fc0730036005c10c80c50016008c03f834b1ebe01ac232845f07ea0acc465922111065f04042407f80e60314011801b00fe005a049c0730036005c10c80c5061e024c21c94cd2446117c1238cdd19b2223c443888b12ba46a491082772956021413d95508127006c00b80231ee201fe7a9806b2cc501ce062800b0036005cc028393206d01ae44592211112207410c804106b9019e22c80230c82002c00d801704da1afc062806700d6002c011801b002e09b4320822d300a16bc5c2978715cd01ae04980678036005c005826d08b2008c32086bf002608dc062800b0036005c0118067020e519c4448887249a46a496c834b2771019e00d801704da116400580230c821afcc02822d0196008c4cd899d0aae598cb178b7d1112071c9268add09f25972026c26d045a1b3a025d3a72f6602f2005c07300fe002c22c801b002e09b4071804b001601aa025c00b009a4a6400d80170046019c039800b04da116402683d30c8208f498a85d10b6e549c699845100ea5ecc09d92652ed2558c0d2875f095e1b74a2e872b0f925adc097801582de2e52005c0ef018a01cc00d8017004609b43208459002a006c00b804b0212010410580f52ae6006c00b820b0082008c6568ca91f4a1554a75971313e659043b48889110e16242ca83490492003c005801100b25d0440e81dd09b61364a2740f58036005c7cf8b7f228503c628381e081df03bc039807e81df03d401180f1034603d406280ee81eb4a6407a40358c1600d411d40f587a63354039823500e603141e980f5181e160408585553026008a07ac04b181e160400d80170046117c444888b249a48849dc8fc929aa41e2049c01b215901ce22c80f50036005c13680e300e603d402683d300ce006c00b826d1a1239ec98a82450b6e024c00d801700465bf47698f2f04162584b31413b848a006c00b802304da190411e8265304e006c00b8023162a5bf41058ed281eb03d426f842b0036005c011826d0c82348c624823a81eb031403980f501fe043400d801704160104ab9810f80363daa086c01b205903fe2e6805100de0a6c14a817901fe06e496b40f5818a03d400d8017021a20d4084c01b0212005a086c01b002e3e9489e896720ad041e00d801720e6041c7e140f580a201cc1e98427075a160406280f50217032c86540f5ae26008a065c01b002e40ec4b38f7880e7019c00d8017005a032c03980f51d365e1c78e40f581ea10ac065802301e210dc0c0925f0e9e2cba083c041243103d603980cb01df03c400d8017005a03bc7d48b7f20b503be00d8017005a3db42ab86648197019c0168edb00e6032c00d8211013a137c229805100f6157c3c481188197032c0f540ed804611844448899249a1a8a065c07300361b0c00b4073818a01ae0168edb00cf032c051804d00ce01cc26f84230036005c0118641189201aa039c073007e029c46688890146019ca74802d2cc63ea2039c0730197006c00b8023007e029c46688890146019c136864108b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3bb40d8c447036106bea5984fd10f258e43ff9816834f05f426f89350026107c0be925f046e01546f080e10ad23b540d981a7035d06ce0098023089206c61eb9010835f3c6c01a8f04834f4b643fc88732442093422484df088a19bc0d3949d1e1e126ca898543097e1304133879d178506b6b549228834f18ac1268063245255fc3fc878110e654642a141699de62dfc766404b80963baa003c00702d1021e00380868187001c06141a3800e163a0d0c00729d906760038c388337001c61d4199800e334a0cbc007212d06560038c7c8323001c6d9418b800e36ba0c3c0071a5106160038cf882ff001c67e4175800e45d20b9c0071cf105be003915082cb001c860415d800e45c20aac00722d1053e0038e748293001c72d4147800e44d209dc007226504e60038d748267001c87b412f800e405a08cc0071a5904460039000821f001c7f4410d800e4062085c0071fb104260038e14820f001c80440ff800e39da07bc00722dd03d60038d2681df001c84340ed800e42ba073c0072145039600390bc8197001c85f40bf800e3dba05dc007218502960038d2a812b001c8a64093800e399a046c00720b1022e003914e810b001c6cb407f800e3922039c007209d01ae003906480cf001c7134061800e40c202dc00720c501660038f2280ab0374016c0db0005008e01680d71dbe00b406b802280773a2c5bf8fca804700b40118ee2806b010c96c87f710ca4bdc2e0402381c2037401a803b1d260154011821900861fd202ad7d501ba013e6f3804b96fe3b1201dc0e101ba00d4bea841f1d2a3bac2228de30086015cc2a8ec11742020c2c9818d0fc258e443281930742224477940359daa00d46ed8e9b23763a4201ad1c51bd200ce5bf8ec6805b004c0038f6f000e034406a802d21f239dc5bf9036805b001c06880d5001e2d24843400f800e38e2005c28b04e6003c0058830804703746f0401b889a137c20d40199da23a441588dde802f001c85d4013800e3b72006c8b522b1002e40e850c800f002c22c8003000d002e06d8007800e006c0058e34800f002c011801b002e190422c802d0026003421c8019186a30dc08888f91c02027c0038e6908464ac403040078aae002c003800d003200cc47c40198032003421a83f50026001c0058023006a012c742940f1c5500d611b8019801a10e41fa8013000e002c011801900b239ec01a8e7f281e38a201ac5570033003421a8013000e002c0118035026639ec00c8e84806b002c71d8007001600ce00a873b000d003600d8017000e1164051826d01c6004c016800b001a00cc2aa85571cd65a7c7344033800e00b4005800d30723892006c013006600d4211800d013e06ac26f91970c36342201ac00b1c76155c019c0073072002c70e401582b625b2009c015005a002c00985550aae39ac11b8e6880270054005801b002e09b4011864108b200cc09c801325321afa019c557046e019a00ac0150036005c0038023001611944448887119a49348d480a701520004019815707f6134432484f9006a470c0728e04806b039474140338046002c2328889119a029c004809700650056003800b006a10dc21a8e8915ee02a400a815702b606ba01ac007005a008c005983908c2222444788cd249a257446c80a9006a0fec32386490de21d3c27c8e25009e091401d8e2e809f114403a8d092ac6013c3bb84dd1c21013e1298e7c8077006c00b802d004609ccb5585e7036d00d6011800721b2002404b800b006750a472140158b8a3a0a003c007005a002c71b40078066005401d8007001b15540058e3c800f002c0998461111e1f544ae8889103a493402a804f006a012c22783b31c7a38fc011801b002e002c6148c251c3a00342c8820d07f618a4316862f0c9a001c13986f5048a091c02d4035809e109c00d801704da008c32084590302151c00980890d7e0f4c2d58c0f0b3e00d2027c00b0272013a02dc66f0bde16dc2e3869b116e1e04452849d28f9013e011801b002e002c0998461110e46a4447895d1112207402a804f00ce309c71e8c25185203b40378e3f1c3a1644106800704ee09cc16b8349048e0dcc42d88030e82065405b404f80aa002c011801b002e38f472182231c750056019800b1bc2013c226800b0046006c00b805b09be01ac00a854f0f12027421385eb0c7609b4320822d2eb60464972808918420cfc6224015809e0054035c00b184e01ba033c00b1c75016e02780ff0016212c00a40598016155c70240158016015421c84611c3a38fc444888f249a25743ea801480ab002c6fd404f884e0274226800b0046013c26f818124be106c3a786290c92152c4479467012a117a027c00b00aa212c0058023009e38fc2c88e1c80ab002c011801b002e0f4c6078581009e155c7028e83187a02ea027c00b0046604c721403b80163782019c00b018a378200ac0230036005c2c8820d001a17bc13986290115003615980228017006c00b802d0016013c00a800d1e0a44a410c975f2ade25c49a784351f32091402a96af224d003600a801b002e00cc01f8a010fda23349108889001a00ec10c911b2ade25c494b9467010a0b746568ca90692016402d91f08077006c019800d002a002c2998fa0801b008c00d8017006628043f692210fd246943f8854b007e0054228803b0432446cbaf8971252e) (q (ReplayFast.packedGroup 6 0x8340048df30ada1ad45be4009841a111404c8591108600241fc401980aa3b04766855101ba377c96c87f910e652cc763844707a2019c00c812d8ada51ca00cc3d11d8200642db81bc80cf08b4c028b5d08da0132000c05f306a000201ece1f03c238b401e81b71135000602f80dd014a05040008067025a05bc5bf816100da42120b7c0dd02fe5f6471f412d81ba05bc70e406780ce04b45bf8067025a147c8468157808a11141098b91303e2e840ab815b031a086a0b0d1bb211904b606e812d2fb251bc7458c47188609ba096c0dd1c9e2e44728406781ba158c2228099206e019c01f81e9208e50fc31589751fa6420426b815b025a52d40bd903f0fd20f444a1884080cf107470f81e100ce38b401e83d10e790006000816102e22dfc000816102e23bd48dd806d1dd905c606e8de302e201b46f44171a38a37c20b0c1b300db0f448d1400181ba01b40008b7f01ba01b40008057045a158c222809930aa3bd477b88770c56164477683d116ba262c8e987e1249a13d2000c0dd1bc637cc0008df080db3b046ef8ed125b21ffc0f4800900da0c920a0c00700aa04440a08b7f2111050672597d91cfd04468218e2901eb00fc0f440b99c963a046208c3d025502de3478e23209a00fc08840a581c2017a03fc4452b0e1284b96406d89ae134c4288ecc80bf0184009805f000603bca3787e923524b64007405f80c2004c02f807f03da4d2c073405f802601b413686d300c2017c05c80a52fba032a052c05304da1b4c222814106fe05ec0f68057014a04640b280f5019628041e987e924f646a493980b7031a05840878b7502e1058626b815b031e0c9449c893d05024ff449b4141808a065c64e81648173036c02284450172077411981ed042608145d093ab0fc206340ad88990232043ca1f817101ca13449e496150aa224ca05cc1972f8a1fb49108205001d017e13686d30172017c07680db028204643bc80ca8283011404c800f0222043c0b2943f0c564e4c07241118716111404c84d702b652d498487e923522104339927280bf03b40cb80db001e011404c97c50fd2018c1c582910fde47743f6922110de46a40af844524e60abcaa680831602020412782510e7e127c25284bf0b7e083c9d2850b1002135402f40b983da46ec076406d800e005a01dc44501320e2c9ee9586806b1d5c011c3bb0101001e003803b14ee178c27980230ad20384036803519c602e40888b7f210a48d4500925909765c2205cc56902c2050405c933325b102e620f8ce5207e02e42ad953d09ca03fa0b0c03f207a33cc677904d035a25cc829868f2ace517c825403589e6008c070806d0ad205f453b85e3006a04445bf81a7211d050e999855b250e44240c684fd02c104465bf9082806b00fc20f8445013207ac1c49029049a4b6401a87f70ffa343443288d92ff64a7c2418489028501b606e856914ee01b470e8ce3022205fc2958e3682ff037471841119c8a3964c01922880db03742b4817d14ee0444022815d00da39020aece45186230cc0958e628223044406e8e228077001c279802301c200ec0ae803f02de07a4846934b210505be01f81e92051057601d815d01ba38fc9c08e3482bb037470e4111808e078201dc56902fa014c2498cbf254e49fcbea81bb046e47fcad38f95299600ec01f81e901fe05248dd81111a9219520a4d10721de13f47fc4111a3762e4487840ffa07e3f4c27e904480770a7c93f97d500ce4a9c2c082370376079444d803b238a39ba033d0371c3e4714712400780ce13cc0118007016a03fc5bf80ee81ff02d42f1817f030a25cc50040b58006003a003c067000e13cc01185e300ff02d40734067800e13cc011806700fa038c222806101fe052403f803f04264d2c5d0818d03423d8c0884149885205f4b008481246a039a07fc1d30512077a033c00709e6008c0f68003029203fc9c0806680ff02d409d400789e6008c9538007255e4d9494c859f0b4e05740ce81f6800f05bc211849309e6008c222807f00fa00fc0d181e917423e440dd8007026501fe0b78423092611147c881bb0006053c084807f0346064c126940082df4a9c279802304da1b4c0fa92af26ca4a642cf85a703ee057695385810846124c7c881bb1016057408684fd02dd07de2118493033605f4416856b0a2907d6279802303da00fc2118493088a3e440dd81f503ee0a7c0ba815d305a04320fbc0571722280407b812f0a461fa20fac1bb0926108c7c8817d00a601ac085819325f20484080810306ea56cc2b58ab883db036c00741eb99e633bc81e812b20a907a6c0287f483cb391c72684fd1c25078670f8e2d1846307c09541df9722051a0eecb9102c9075606e800283a704ec1348174839f108401541c3889600aa0dfc11d095d06f62238b772f9e0074aa241b78b022b7a0d9d0371d8e4714760400b87ba169462c4001841a002c000828a80170834126800a80ab008c02a80d7002d05a65bf8e5c80ab3b7c011c0550046035c0b441a7888a0264315838923b25a2c431874f1a7e21020b4c0d5001e02fc025c0ef16fe0182019c0d501dd008e7498023002605f42b480551bc203840d38033009605a46718c7b18ee36da0b4c1ad02d1012e0d98ef2806703840b481b3009606b4019404b8ad203840be81690366107c94c8b7f009600d476841b3835e) (ReplayFast.packedGroup 6 0x158c021844b083e137c72988632ab906be01281fd03d203847768ef32aaa06bc77840259dca07f403e81e9042a09b45a191cb206e1a9c1eb8209041e00942b19301301d08560fe805703d2085c2b181f500862f741cf886d0fce085210bc1fd00fa07a410b80e104370f5c104820f0049085e0fe804303d22f741cf886d0fce015c10ac0e11d82474c77a40398e9e1d5c01c41fd83f239040fe81f92d9908462c08208841f1b44978420987ae2cf42e686a723de46d430f420782fa4a320e9c6a72fa210140e942038396071c141400daa221fa44379629001907fe87891030c4e44220fecde103f303740f441f781c207a20fad3012fa107a60f480e683d705eca5041e9802605943e9806083cb1aac09a41e1807e280410c855883bf18f40bc4135889604d20b4c86f2b56545c20a816883bb112c48e946e83b71a9c22585cd07ae0f1c34894cf264d074e22585cd056e56d20e7c121090213140ec41c38142139420d41bf8002390a0dec53b093102be0578690836f0aeca6486b683671c042ba85b0835b14d429d8ab8834f00ac2258635009e1a4421086630f8e1f042fd82f111550686374841a8163107c22580b0833b12b408b96da831f49f491541358f22158409a4185880a18f431d9449076104d6bfc982b082a21e409a854882f3014c20e83dd15be60041d541718c7a08c20b7c4e501421234a2b41698c7639c424d83b482c31b4c08d4007888e0f5c68f800680b7016c0aa815d9402272c1024141800202ea096c0dd1c79012e2b4841f08dd000600080d7028209b4025812d001d055eb2f816482a305e4c194141806600060598000825b02cc068800082570e2c16140458ad60112088c3d1037903d60e1830281bf070c45c40b9839e51d205bc1cf271d029659d802a81372d14015405fac5600aa02ac1cf0cd5013e350802a8093124466840458d5e0ab201dc0e100250066a5990b4802b000c071400989de0542003c05315be1d1caa2400180be001c04c80a50002002400c8015007601140248389090e59c406e804f28de0b14bf487e90fde16048ee8e3d09a6154452d85030c521d3c72084212c4d013e02496711c390126126844501ba0f7c71a4045809201140278b7f0a56037405c803d1cd1013e06e804e809341b48288d011a0a011c0959071035a416c01ec56d19c500ee02a803b01ba00f4b388de080773b14b3880dd1bbd0056003805f014a000400480191daa422401d9083002a111c1eb812d088a121c8478389008a18ac2cb82ec802b0054841403bac5240f200ac045002a422a00cc04901ba006404d803a809303740249083205242349a58e30809308b402a8ef330aa3bd47608eeb090e15442c9856d16f257fc5b540158c4e4212004c001014a017c003851f0ac6002400a80dd009202dcb14804720662dfc29580b919c639a205bc24d088a013c05b804528de0f7c3f4815d2352338c9148e58816f388c01f81eb19c602da027c16920a1012602a804f090e59c46ef8049058a37cc67194fb073a49048e140158012017c00080a5000e037400a9083211250fca9f8fe0802b158c222809900aa3bac6f1838900ae4b2c43191a910de50fc75684d7108218ac77b8ce31dda147433991b880130004052805f000e002406e8019002a026e04d8b7f270238fa04dc24d088a5f641ef8e60802b044407a8e23002a203a00cc22d00aa006401e8b7f090e0b146f88df3041a164c35a8b6d2bfe2e1200ccec5090e006201ecb7f1bcd0066762903728b6377a004c001014a017c00380dd0012006401e943f013654fc709934b1ff1026e72290e30f423fc201ed0df22024d2c7254019a08640f4005c80f02b62442004cef51d823bac2908de28003029402f8007088a026400080090032026c12680dd007a05040ab84d30aa251bc1ef87e90fde46a496e836d23ba470c9ec8011031a296c31480df00161ac4240936d2ee5037e70c8c4d1896014c06f92d482af0374599804516fe02e20a0c24d088a0f7c71e403d9666093422283df0079037e23b8ade8137017c00c8007014a000400486d301ba026c845908902822ccc269809901be421404c93930c56423a06fce471ca25a0406f409b87ba107482190451c3e339c269855100ae00fc1718fd300a62b7c1d593b70e8e411c12b90808033017c05280010012111400c824d01ba00ecbec83df1c7d01fe08e809a807703d470e4019800e017c052800100121074337908901ba08b400c844707a255f4069908b0aa200ec718908d04262d742368b628077387c02b803f05c6014c7e983ab014211cc0df40198032055c2698551007642142a88445094201fcac394b31c9d01fe269887110ea233445197c50a5a42043c0856d0d6a1dcc83d403b888a40dc70f903f007601fcac3867513e9055e72690ed208a46ec8834019a9ae0064269815702c243c45c890ee82c3111404c929d03b621e431587e7221a08147284157a06e411c539903e803339348228157220d002602a8019001203740b08b33028253ec0b78185238648cc0b8418596fe37a20b8c4d3071652cc23a8df282df2dfc6f7416180122ccc02a8ef3001203746f180991dee18ac9c98eed0283111c033c56d2015002600c805501ba08b40048b7f045a0024c2a8ef30aa215b477a8b5d07a246ec77640099bde378c6f884d30aa2))) (q (ReplayFast.packedGroup 6 0x52d43f687ef2442477404086c70775010e11b80168077014c0b495ab0b4e0612012c43f0716026442086292b550066059801900fa038c0098019001235b4006896f0e9e010c02d8a0124b21fbc8ee83ba803307b405a400d801208dc00540098012433c0058019083a112c00680570012009405886a707ba4aa402580e10a9e00ec22180570132012425094b310ea21e445187e70ffe4d84122806309a614b40b7939280c7440caa59070809343c49a8905e80773c6c76887bd1ded009600c800d0012009401d80e10092219c8b14049a16e52cc43c87e709620814823403b80123b92012c00b012600660048164801b002400680dd1c810036004802d02e5002600580250076036c00680090032015c0248a010fda4884aa590348093178c02486a70da6354c876904503be0772024c001012a04cc0c8818b087e280492c83df0fe21fa409281230496091c2a5886f1036147445d83b88013003406d803b0016110c0318a0107be1fa412291a910de2e9455d94b3031a0124225841d0d4e0f74237804b0a9e42c426982571fce1a9c2008d2500124252024c0630076036c0244063801a002c031844b00cd0026004817880c7009405a400d80760094006908b00c607848664063804a003400cc12d0006053a006c0db007600340318a0103c21fa4437801880c7009401d80db001a022c22180dd1c6e018c25083b711e221c205ece3709fa3842045c003001e28040f087e92d12022a006c0db0076009400580bd0222003407f886721dd03fe2a884d304ae420401f805705c605742a884d30ada0e0407f903f1c3654dc090858481ff3fcc70d953702f65612006c6d3001a35648808109029100360ae800d02ba410a006c6ab0ada112c36980b304c6003407f411182fe02f2084c44b0ad2003206dc00b0126009405ec1d5105100ee00580130896019c01d40b18b9a044201dcee11dc600ec26980130ada02f406d80250896154435580b11bc208645be892909662ffc2508eda8163110c04c8de31dda530c09580b12539036e06e8012817b002c04980128077002c009844b00761a9c1ee804b1dbd00ee770800b0026037401d80931dbe004c2b4800b08960094355822d254e124c029817d04a6514c0ce920f0f3a157455e4093883a02361e897da8077112c6f68c1b182e15a40068ddd007613f46f4403b87a24d02002c4d308862e940c987f70ff62e8444c88a3000a0804298869912ad0096070803b00160094072826d0da6046c0f6804994021fa443794b301d90096072803b03da015c0128a010fd21fb4437922129660514045821301190096012803b03da015c01f82e300861ab422780250aa2134c01d81ed04ae065c221826d0da6002c02980eb2c6e57d450083df0fd209148d484011576063496a841509da1a5413885d328924a14923402581c2005c01d826d0da6002c01280bd01b6012465f92a70926014c0be8611033a49642b588dc8093024c0cd814f254e06ec2d3859f021220b42b8854f23fd00960f680250376002a012c043004a03dc0ae806a808704bc0ae810a804b4ccc5d2400d88460284a2b81c30c760122005c00b2156002c00681f903ee07a401286a700850096005800d03f207a4012814b035e158c6b681f51c6a015c01f8a010fda1fbc91091dd256a07947ff83bb006a1d3c6e1910e835f052c005800d03f207dc0128e351ada28043f791dd0fda488492c81af1fe200e41dd41af807e015c6b6925903c240141dd80350e9e370c889414b8016052c852800d001607e40f480250ac6107cbe88e3514021fa489090a08297002c00681f903ee010a012c00d001600940fc814b214d05be3148b8e8297428494e8871119a280471a40b190ea18a445186eb0a590096006800b03d202cc01280a781c2074cada801d0b9a0f5c2258202804b42a407080dd1c6a07840124043808638d40f090a880873914871802582ba40f2006ced9001707a40fe8025001a002c0588043014e48d492c96290fd2120425d886f2a2e081c85840b180ae02c40a593310fc250fcaa58fdd2a7e41c20a5c5630086107c26f97d12a7a1f84c0294d2816302cc144816e801707a400680b303fa009414480b10016050e0f290f0801702c405982890fa6002c2ad903e816302cc14480b1287e3fec0a1953f2205050e2b1841f2fa2411c9a5910c816302cc14487d30162002e00590428163158c058400d83fa00940f4814b028606bc00681ff22be4cdc83b41ffa6662e9455d818d1ec63f7499b900e835f010c3e980a7246a4964b1487e9090212ec8d4886f2a2e417482d8ba50ad2107ca2b8fd6828702cc1448043035e43c40ff843f028506be3e9903f208a03fcaaa94b3208621c42b4841f2f59052e05981fd004a0a24021807d03d2052c99887e129a6086cc02416f80fa1f4c5a19037042241ba0a5c0b303fa0094144807d03d2052c823934b043644320a5c0b305121f4c0a596292085052e2b480b1883e5f44b75906e804b07f402b81e9004a06bc058816f1da23c6caa5814b0fbe4484796416f8ac6010c2258b43239640dc76386a73022218c965839d1d96120410340b183fa06bc01281e908963b948e58c5518a63b1c766955509fa3b2c7548569083e02c4b1b816e835f07a40d78563004a07f40fb8eed04123bc4965886310de1aacc1542099dda) (q (ReplayFast.packedGroup 6 0x3c9ab80ec8037028c0cb807508a2005c11c815f101e039cbee8003001e0184077820b019608b456686f912e1005604f817d254e32fc9b283ed08a21952005c0a70ac6074a004c563301d0016599805308420f4422397d3075a123c11693c71312044c00d40018016002402b8005000200549a8903a802b000400280152121002e00580050002035c773401581c2002a004c0150011006e02983d1088e5f4c069957d00fd005606e800b800a0502004c1bf000b001400a8005003600ac22580090166016c9f480e1001618d4015844b27d2017c1e8804f0842198c2d481b70e59006e002802b0896038402786350166012400d80050ec21dc43b9802b001201cc02f83d10896038431a801d0382007c9b180a5074a024200fc0651572059c424401d803600143b8877300560024039805f07a2037422593e901c2013c31a801d0142007c5378029203a407c0498a61017a154410c808b03ce42c2014c0991295007e0178068803b006c002802b001201cc06e80b3003a00ac04e809a803b00ac02f83d10c6a112c9b187610ee6013ca6c83a7074a01ec9e3847d00d1006e0048005009e18d4015844b29b2108405980b90cc65dcc03980e100be03741e883a7074a08b400d8417014a263c28981c10101006e9b1807b0cae019401d87ca80130014004801581ae00aa004c005005602cc004801b002a007c0178009000a00ac210804f0c6a198c37d805b00be1844c288b6f25c604140be95fe802b001401580090166005400dc56d00be0384021800a802b00ac21086350896106c02786630df600549f8805b01c2017c308985100a22dbc08181670e290056027802b0172112c070804b008600a2004c0050c6a00ac05980090036038400e841700290076002801b0cd200ac21086350896106c2b1804f301e0cec3c88137034e0e0c0e281c900de5a3200dc005003a00ac004844b01c2006c02780310722009cada8417014218d4a6c80b300661dcc3b887610ed607ec04a8077090229bc03c81c10472246203bc417003e00bc03b81c1014b07640528a4509922482052c1cf098624c203bd1cf00ee1b9a04ac7a305d501e60508079012a154480e809992a612f44a440958132022e78a8eb509fa3ca203cc0a1129627dc5258a0d203a1284189831080ef040408b9358806700ac2258421009e18d433187cb060e01e200ec0050056002400d80272b6a007c0178469038e072c0808a6f109d006e00280730056108431a844b083600240ed806500ee006c0378ab9039204c409481c10c121c8c070804f29b202cc01987730ed61e4c00e84f10dca4a142e78695039a07c407c862104721604195909b011615445da408ba14a206477f401d8372070402786350056112ca6c8095003a47541c8401b8ee20012004c005009e18d4015844b084200242b1980f01ba0fac00d84170f2202ba00dc02b0ac6013c210980f01ba0fac07086350896536420d801b014a01bc05881bd213a0bcc1e1808a816306b412e40a58c6a013c01584210896158cc0780dd07d6006c03c86628117427455e808b25090276070977c813348d48524009800a01dc03980b30056017c06e83eb01c21dcc3b58008812b06e494286e30039024e8408093309205647fb4093b0923bc2048c2390135022ec3186d280ef00140398635009e00ac210844b0cc601dc03c4081ae52251c57c40798f960e041c181c503924fcc971810308361c1c9f840778056038402780b905de08e2039c05b000901be38193f080b715b40154051809e00ac210980f0f22002c0d340498f220bac09b40438056108402786350c0a184406f879d0cc500ee0e48ab880670bac3e440298472013c01584210c6a198cbed80dd07d615b4070844b07021f2c37d85b108d61cb200ed343052e0532005c76b0056112c02786350f3a1cb4052927d2f910026015844b009e18d411c809b036616c435b86e104e1001600480d702ca001406b8008800b002404e80050052109c411800b00ae114c019801d00c204640c3806f01da552c3ef86a50075007602b8453300a0184065859123a61f843f28791249a25743ea864704e60244314816c802b114c352879111ce063c685400581ca0024014801502a2005402480290012010c0058057000a0ca403087bd01d9001602b807d0002068c0658061002e04640c3954b0b2215443ef8005236221bc08781d1296603ac19680ed2bea01e400e4049802a03ba021c029002a0024249805103020e54634402981ce002400580d501de472c030401581aa0022006d6eb02761644039400b8012034400740098016002400a856300c6016c014800d03ca458a006c077001a0124021803f00ae002c00a80090ac6018c02d8029287e08640a287e1119a4ce480794b522b101de00580150012158c031805b005203840a14063883a5f5a02dc009002a50fc00680290086012401f805701c21aac09a805b1402078492c87ed0fde455c806922123ba00d41dd81772231016e01f8ff321d600e4a5a87ed0fde008e91091dd0045012600a8009005203740f28e368087002400a802903ca3b6a014c00b00120054012c41d00330f44bcb40158166006400a401d803a00a42f0807680330064004800b03da004ca1f8a010fd2010c02b826d02c21b4c3548453009205c4012803b09ae0662024c03f020e) (ReplayFast.packedGroup 6 0x5e22084d3002e02e201cc0170131008e08480570d6a00cc007809b021a028c02b8039021201542b6802280ab024c04880ad012900e627980390005010e3a7833d0a0500e602b8b33001e0434051803f017249149654035800201fa019c4f301c2000a012c00100a10086010830c801f044c0074015802a0102011c44707a2476a00cc04f001310842b380058ee20442000c001006602e4019810d01460304a1f880f021a028c0ad80da800301c401980c900e203740198113000200940028009015a026a004c00500e2006400480dd022601740118024800b01c406e80190226009407d8033001210742b18449000a010c05d807707a208b4c0291db02164d6a002c033012201c4224856300320f448ed808901f6000468f80dd0226009410c8004804b01c400c80fb006600940368078804b00cc07d80710032002405e8001013a037408991bb0161000603880190ac6017c1e8804f0c6a015406e8113007e00cc00480c10f220cec1f181a701ea0004adb874f0b6e02ac24087e90fde21bc8ee850907e6135caa680d080474d4481b401980e2158c01a806301ba03ec0608033287e00640ad835501a60094065401980e200d4a1f80190ac6107406e80fb018200cc03480e501a600fc35594bf00720f44a5a80790fda1fbc02e802280d302a43f8895d00e200d42b180630d561e4403491e704ee09141b5890328fe06d4114406980e2158c01a803300de03740318069041a02ba037c0a90fda488403880350ac6018c20e8033004a52fc1e88077300a2f5a012c033021e01c40128034803301c42b1803500c6107406e80fb006603c4080806f003e00fc05587ed244212c400c80f880df0304019815b287e029a01ac08700e603ec0388563018200cc07e809d14021fb4910943f01aa00d406f983500de086458285c902420634a5c4035818200cc50087ef23ba1fb4910807109ae056c3ab8509090200fc01a805d2fa6038a07ec073287e03f40388a010fe2152c9dc8581083a0f449ad40fd806603f404880c1007e28043f4809700e200ccb60968109ae60d406540fd8182025c07d80710066034c03c84d72e5660d405e407380e20374019807281f7038403840c18066030401740c981ae028a060c0330182028c06b8070818300cc038841f046e3e4424092350171021e019805680e30104019c0cf019a01c40cb84550066000c2b281ab24e2031411c923b010e07240e283830f521eb41739373062d021e22a8033019e000c06681ab018a01c40cb856524e248ec11c8087018203ec0be91c68183033401980cf000654e4063823701cd021e043885d03821e7428882e680e306ac01980cf000603140c187750702466cab385292ac900ce47284e7035600cc2b2941c806700cc038807524ed00ce0d5809f2d5e00cc06084df232e108c30d40c1813e00cc0298617287e045c0d580c5019a033c01596af04be58c4064845511ce15943c8840309ce5a8c1bc9285297208fc061811b0246512408e83ad0182484c08c87c08183027c019805303561594b518617022e033c01580cd018a58c4b57825f250a52e411f819708aa50fc06080c920ea08b40d18b11159a2c9418c8315038a03f45cd411d874a15dc2ba811d0e1d048e9568e97045a068c58b8b1b098a2a7208dc99303121dfa08cc4150c0a06f41f6411789d22392079c0f30e4900ce06780cd005600ca089c0cf00e50446a8889bb0fda10548fa83e50cc5043e99c80908183570c18683610181043606b80408097112c025410ba7ca196c327897926c502166998084821313cc001400180020f9a083c001285d04160008cc88207000466241018002382a07fc0011f8103e60008fae81e300047c340e980023e02072c0011bf9038e0008fb081bf00047cb40db80023cfa06ac0011ea1034e0008f4081a300047a240cb80023d3205fc0011e9502f60008f848177000466140b980023daa05ac0011f5102ce0008cb2816300047aa40af800237e2053c0011e9d02960008fbe81470004749409d80023e2204dc0011ef102660008f7a812b00047b3409380023dd2048c0011ed9022e0008faa810300047c1407f80023dca03dc0011f8d01e60008f7c80ef00047d64073800237ea037c0011f9901a60008e0880cb00047b2405b80023d6a02bc0011eed01460008f6080930004657404380023302001c0010005010600080be8077000401580028063260c331402f80023dc2004c6b108420f7400440298202040c07496e8803f00047e5401b82be2b3a001c0bf019a000a00bc097071256949654003802e007c014801b0006003c05d80ef0066014c50087ed244200ecbbf819f2ad24cf41498301081600bc018403b94021fb4910817b000600ec01880a3047a00cc029817b013e34cc14c83d3262a549c2bd85d10b960f140938d0906be05aa01dc6bf034608b456e815b021a042c5c8812e8067031c0734029803e00a4077402f827e1dda014c003001e00a40178a010fda488401884512fba032c4b882450eee043a017c029007e000ca5a87ed244200bc018c0612ef603b2017d7dd0346032c4b892cf0b9100a650087ed23ea4b2c073401b8036005c00f80bb032e000c01481f302e500a60cb815f007e02ac3f8854b02ad006e00d801f818a004a00ec20b0082488440f80f08037000c00d806101de)))) (q (q (ReplayFast.packedGroup 5 0x1544b94402386262c4200fc0170479006e0be8044803303140034017819a001a008c55109a600fc989400b819e001a004c09f000f005c007800100fe04340518867000e002404940078122002c00386350082076cada8027016d001e04880110012010400580dd000e00f405240118012024400580410ad2338c0494009802202e402080250011004600880090082002c086801901450026004809b003602e401784870016043405180470c6a010422584210002008c00f874f23c615449c08050803f002c02786350082043405184210061006e0208011003602d41e88035002e03a4005804f0bc60134007401b8016004431a80410896108400b800f0002008c00d83d10116154400f80e100f1007e08680a3003e1604047805a803f002c08680a3009e18d402084212b6e198c2408042803701043c3800a8023026c004c035001219bc0ea80108013002c14f80410016043405186b50011002e005804100665f5400d80f914ee007c93f800f00720004070807b01e252cc98284b0804b5f54048401b801600cc9538581008249fc007803914021fc42a5864d0e9e15a4129400b8082032402080dd0172002c019801b020e0a240208025036201e2012c0010102219c007400b8172010406e801b006600e4136800f14021fa443780490096472c007801b004a52cc81b80410016016a025c00f0082007c353804b07ae03e4a59800100f5012601c800f14021fc42a587e9246a120c244848120de0e240208001013615a40be935300925b0c3a7965d0206041403d81e3014d01260208569083e5774a2b403981920102019c033005d006e01980410172006c01c80fe8037010406e80b9001e01240be804101ae028c00d80f126a60192024c0410073035c47d80a2806701040648033006b0384020403380aa010401980dd001d00ce019807d000e2804000807b008210743f4886f2966023407c4033802e003c00380950082112c20e8a010fd21fb44379221006600d4bed806707a201da01acbd72966082c012403394021fbc8ee87ed244200fc88d933904322c144b882dd01060d240008041083a5f6c1e8808b009202cc26985512a560d1caf1402389a2134c26b841b014202fa00dc04101b20a24051401781ba0102004c009017100460178007806a008c04d810d014618ac007801709e6000c011809b000e0434051862b001e28043f8854b0c8e160404b87e914b600443f69221027a60140a240078136110426980230c560434051800f007e025c27980030066345c01c85510256006c03c908100ae5f4c0038481022a034a02bc0bd172202c2011c10d0146008c02ad6290171) (q (ReplayFast.packedGroup 4 0x7601d800d807a00b400a80170019005602380ec801b018400c802d001e00dc006805307de2c540be801500b24d4c09d401580a6020c073859316be196c5b1400d80fa00542c092a707de0034011806c802b01f401b8065003a20cc00a83ef16be16bc011c02b000201da00ac0370032011c00392a7092606ec020801502fa1b34566919b04ee0c2c01181968083011c003801f00c60102009c0190025020e474806c81030174073406d80ba051a023c019008e1532035c035023d011e016800f0002011c433806a808f00b4007946f0fd21fb443792212ef600b400780012966011a01cc06d0071002600480f2804300240104007810a001a03fc009034101ee5ac800680f3058c0034077ab52001a03ac777000d01cebb4800680e323ac0034017802e068a037ce7b000d01b600481ee80d300241e24067a62a001a032c299000d018e004973880bf549c003405d800e005c063405b802e4f4a02bd265000d0156ab1800680a35564003404fa646001a026c75f000d012e22b80068093002420d4047802e04ca022c261000d010e12f80068083005c11c403f802e090a01ec01701dd00e600b822e806f005c1164035833e001a019c1a5000d00c60d48006805f1144003402780ea001a012c017045a009426284bf16d1009600b800f006e) (ReplayFast.packedGroup 3 0x216c5f44013808e001c00a805300ca006400680030022010c0229285001205ec014848f006e0e8c24b8e710096000400e807100fe0e0400f8342802300240bd803700a600540328027001a000c0258001008e001c03c807500ae01cc84e80310372013401482a3004500260298015004e00640068003009600740168001032e00fc008807900ea015c02a8073009e0f3c06181b9054a2b8c5498aeb00120092008c19700320074016800f001a004c122807b018600444b8803c802300b4007800102aa05d407b8757002100de0298015001a000c000806700be014459e81d700d1008e24b848f074639c4010807f0681))) (q (ReplayFast.packedGroup 2 0xac001817d0012011c0038db6801b0024bee802b0272006c0014009803a01740738019001a000c025866f003a00b40078047000e014c00a8065006e0024187817b0022011402192850052125c1d183a50026008401a80eb00d65c640f580390ba6005c00f95b3064e2a745898b1f163a2c8c58381250552) (q (ReplayFast.packedGroup 1 0x2494c808102fa00240008027005e00140a980070066016c02b400788524c6c257865108f20122002c00d003200ac0018429000e06542b58004800f) (ReplayFast.packedGroup 0 0xb008e03b40048001005601bc04040018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39138 : (runProg 6 (evenMask 217) (s39138,get4 s39138 0) p39138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h36 h38 h44 h56 h72 h74 h80 h82 h85 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s39138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3403,Z7354,(R u1 Z3 1)⟩,⟨Z985,Z4502,Z985,Z985⟩,⟨(R u101 Z1890 101),Z5820,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2679,Z6739,Z2679,Z2679⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3666,(R (R Z7567 u21 21) u85 85),(R (R Z163 u8 8) u36 36)⟩,⟨(R u72 Z1239 72),Z4700,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2117,Z6077,Z2117,Z2117⟩,⟨Z2833,Z6871,Z2833,Z2833⟩⟩,⟨⟨(R u74 Z507 74),Z3879,Z7674,(R u74 Z507 74)⟩,⟨Z1476,(R Z5187 u56 56),Z1476,Z1476⟩,⟨Z2348,(R Z6377 u82 82),Z2348,Z2348⟩,⟨(R u121 Z2977 121),Z6988,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4267,Z7837,(R u80 Z712 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5401,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨Z2541,Z6552,Z2541,Z2541⟩,⟨Z3211,Z7112,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3495,Z7385,(R u65 Z21 65)⟩,⟨Z1022,(R Z4560 u36 36),Z1022,Z1022⟩,⟨(R u101 Z1934 101),(R Z5974 u82 82),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2695,(R Z6795 u82 82),Z2695,Z2695⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3752,(R (R Z7588 u21 21) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1330 u10 10),(R Z4948 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2175 44),(R (R Z6118 u21 21) u85 85),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2888,Z6896,Z2888,Z2888⟩⟩,⟨⟨Z565,Z4086,Z7730,Z565⟩,⟨Z1516,(R (R Z5323 u22 22) u56 56),Z1516,Z1516⟩,⟨Z2388,(R (R Z6410 u21 21) u85 85),Z2388,Z2388⟩,⟨(R u44 Z3066 44),Z7011,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z753 80),Z4301,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1737 u38 38),(R Z5443 u22 22),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2573,Z6586,Z2573,Z2573⟩,⟨(R u128 Z3293 128),Z7133,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R Z7504 u82 82),(R u1 Z38 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4604,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1972 37),Z6007,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2753,(R (R Z6815 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨Z352,Z3794,(R (R Z7609 u21 21) u85 85),Z352⟩,⟨(R u91 Z1383 91),(R Z5038 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2233 44),Z6154,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2916 57),(R Z6947 u82 82),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z639,(R Z4150 u36 36),Z7760,Z639⟩,⟨Z1549,(R Z5353 u36 36),Z1549,Z1549⟩,⟨Z2427,Z6454,Z2427,Z2427⟩,⟨(R u121 Z3137 121),Z7056,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4352 u22 22),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1800,(R Z5568 u56 56),Z1800,Z1800⟩,⟨Z2616,Z6620,Z2616,Z2616⟩,⟨(R u128 Z3311 128),Z7160,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z7537 u82 82),(R u1 Z100 1)⟩,⟨Z1194,(R Z4658 u56 56),Z1194,Z1194⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6054,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2798,Z6844,Z2798,Z2798⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3835,Z7647,(R u80 (R u72 Z399 72) 80)⟩,⟨(R u27 Z1402 27),Z5086,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),(R Z6353 u82 82),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2942 121),(R (R Z6966 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4206,Z7789,(R (R Z692 u10 10) u16 16)⟩,⟨(R u91 Z1591 91),(R Z5377 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u128 Z2469 128),Z6488,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R u128 Z3186 128),(R Z7090 u82 82),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4432 u36 36),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1860,(R Z5765 u36 36),Z1860,Z1860⟩,⟨Z2646,(R (R Z6718 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3352,(R (R Z7320 u21 21) u85 85),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3437,Z7362,(R u1 Z7 1)⟩,⟨Z1000,Z4512,Z1000,Z1000⟩,⟨(R u101 Z1894 101),(R Z5839 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2683,Z6744,Z2683,Z2683⟩⟩,⟨⟨(R u72 Z173 72),Z3690,(R (R Z7572 u21 21) u85 85),(R u72 Z173 72)⟩,⟨Z1249,(R Z4716 u56 56),Z1249,Z1249⟩,⟨(R u44 Z2131 44),Z6082,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2845,Z6876,Z2845,Z2845⟩⟩,⟨⟨(R u74 Z511 74),Z3883,Z7679,(R u74 Z511 74)⟩,⟨Z1496,(R Z5204 u56 56),Z1496,Z1496⟩,⟨(R Z2354 u38 38),(R Z6382 u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2981 121),Z6995,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4274 u36 36),Z7844,(R u74 Z716 74)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5408 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2548,Z6560,Z2548,Z2548⟩,⟨(R Z3235 u64 64),Z7116,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3539,(R (R (R Z7489 u21 21) u82 82) u85 85),(R u65 Z25 65)⟩,⟨(R Z1036 u82 82),(R (R Z4573 u36 36) u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1939 101),(R (R Z5979 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2700,(R Z6800 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z3763,(R (R Z7593 u21 21) u85 85),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u27 Z1364 27),(R (R Z4962 u22 22) u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2211,Z6129,Z2211,Z2211⟩,⟨Z2892,(R Z6918 u82 82),Z2892,Z2892⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4096,Z7737,(R u80 (R u74 Z592 74) 80)⟩,⟨Z1531,Z5333,Z1531,Z1531⟩,⟨Z2398,(R (R Z6418 u21 21) u85 85),Z2398,Z2398⟩,⟨Z3093,Z7022,Z3093,Z3093⟩⟩,⟨⟨(R u80 Z758 80),Z4305,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1759,(R (R Z5460 u22 22) u56 56),Z1759,Z1759⟩,⟨Z2584,Z6605,Z2584,Z2584⟩,⟨(R u128 Z3297 128),Z7139,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R Z7510 u82 82),(R u1 Z45 1)⟩,⟨Z1155,Z4614,Z1155,Z1155⟩,⟨(R u101 Z1986 101),Z6016,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6821,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3811,(R (R Z7620 u21 21) u85 85),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u91 Z1388 91),(R Z5069 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2242 44),Z6159,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2929 57),(R Z6951 u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z644,Z4158,Z7766,Z644⟩,⟨(R u27 Z1558 27),Z5360,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2432,Z6460,Z2432,Z2432⟩,⟨(R u121 Z3149 121),Z7062,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z4356 u22 22) u56 56),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1813,(R Z5648 u56 56),Z1813,Z1813⟩,⟨Z2621,Z6624,Z2621,Z2621⟩,⟨(R u128 Z3315 128),Z7165,(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,(R Z7543 u82 82),(R u65 Z115 65)⟩,⟨(R Z1198 u85 85),Z4666,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u72 Z2055 72),Z6058,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2803,Z6850,Z2803,Z2803⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3858,Z7652,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1422 91),(R (R Z5092 u22 22) u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2316 101),(R Z6357 u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2946,Z6971,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z699 80),Z4226,Z7804,(R u80 Z699 80)⟩,⟨(R u91 Z1598 91),Z5382,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u80 Z2476 80),Z6497,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3194,(R (R Z7096 u21 21) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R u27 Z941 27),Z4452,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1867,(R Z5774 u36 36),Z1867,Z1867⟩,⟨Z2656,Z6722,Z2656,Z2656⟩,⟨Z3372,(R (R Z7324 u21 21) u85 85),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3451,Z7368,(R u1 Z11 1)⟩,⟨Z1004,Z4532,Z1004,Z1004⟩,⟨(R u101 Z1898 101),Z5922,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2687,(R (R Z6766 u21 21) u85 85),Z2687,Z2687⟩⟩,⟨⟨(R u72 Z186 72),Z3696,(R (R Z7576 u21 21) u85 85),(R u72 Z186 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4904,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2160,Z6087,Z2160,Z2160⟩,⟨Z2853,(R Z6887 u82 82),Z2853,Z2853⟩⟩,⟨⟨(R u27 Z524 27),(R Z3914 u22 22),Z7691,(R u27 Z524 27)⟩,⟨Z1501,(R Z5315 u22 22),Z1501,Z1501⟩,⟨Z2374,(R Z6394 u82 82),Z2374,Z2374⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6999,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z738,Z4284,Z738,Z738⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5416,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2554,Z6569,Z2554,Z2554⟩,⟨(R u128 Z3245 128),Z7123,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R (R (R Z7493 u21 21) u82 82) u85 85),(R u65 Z29 65)⟩,⟨(R Z1041 u82 82),(R Z4578 u36 36),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1958,Z5989,Z1958,Z1958⟩,⟨(R u37 Z2712 37),(R (R Z6806 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z298,Z3776,(R (R Z7599 u21 21) u85 85),Z298⟩,⟨(R u27 Z1371 27),(R Z5014 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2220 u108 108),Z6134,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2897,Z6923,Z2897,Z2897⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4110,Z7743,(R u80 (R u74 Z603 74) 80)⟩,⟨Z1537,Z5341,Z1537,Z1537⟩,⟨Z2406,(R (R Z6426 u21 21) u85 85),Z2406,Z2406⟩,⟨(R u57 Z3106 57),Z7027,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,(R Z4316 u22 22),Z770,Z770⟩,⟨Z1763,(R Z5478 u22 22),Z1763,Z1763⟩,⟨(R Z2591 u82 82),Z6610,(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨(R u128 Z3302 128),Z7143,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R Z7525 u82 82),(R u65 Z68 65)⟩,⟨Z1168,Z4628,Z1168,Z1168⟩,⟨(R u101 Z1997 101),Z6030,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2781,Z6826,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3817,(R (R Z7625 u21 21) u85 85),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1392 91),Z5076,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,Z6250,Z2276,Z2276⟩,⟨(R u121 Z2933 121),(R Z6956 u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z668,(R Z4176 u56 56),Z7773,Z668⟩,⟨(R u27 Z1566 27),Z5366,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2436 44),Z6475,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3166,Z7066,Z3166,Z3166⟩⟩,⟨⟨Z830,(R Z4368 u22 22),Z830,Z830⟩,⟨Z1845,(R Z5710 u36 36),Z1845,Z1845⟩,⟨Z2630,Z6674,Z2630,Z2630⟩,⟨Z3321,(R (R (R Z7307 u21 21) u82 82) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R Z7554 u82 82),(R u65 Z125 65)⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4680 u56 56),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u57 Z2074 57),Z6063,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2817,Z6854,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z450 65),Z3862,Z7657,(R u65 Z450 65)⟩,⟨(R u91 Z1427 91),(R Z5111 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2325,(R Z6362 u82 82),Z2325,Z2325⟩,⟨(R u57 Z2951 57),Z6976,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4242,Z7809,(R u74 Z703 74)⟩,⟨(R Z1628 u64 64),Z5388,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u57 Z2499 57),Z6534,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u128 Z3198 128),(R (R Z7101 u21 21) u85 85),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u91 Z967 91),Z4468,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1878 37),(R Z5780 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2671 u36 36),Z6727,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3378,Z7333,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3465,Z7374,(R u1 Z17 1)⟩,⟨Z1008,Z4548,Z1008,Z1008⟩,⟨(R u101 Z1903 101),Z5955,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2691,Z6776,Z2691,Z2691⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3743,(R (R Z7582 u21 21) u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4917 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2164 u108 108),(R Z6113 u82 82),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2857,Z6891,Z2857,Z2857⟩⟩,⟨⟨(R u91 Z554 91),(R Z4062 u22 22),Z7701,(R u91 Z554 91)⟩,⟨Z1507,(R Z5319 u22 22),Z1507,Z1507⟩,⟨Z2379,(R (R Z6403 u21 21) u85 85),Z2379,Z2379⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7005,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4296,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1712,(R Z5431 u22 22),Z1712,Z1712⟩,⟨Z2563,Z6577,Z2563,Z2563⟩,⟨Z3257,Z7128,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3563,(R (R (R Z7498 u21 21) u82 82) u85 85),(R u65 Z33 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4592,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1962 37),Z5998,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 Z2734 101),(R (R Z6810 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3787,(R (R Z7603 u21 21) u85 85),(R Z323 u8 8)⟩,⟨(R u91 Z1379 91),Z5022,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2226 44),Z6140,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u128 Z2902 128),Z6928,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z619,(R Z4131 u22 22),Z7754,Z619⟩,⟨Z1544,Z5349,Z1544,Z1544⟩,⟨Z2414,(R (R Z6438 u21 21) u85 85),Z2414,Z2414⟩,⟨(R u57 Z3117 57),Z7032,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z4332 u22 22) u36 36),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z1788 u36 36),(R (R Z5495 u22 22) u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2597,Z6616,Z2597,Z2597⟩,⟨(R u128 Z3306 128),Z7149,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R Z7531 u82 82),(R u1 Z90 1)⟩,⟨Z1181,Z4648,Z1181,Z1181⟩,⟨Z2011,(R (R Z6050 u21 21) u85 85),Z2011,Z2011⟩,⟨Z2790,Z6839,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z395 72),Z3824,Z7637,(R u72 Z395 72)⟩,⟨(R u27 Z1398 27),Z5081,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2287 37),(R (R (R Z6349 u21 21) u82 82) u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2938 121),(R (R Z6961 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z679,Z4184,Z7784,Z679⟩,⟨(R u91 Z1580 91),Z5372,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6480,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3179 u64 64),(R Z7085 u82 82),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z887,Z4404,Z887,Z887⟩,⟨Z1851,(R Z5734 u56 56),Z1851,Z1851⟩,⟨Z2641,Z6704,Z2641,Z2641⟩,⟨Z3337,(R Z7312 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R Z7559 u82 82),(R u65 Z130 65)⟩,⟨(R u72 Z1230 72),Z4688,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u121 Z2102 121),Z6067,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2827 u56 56),Z6860,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u74 Z499 74),Z3873,Z7663,(R u74 Z499 74)⟩,⟨Z1447,(R Z5161 u56 56),Z1447,Z1447⟩,⟨Z2339,(R Z6369 u82 82),Z2339,Z2339⟩,⟨(R u121 Z2973 121),Z6980,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R Z4254 u22 22),Z7815,(R u80 (R u74 Z708 74) 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5397,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u121 Z2525 121),Z6548,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3202,(R (R Z7105 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u91 Z977 91),Z4490,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),Z5789,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2675,(R Z6734 u82 82),Z2675,Z2675⟩,⟨Z3385,Z7339,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3408,Z7357,(R u1 Z4 1)⟩,⟨Z989,Z4504,Z989,Z989⟩,⟨(R u101 Z1891 101),(R Z5824 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2680,Z6740,Z2680,Z2680⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3668,(R (R Z7568 u21 21) u85 85),(R (R Z164 u8 8) u36 36)⟩,⟨(R u72 Z1241 72),Z4704,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 Z2119 44),Z6078,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2837,Z6872,Z2837,Z2837⟩⟩,⟨⟨(R u74 Z508 74),Z3880,Z7675,(R u74 Z508 74)⟩,⟨Z1483,(R Z5188 u56 56),Z1483,Z1483⟩,⟨(R Z2350 u38 38),(R Z6378 u82 82),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2978 121),Z6990,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z713 80),Z4269,Z7838,(R u80 Z713 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5402,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨Z2542,Z6554,Z2542,Z2542⟩,⟨(R Z3232 u64 64),Z7113,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3496,Z7386,(R u65 Z22 65)⟩,⟨Z1025,(R Z4564 u36 36),Z1025,Z1025⟩,⟨(R u101 Z1936 101),(R Z5975 u82 82),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2696,(R Z6796 u82 82),Z2696,Z2696⟩⟩,⟨⟨Z247,Z3754,(R (R Z7589 u21 21) u85 85),Z247⟩,⟨(R u74 Z1345 74),(R (R Z4956 u22 22) u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2177 44),(R (R Z6120 u21 21) u85 85),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z2889,Z6897,Z2889,Z2889⟩⟩,⟨⟨(R u44 Z574 44),Z4088,Z7733,(R u44 Z574 44)⟩,⟨Z1519,(R Z5324 u22 22),Z1519,Z1519⟩,⟨Z2389,(R (R Z6413 u21 21) u85 85),Z2389,Z2389⟩,⟨(R u44 Z3072 44),Z7012,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z754 80),Z4302,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1749,(R (R Z5450 u22 22) u56 56),Z1749,Z1749⟩,⟨Z2578,Z6593,Z2578,Z2578⟩,⟨(R u128 Z3294 128),Z7134,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z7506 u82 82),(R u1 Z39 1)⟩,⟨(R Z1147 u82 82),(R Z4608 u56 56),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1973 37),Z6013,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2758,(R (R Z6816 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨(R u72 Z380 72),Z3795,(R (R Z7610 u21 21) u85 85),(R u72 Z380 72)⟩,⟨(R u91 Z1384 91),Z5039,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2235 44),Z6156,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2918 57),(R Z6948 u82 82),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z640,(R Z4151 u36 36),Z7761,Z640⟩,⟨Z1550,Z5356,Z1550,Z1550⟩,⟨Z2429,Z6457,Z2429,Z2429⟩,⟨(R u121 Z3138 121),Z7057,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z815 80),(R (R Z4353 u22 22) u56 56),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1801,Z5569,Z1801,Z1801⟩,⟨Z2618,Z6621,Z2618,Z2618⟩,⟨(R u128 Z3312 128),Z7161,(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R Z7540 u82 82),(R u1 Z101 1)⟩,⟨(R Z1195 u85 85),(R Z4660 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6055,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2800,Z6845,Z2800,Z2800⟩⟩,⟨⟨(R u72 Z402 72),Z3839,Z7648,(R u72 Z402 72)⟩,⟨(R u27 Z1403 27),(R Z5089 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),(R Z6354 u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2943 121),(R (R Z6967 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4210,Z7791,(R (R Z693 u10 10) u16 16)⟩,⟨(R u91 Z1592 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u80 Z2470 80),Z6493,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u128 Z3187 128),(R Z7091 u82 82),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨(R Z908 u22 22),Z4438,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1863,(R Z5769 u36 36),Z1863,Z1863⟩,⟨Z2647,Z6719,Z2647,Z2647⟩,⟨Z3353,(R (R Z7321 u21 21) u85 85),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3441,Z7365,(R u1 Z8 1)⟩,⟨Z1001,(R Z4516 u36 36),Z1001,Z1001⟩,⟨(R u101 Z1895 101),(R Z5853 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2684,Z6745,Z2684,Z2684⟩⟩,⟨⟨(R u72 Z174 72),Z3691,(R (R Z7573 u21 21) u85 85),(R u72 Z174 72)⟩,⟨Z1254,(R Z4720 u56 56),Z1254,Z1254⟩,⟨Z2148,Z6084,Z2148,Z2148⟩,⟨Z2847,Z6878,Z2847,Z2847⟩⟩,⟨⟨(R u27 Z518 27),Z3884,Z7680,(R u27 Z518 27)⟩,⟨(R Z1498 u85 85),Z5206,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2355 u38 38),(R Z6386 u82 82),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2982 121),Z6996,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z717,(R Z4275 u36 36),Z7846,Z717⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5412 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2551,Z6562,Z2551,Z2551⟩,⟨(R Z3236 u64 64),Z7118,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3540,(R (R (R Z7490 u21 21) u82 82) u85 85),(R u65 Z26 65)⟩,⟨(R Z1037 u82 82),(R (R Z4574 u36 36) u56 56),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1940 101),Z5982,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u37 Z2703 37),(R Z6801 u82 82),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3764,(R (R Z7594 u21 21) u85 85),(R (R Z272 u22 22) u38 38)⟩,⟨(R u27 Z1365 27),(R Z4963 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2214,Z6130,Z2214,Z2214⟩,⟨(R u128 Z2893 128),(R (R Z6919 u21 21) u85 85),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u74 Z593 74),Z4098,Z7738,(R u74 Z593 74)⟩,⟨Z1533,Z5334,Z1533,Z1533⟩,⟨Z2401,(R (R Z6419 u21 21) u85 85),Z2401,Z2401⟩,⟨(R u128 Z3096 128),Z7023,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4307,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1760,(R Z5462 u22 22),Z1760,Z1760⟩,⟨Z2588,Z6607,Z2588,Z2588⟩,⟨(R u128 Z3298 128),Z7140,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3589,(R Z7512 u82 82),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1156,Z4622,Z1156,Z1156⟩,⟨(R u101 Z1987 101),Z6018,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6823,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z385 72),Z3813,(R (R Z7621 u21 21) u85 85),(R u72 Z385 72)⟩,⟨(R u91 Z1389 91),Z5070,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6162,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2930 121),(R Z6953 u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z660,Z4162,Z7770,Z660⟩,⟨(R u27 Z1559 27),Z5361,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2433,Z6464,Z2433,Z2433⟩,⟨(R u121 Z3150 121),Z7063,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z4358 u22 22),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1814,(R Z5659 u56 56),Z1814,Z1814⟩,⟨Z2623,Z6653,Z2623,Z2623⟩,⟨(R u128 Z3316 128),Z7167,(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R Z7544 u82 82),(R u65 Z116 65)⟩,⟨Z1199,Z4672,Z1199,Z1199⟩,⟨(R u72 Z2056 72),Z6059,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2804,Z6851,Z2804,Z2804⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3859,Z7654,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1423 91),(R Z5095 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),(R Z6358 u82 82),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2947 57),Z6972,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z700 80),Z4228,Z7805,(R u80 Z700 80)⟩,⟨Z1606,Z5383,Z1606,Z1606⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6510,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3195 128),(R (R Z7097 u21 21) u85 85),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u27 Z945 27),(R Z4456 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1868 u108 108),(R (R Z5775 u36 36) u56 56),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2662,Z6723,Z2662,Z2662⟩,⟨Z3373,(R (R Z7328 u21 21) u85 85),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3452,Z7371,(R u1 Z13 1)⟩,⟨Z1005,Z4536,Z1005,Z1005⟩,⟨(R u101 Z1899 101),Z5930,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2688,Z6767,Z2688,Z2688⟩⟩,⟨⟨Z191,Z3727,(R (R Z7578 u21 21) u85 85),Z191⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4906 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u74 Z2161 74),Z6094,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2854,(R (R Z6888 u21 21) u85 85),Z2854,Z2854⟩⟩,⟨⟨(R u27 Z531 27),Z3946,Z7693,(R u27 Z531 27)⟩,⟨Z1503,(R Z5316 u22 22),Z1503,Z1503⟩,⟨Z2376,(R Z6396 u82 82),Z2376,Z2376⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7001,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z739,Z4286,Z739,Z739⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5417,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2557,Z6570,Z2557,Z2557⟩,⟨(R u128 Z3246 128),Z7124,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,(R (R (R Z7495 u21 21) u82 82) u85 85),(R u65 Z30 65)⟩,⟨Z1136,(R Z4580 u36 36),Z1136,Z1136⟩,⟨(R u37 Z1959 37),Z5991,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u37 Z2714 37),(R (R Z6807 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z300,Z3780,(R (R Z7600 u21 21) u85 85),Z300⟩,⟨(R u27 Z1372 27),(R (R Z5017 u36 36) u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2221 u108 108),Z6135,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2898,Z6924,Z2898,Z2898⟩⟩,⟨⟨(R u74 Z605 74),Z4112,Z7744,(R u74 Z605 74)⟩,⟨Z1539,Z5345,Z1539,Z1539⟩,⟨Z2409,(R (R Z6429 u21 21) u85 85),Z2409,Z2409⟩,⟨(R u57 Z3110 57),Z7028,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z776,(R Z4320 u22 22),Z776,Z776⟩,⟨Z1765,(R (R Z5484 u22 22) u56 56),Z1765,Z1765⟩,⟨(R Z2592 u82 82),Z6611,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨(R u128 Z3303 128),Z7146,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3603,(R Z7526 u82 82),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1169 u21 21),Z4632,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1998 101),(R Z6046 u82 82),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2783,Z6830,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z392 72),Z3818,(R (R Z7627 u21 21) u85 85),(R u72 Z392 72)⟩,⟨(R u91 Z1393 91),Z5077,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2278 37),Z6264,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2934 121),(R Z6957 u82 82),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z669,Z4178,Z7774,Z669⟩,⟨(R u27 Z1570 27),(R Z5369 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2437,Z6476,Z2437,Z2437⟩,⟨Z3167,(R (R (R Z7082 u21 21) u82 82) u85 85),Z3167,Z3167⟩⟩,⟨⟨(R Z852 u21 21),(R Z4384 u36 36),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1847,(R (R Z5713 u36 36) u56 56),Z1847,Z1847⟩,⟨Z2632,Z6680,Z2632,Z2632⟩,⟨Z3322,(R Z7308 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R Z7555 u82 82),(R u65 Z126 65)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),Z4682,(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u121 Z2093 121),Z6064,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2819,Z6857,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z495 74),Z3864,Z7658,(R u74 Z495 74)⟩,⟨(R u91 Z1428 91),(R Z5144 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,(R Z6363 u82 82),Z2329,Z2329⟩,⟨(R u57 Z2952 57),Z6977,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4246,Z7810,(R u74 Z704 74)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5390,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2511,Z6536,Z2511,Z2511⟩,⟨(R u128 Z3199 128),(R (R Z7102 u21 21) u85 85),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u91 Z970 91),Z4470,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),(R (R Z5783 u36 36) u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6728,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3380,Z7334,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3483,Z7375,(R u1 Z18 1)⟩,⟨Z1009,Z4552,Z1009,Z1009⟩,⟨(R u101 Z1904 101),Z5956,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2692,Z6777,Z2692,Z2692⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3746,(R (R Z7583 u21 21) u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4918,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2170,(R Z6114 u82 82),Z2170,Z2170⟩,⟨Z2858,Z6892,Z2858,Z2858⟩⟩,⟨⟨(R u91 Z557 91),Z4080,Z7702,(R u91 Z557 91)⟩,⟨Z1510,(R Z5320 u22 22),Z1510,Z1510⟩,⟨Z2380,(R (R Z6404 u21 21) u85 85),Z2380,Z2380⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7006,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4297 u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5432 u22 22),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2565,Z6579,Z2565,Z2565⟩,⟨Z3263,Z7129,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,(R (R (R Z7499 u21 21) u82 82) u85 85),(R u65 Z34 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4594,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1969 37),Z6000,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2738 101),(R (R Z6812 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3789,(R (R Z7606 u21 21) u85 85),(R Z324 u8 8)⟩,⟨(R u91 Z1380 91),Z5026,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2227 44),Z6146,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u128 Z2903 128),Z6929,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z621,Z4144,Z7755,Z621⟩,⟨Z1545,Z5350,Z1545,Z1545⟩,⟨Z2420,(R (R Z6440 u21 21) u85 85),Z2420,Z2420⟩,⟨(R u57 Z3118 57),Z7034,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z810 80),(R Z4342 u22 22),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1789 u36 36),(R (R Z5503 u22 22) u56 56),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2600,Z6617,Z2600,Z2600⟩,⟨(R u128 Z3307 128),Z7150,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R Z7533 u82 82),(R u1 Z91 1)⟩,⟨Z1183,Z4650,Z1183,Z1183⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z6051 u21 21) u85 85),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2792,Z6840,Z2792,Z2792⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3825,Z7643,(R u80 (R u72 Z396 72) 80)⟩,⟨(R u27 Z1399 27),Z5082,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2290 37),(R (R (R Z6350 u21 21) u82 82) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2939 121),(R (R Z6962 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z680,Z4186,Z7785,Z680⟩,⟨(R u91 Z1584 91),(R Z5373 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2463,Z6484,Z2463,Z2463⟩,⟨(R Z3180 u64 64),(R Z7086 u82 82),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z898,(R Z4408 u56 56),Z898,Z898⟩,⟨Z1854,(R Z5748 u56 56),Z1854,Z1854⟩,⟨Z2642,Z6713,Z2642,Z2642⟩,⟨Z3339,(R Z7314 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z139,Z3661,(R Z7561 u82 82),Z139⟩,⟨Z1232,Z4690,Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z6068,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2829 u56 56),Z6861,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u74 Z501 74),Z3874,Z7664,(R u74 Z501 74)⟩,⟨Z1450,(R Z5168 u56 56),Z1450,Z1450⟩,⟨Z2341,(R Z6370 u82 82),Z2341,Z2341⟩,⟨(R u121 Z2974 121),Z6982,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z4256 u22 22),Z7833,(R u80 (R u74 Z709 74) 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5398,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u121 Z2529 121),Z6549,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3203,Z7108,Z3203,Z3203⟩⟩,⟨⟨(R u91 Z979 91),Z4492,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),Z5793,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2676,(R (R Z6735 u21 21) u85 85),Z2676,Z2676⟩,⟨Z3386,Z7340,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,Z7358,(R u1 Z5 1)⟩,⟨Z992,Z4506,Z992,Z992⟩,⟨(R u101 Z1892 101),(R Z5828 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2681,Z6742,Z2681,Z2681⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3670,(R (R Z7569 u21 21) u85 85),(R (R Z166 u8 8) u36 36)⟩,⟨(R u72 Z1243 72),Z4708,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2122,Z6080,Z2122,Z2122⟩,⟨Z2839,Z6874,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z509 74),Z3881,Z7676,(R u74 Z509 74)⟩,⟨(R Z1494 u85 85),(R Z5189 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2351 u38 38),(R Z6379 u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2979 121),Z6992,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4271,Z7840,(R u74 Z714 74)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5404 u56 56),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨Z2545,Z6556,Z2545,Z2545⟩,⟨(R Z3233 u64 64),Z7114,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3508,Z7388,(R u65 Z23 65)⟩,⟨Z1033,(R Z4568 u36 36),Z1033,Z1033⟩,⟨(R u101 Z1937 101),(R (R Z5977 u21 21) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2698,(R Z6797 u82 82),Z2698,Z2698⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3756,(R (R Z7591 u21 21) u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨(R u74 Z1352 74),(R Z4957 u22 22),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2179 44),Z6122,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u128 Z2890 128),Z6898,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u44 Z585 44),Z4092,Z7735,(R u44 Z585 44)⟩,⟨(R Z1525 u22 22),(R Z5325 u22 22),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2392,(R (R Z6414 u21 21) u85 85),Z2392,Z2392⟩,⟨(R Z3074 u64 64),Z7013,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4303,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1752,(R Z5452 u22 22),Z1752,Z1752⟩,⟨Z2579,Z6595,Z2579,Z2579⟩,⟨(R u128 Z3295 128),Z7135,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3577,(R Z7507 u82 82),(R u1 Z41 1)⟩,⟨Z1148,Z4610,Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z6014,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6819,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3799,(R (R Z7618 u21 21) u85 85),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1385 91),(R Z5043 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2236 44),Z6157,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2923 57),(R Z6949 u82 82),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z642,(R Z4152 u36 36),Z7763,Z642⟩,⟨Z1552,Z5357,Z1552,Z1552⟩,⟨Z2430,Z6458,Z2430,Z2430⟩,⟨(R u121 Z3143 121),Z7059,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4354 u22 22) u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1811,(R Z5594 u56 56),Z1811,Z1811⟩,⟨Z2619,Z6622,Z2619,Z2619⟩,⟨(R u128 Z3313 128),Z7163,(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R Z7541 u82 82),(R u1 Z103 1)⟩,⟨(R Z1196 u85 85),Z4662,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6056,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2801,Z6846,Z2801,Z2801⟩⟩,⟨⟨Z406,Z3841,Z7649,Z406⟩,⟨(R u27 Z1404 27),(R Z5090 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2311 101),(R Z6355 u82 82),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2944 121),(R (R Z6968 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),(R Z4216 u36 36),Z7794,(R (R Z697 u10 10) u16 16)⟩,⟨(R u91 Z1596 91),(R Z5379 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6494,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3188 128),(R Z7092 u82 82),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨(R Z909 u22 22),Z4440,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R Z1865 u108 108),(R (R Z5770 u36 36) u56 56),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2649,Z6720,Z2649,Z2649⟩,⟨Z3357,(R (R Z7322 u21 21) u85 85),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3443,Z7366,(R u1 Z9 1)⟩,⟨Z1002,Z4526,Z1002,Z1002⟩,⟨(R u101 Z1896 101),(R Z5857 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2685,Z6746,Z2685,Z2685⟩⟩,⟨⟨(R u72 Z184 72),Z3692,(R (R Z7574 u21 21) u85 85),(R u72 Z184 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4724,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u74 Z2150 74),Z6085,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2850,Z6879,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z520 27),Z3885,Z7682,(R u27 Z520 27)⟩,⟨(R Z1499 u85 85),(R (R Z5273 u36 36) u56 56),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2367,(R Z6389 u82 82),Z2367,Z2367⟩,⟨Z2999,Z6997,Z2999,Z2999⟩⟩,⟨⟨Z724,(R Z4276 u36 36),Z724,Z724⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5413 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2552,Z6563,Z2552,Z2552⟩,⟨(R u128 Z3239 128),Z7119,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3543,(R (R (R Z7491 u21 21) u82 82) u85 85),(R u65 Z27 65)⟩,⟨(R Z1038 u82 82),(R (R Z4575 u36 36) u56 56),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1941 101),Z5984,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u37 Z2706 37),(R Z6803 u82 82),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u72 Z285 72),Z3767,(R (R Z7595 u21 21) u85 85),(R u72 Z285 72)⟩,⟨(R u27 Z1367 27),(R Z4964 u22 22),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2217 u108 108),Z6131,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u128 Z2894 128),Z6920,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u80 Z596 80),Z4104,Z7739,(R u80 Z596 80)⟩,⟨Z1534,Z5335,Z1534,Z1534⟩,⟨Z2403,(R (R Z6420 u21 21) u85 85),Z2403,Z2403⟩,⟨(R Z3102 u108 108),Z7024,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z760 80),Z4308,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1761,(R (R (R Z5469 u22 22) u36 36) u56 56),Z1761,Z1761⟩,⟨(R Z2589 u82 82),Z6608,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R u128 Z3299 128),Z7141,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3591,(R Z7522 u82 82),(R u65 Z65 65)⟩,⟨Z1158,Z4624,Z1158,Z1158⟩,⟨(R u101 Z1995 101),Z6020,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6824,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3814,(R (R Z7623 u21 21) u85 85),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u91 Z1390 91),(R Z5073 u22 22),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 (R Z2247 u36 36) 44),(R (R Z6241 u21 21) u85 85),(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2931 121),(R Z6954 u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z665,Z4166,Z7771,Z665⟩,⟨(R u27 Z1560 27),Z5362,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2434,Z6472,Z2434,Z2434⟩,⟨Z3155,Z7064,Z3155,Z3155⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4360 u22 22),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1815,(R Z5703 u56 56),Z1815,Z1815⟩,⟨Z2626,Z6655,Z2626,Z2626⟩,⟨Z3317,Z7168,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R Z7552 u82 82),(R u65 Z117 65)⟩,⟨Z1201,Z4676,Z1201,Z1201⟩,⟨(R u72 Z2057 72),Z6061,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2805,Z6852,Z2805,Z2805⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3860,Z7655,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1424 91),(R (R Z5098 u22 22) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),(R Z6359 u82 82),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2948 57),Z6973,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z701 80),Z4230,Z7806,(R u80 Z701 80)⟩,⟨Z1608,(R Z5386 u56 56),Z1608,Z1608⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6512,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3196 128),(R (R Z7098 u21 21) u85 85),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u27 Z954 27),Z4460,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1869 u108 108),(R Z5776 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6725,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3375,(R (R Z7329 u21 21) u85 85),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3460,Z7372,(R u1 Z15 1)⟩,⟨Z1006,(R Z4540 u56 56),Z1006,Z1006⟩,⟨(R u101 Z1901 101),Z5953,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2689,Z6771,Z2689,Z2689⟩⟩,⟨⟨Z194,Z3732,(R (R Z7579 u21 21) u85 85),Z194⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4913,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2162 74),Z6095,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2855,Z6889,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z541 91),Z3950,Z7695,(R u91 Z541 91)⟩,⟨Z1504,(R (R Z5317 u22 22) u36 36),Z1504,Z1504⟩,⟨Z2377,(R (R Z6401 u21 21) u85 85),Z2377,Z2377⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7003,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z742,Z4290,Z742,Z742⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5424 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2559,Z6571,Z2559,Z2559⟩,⟨(R u128 Z3247 128),Z7125,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R (R (R Z7496 u21 21) u82 82) u85 85),(R u65 Z31 65)⟩,⟨Z1137,(R Z4584 u36 36),Z1137,Z1137⟩,⟨(R u37 Z1960 37),Z5994,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2729 101),(R (R Z6808 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3784,(R (R Z7601 u21 21) u85 85),(R Z321 u8 8)⟩,⟨(R u27 Z1377 27),(R Z5018 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2222,Z6136,Z2222,Z2222⟩,⟨(R u128 Z2899 128),Z6926,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u80 Z608 80),Z4122,Z7745,(R u80 Z608 80)⟩,⟨Z1540,Z5346,Z1540,Z1540⟩,⟨Z2411,(R (R Z6433 u21 21) u85 85),Z2411,Z2411⟩,⟨(R u57 Z3111 57),Z7029,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4324 u22 22),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1786 u36 36),(R (R Z5490 u22 22) u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2593 u82 82),Z6612,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u128 Z3304 128),Z7147,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z7528 u82 82),Z88⟩,⟨(R Z1170 u21 21),(R Z4636 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1999 101),(R Z6048 u82 82),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2784,Z6833,Z2784,Z2784⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3820,(R (R Z7628 u21 21) u85 85),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1394,(R Z5078 u36 36),Z1394,Z1394⟩,⟨(R u37 Z2284 37),Z6269,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2936 121),(R (R Z6959 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z670,Z4180,Z7782,Z670⟩,⟨(R u27 Z1571 27),Z5370,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u44 Z2440 44),Z6477,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3177,(R Z7083 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z872 65),Z4398,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1848,(R Z5714 u36 36),Z1848,Z1848⟩,⟨Z2636,Z6682,Z2636,Z2636⟩,⟨Z3326,(R Z7310 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R Z7557 u82 82),(R u65 Z127 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),Z4684,(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u121 Z2096 121),Z6065,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2821,Z6858,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z497 74),Z3866,Z7661,(R u74 Z497 74)⟩,⟨(R u91 Z1429 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2332,(R Z6366 u82 82),Z2332,Z2332⟩,⟨(R u57 Z2953 57),Z6978,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z706,Z4250,Z7812,Z706⟩,⟨(R (R Z1630 u16 16) u64 64),Z5391,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u121 Z2516 121),Z6538,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u128 Z3200 128),(R (R Z7103 u21 21) u85 85),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨(R u91 Z971 91),Z4472,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),(R (R Z5784 u36 36) u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6729,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3382,Z7335,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z7383,(R u65 Z19 65)⟩,⟨Z1011,(R Z4556 u36 36),Z1011,Z1011⟩,⟨(R u101 Z1932 101),Z5958,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2693,(R (R (R Z6793 u21 21) u82 82) u85 85),Z2693,Z2693⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3749,(R (R Z7584 u21 21) u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1307,(R Z4937 u22 22),Z1307,Z1307⟩,⟨(R u44 Z2171 44),(R Z6116 u82 82),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2886,Z6893,Z2886,Z2886⟩⟩,⟨⟨(R u91 Z558 91),(R Z4082 u36 36),Z7703,(R u91 Z558 91)⟩,⟨Z1512,(R Z5321 u22 22),Z1512,Z1512⟩,⟨Z2381,(R (R Z6405 u21 21) u85 85),Z2381,Z2381⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7007,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4299 u56 56),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5439 u22 22) u56 56),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2568,Z6582,Z2568,Z2568⟩,⟨(R u128 Z3291 128),Z7131,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7502 u82 82),Z35⟩,⟨(R (R Z1144 u82 82) u85 85),Z4596,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1970 37),Z6005,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2740 101),(R (R Z6813 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z326,Z3792,(R (R Z7607 u21 21) u85 85),Z326⟩,⟨(R u91 Z1381 91),Z5029,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2229 44),Z6150,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u128 Z2905 128),Z6930,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z628,Z4147,Z7757,Z628⟩,⟨Z1546,Z5351,Z1546,Z1546⟩,⟨Z2421,(R (R Z6441 u21 21) u85 85),Z2421,Z2421⟩,⟨(R u121 Z3132 121),(R Z7054 u82 82),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4346 u22 22),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1791,(R (R Z5547 u36 36) u56 56),Z1791,Z1791⟩,⟨Z2604,Z6618,Z2604,Z2604⟩,⟨(R u128 Z3308 128),Z7158,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R Z7534 u82 82),(R u1 Z92 1)⟩,⟨Z1184,Z4652,Z1184,Z1184⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6052 u21 21) u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2794,Z6842,Z2794,Z2794⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3830,Z7644,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u27 Z1400 27),(R Z5084 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2291 37),(R (R (R Z6351 u21 21) u82 82) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2940 121),(R (R Z6963 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z681,(R Z4194 u22 22),Z7787,Z681⟩,⟨(R u91 Z1586 91),(R Z5375 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u128 Z2464 128),Z6485,(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨(R Z3181 u64 64),(R Z7087 u82 82),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z904 u22 22),Z4424,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1856,(R Z5761 u36 36),Z1856,Z1856⟩,⟨Z2644,Z6715,Z2644,Z2644⟩,⟨Z3341,(R Z7317 u82 82),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R Z7562 u82 82),Z141⟩,⟨(R u72 Z1233 72),Z4692,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u121 Z2109 121),Z6070,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2830 u56 56),Z6869,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u74 Z504 74),Z3875,Z7665,(R u74 Z504 74)⟩,⟨(R Z1469 u21 21),Z5169,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2342,(R Z6371 u82 82),Z2342,Z2342⟩,⟨(R u121 Z2975 121),Z6983,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z4260,Z7834,(R u80 (R u74 Z710 74) 80)⟩,⟨(R u80 Z1644 80),(R Z5399 u56 56),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u121 Z2532 121),Z6550,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3204,Z7109,Z3204,Z3204⟩⟩,⟨⟨(R u91 Z980 91),Z4496,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5799,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2677,Z6736,Z2677,Z2677⟩,⟨Z3388,Z7351,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,Z7359,(R u1 Z6 1)⟩,⟨Z995,Z4508,Z995,Z995⟩,⟨(R u101 Z1893 101),(R Z5832 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2682,Z6743,Z2682,Z2682⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3689,(R (R Z7570 u21 21) u85 85),(R (R Z167 u8 8) u36 36)⟩,⟨(R u72 Z1247 72),(R Z4712 u56 56),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u44 Z2128 44),Z6081,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2841,Z6875,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z510 74),Z3882,Z7678,(R u74 Z510 74)⟩,⟨(R Z1495 u85 85),(R Z5193 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2353 u38 38),(R Z6381 u82 82),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2980 121),Z6993,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z715 74),Z4272,Z7843,(R u74 Z715 74)⟩,⟨Z1659,Z5405,Z1659,Z1659⟩,⟨Z2547,Z6558,Z2547,Z2547⟩,⟨(R Z3234 u64 64),Z7115,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3510,Z7395,(R u65 Z24 65)⟩,⟨Z1035,(R Z4572 u36 36),Z1035,Z1035⟩,⟨(R u101 Z1938 101),(R (R Z5978 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2699,(R Z6798 u82 82),Z2699,Z2699⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z3757,(R (R Z7592 u21 21) u85 85),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R Z1355 u82 82),(R Z4959 u22 22),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2207,Z6124,Z2207,Z2207⟩,⟨Z2891,Z6899,Z2891,Z2891⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z4094,Z7736,(R (R Z586 u10 10) u16 16)⟩,⟨Z1527,(R Z5326 u22 22),Z1527,Z1527⟩,⟨Z2394,(R (R Z6417 u21 21) u85 85),Z2394,Z2394⟩,⟨(R u128 Z3089 128),Z7014,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u80 Z757 80),Z4304,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1754,(R Z5457 u22 22),Z1754,Z1754⟩,⟨Z2581,Z6596,Z2581,Z2581⟩,⟨(R u128 Z3296 128),Z7137,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R Z7509 u82 82),(R u1 Z42 1)⟩,⟨Z1154,Z4612,Z1154,Z1154⟩,⟨(R u101 Z1985 101),Z6015,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6820,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z383 72),Z3810,(R (R Z7619 u21 21) u85 85),(R u72 Z383 72)⟩,⟨(R u91 Z1387 91),Z5064,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2239 44),Z6158,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2925 57),(R Z6950 u82 82),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z643,Z4154,Z7764,Z643⟩,⟨(R u27 Z1554 27),(R Z5359 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2431,Z6459,Z2431,Z2431⟩,⟨(R u121 Z3144 121),Z7060,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4355 u22 22) u56 56),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1812,(R Z5604 u56 56),Z1812,Z1812⟩,⟨Z2620,Z6623,Z2620,Z2620⟩,⟨(R u128 Z3314 128),Z7164,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R Z7542 u82 82),(R u1 Z104 1)⟩,⟨(R Z1197 u85 85),Z4664,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2054,Z6057,Z2054,Z2054⟩,⟨Z2802,Z6848,Z2802,Z2802⟩⟩,⟨⟨(R Z429 u10 10),Z3854,Z7650,(R Z429 u10 10)⟩,⟨(R u91 Z1421 91),(R Z5091 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2313 101),(R Z6356 u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2945 121),(R (R Z6969 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4224,Z7803,(R u80 (R u74 Z698 74) 80)⟩,⟨(R u91 Z1597 91),(R Z5380 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u128 Z2475 128),Z6496,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3192,(R (R Z7095 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z936,Z4446,Z936,Z936⟩,⟨(R Z1866 u108 108),(R Z5771 u36 36),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2651,Z6721,Z2651,Z2651⟩,⟨Z3359,(R (R Z7323 u21 21) u85 85),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3446,Z7367,(R u1 Z10 1)⟩,⟨Z1003,Z4530,Z1003,Z1003⟩,⟨(R u101 Z1897 101),(R Z5863 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2686,(R Z6765 u82 82),Z2686,Z2686⟩⟩,⟨⟨(R u72 Z185 72),Z3694,(R (R Z7575 u21 21) u85 85),(R u72 Z185 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4728,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2152 74),Z6086,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2852,Z6885,Z2852,Z2852⟩⟩,⟨⟨(R u27 Z522 27),Z3886,Z7688,(R u27 Z522 27)⟩,⟨Z1500,(R Z5314 u22 22),Z1500,Z1500⟩,⟨Z2368,(R Z6390 u82 82),Z2368,Z2368⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6998,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z735,Z4278,Z735,Z735⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5415,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2553,Z6564,Z2553,Z2553⟩,⟨(R u128 Z3240 128),Z7122,(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R (R (R Z7492 u21 21) u82 82) u85 85),(R u65 Z28 65)⟩,⟨Z1040,(R (R Z4576 u36 36) u56 56),Z1040,Z1040⟩,⟨Z1957,Z5986,Z1957,Z1957⟩,⟨(R u37 Z2708 37),(R Z6804 u82 82),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u72 Z287 72),Z3775,(R (R Z7597 u21 21) u85 85),(R u72 Z287 72)⟩,⟨(R u27 Z1369 27),(R Z5013 u36 36),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2219 u108 108),Z6133,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u128 Z2896 128),Z6922,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),(R Z4108 u56 56),Z7742,(R u80 (R u74 Z602 74) 80)⟩,⟨Z1535,Z5340,Z1535,Z1535⟩,⟨Z2404,(R (R Z6425 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3105,Z7025,Z3105,Z3105⟩⟩,⟨⟨Z765,Z4312,Z765,Z765⟩,⟨Z1762,(R Z5474 u22 22),Z1762,Z1762⟩,⟨(R Z2590 u82 82),Z6609,(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨(R u128 Z3301 128),Z7142,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3593,(R Z7523 u82 82),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1167,Z4626,Z1167,Z1167⟩,⟨(R u101 Z1996 101),Z6022,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2780,Z6825,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3816,(R (R Z7624 u21 21) u85 85),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1391 91),Z5075,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6248,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2932 121),(R Z6955 u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z666,Z4172,Z7772,Z666⟩,⟨(R u27 Z1564 27),(R Z5363 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2435,Z6473,Z2435,Z2435⟩,⟨Z3158,Z7065,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z826 80),(R Z4364 u22 22),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1817,(R Z5709 u36 36),Z1817,Z1817⟩,⟨Z2627,Z6664,Z2627,Z2627⟩,⟨Z3319,Z7170,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R Z7553 u82 82),(R u65 Z118 65)⟩,⟨Z1206,(R Z4678 u56 56),Z1206,Z1206⟩,⟨Z2058,Z6062,Z2058,Z2058⟩,⟨Z2806,Z6853,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z443 65),Z3861,Z7656,(R u65 Z443 65)⟩,⟨(R u91 Z1425 91),(R Z5100 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2322 101),(R Z6361 u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2950 57),Z6974,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4238 u56 56),Z7808,(R u74 Z702 74)⟩,⟨Z1617,Z5387,Z1617,Z1617⟩,⟨(R u57 Z2490 57),Z6526,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u128 Z3197 128),(R (R Z7099 u21 21) u85 85),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u91 Z964 91),Z4464,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1870 u108 108),(R (R Z5779 u36 36) u56 56),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6726,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3376,Z7332,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3463,Z7373,(R u1 Z16 1)⟩,⟨Z1007,Z4544,Z1007,Z1007⟩,⟨(R u101 Z1902 101),Z5954,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2690,Z6773,Z2690,Z2690⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3742,(R (R Z7580 u21 21) u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4914,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2163 74),Z6106,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2856,Z6890,Z2856,Z2856⟩⟩,⟨⟨(R u91 Z548 91),Z4050,Z7699,(R u91 Z548 91)⟩,⟨Z1506,(R Z5318 u22 22),Z1506,Z1506⟩,⟨Z2378,(R (R Z6402 u21 21) u85 85),Z2378,Z2378⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7004,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z744,Z4292,Z744,Z744⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5427 u22 22) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2560,Z6572,Z2560,Z2560⟩,⟨Z3251,Z7126,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,(R (R (R Z7497 u21 21) u82 82) u85 85),(R u65 Z32 65)⟩,⟨Z1141,(R Z4588 u36 36),Z1141,Z1141⟩,⟨(R u37 Z1961 37),Z5996,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 Z2732 101),(R (R Z6809 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3786,(R (R Z7602 u21 21) u85 85),(R Z322 u8 8)⟩,⟨(R u91 Z1378 91),Z5021,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2224 44),Z6138,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u128 Z2900 128),Z6927,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z618,Z4127,Z7746,Z618⟩,⟨Z1543,(R Z5348 u56 56),Z1543,Z1543⟩,⟨Z2412,(R (R Z6434 u21 21) u85 85),Z2412,Z2412⟩,⟨(R u57 Z3112 57),Z7031,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4328 u22 22),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1787 u36 36),(R Z5491 u22 22),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,Z6614,Z2594,Z2594⟩,⟨(R u128 Z3305 128),Z7148,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R Z7529 u82 82),(R u1 Z89 1)⟩,⟨(R Z1174 u21 21),Z4640,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z2000 101),(R (R Z6049 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2786,Z6835,Z2786,Z2786⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3823,(R (R Z7630 u21 21) u85 85),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1395 27),Z5079,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z6273,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2937 121),(R (R Z6960 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z671,Z4182,Z7783,Z671⟩,⟨(R u27 Z1572 27),Z5371,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u44 Z2446 44),Z6479,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3178,(R Z7084 u82 82),Z3178,Z3178⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4400,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1850,(R Z5716 u36 36),Z1850,Z1850⟩,⟨Z2639,Z6702,Z2639,Z2639⟩,⟨Z3327,(R Z7311 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,(R Z7558 u82 82),(R u65 Z129 65)⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),Z4686,(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u121 Z2100 121),Z6066,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2824,Z6859,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z498 74),Z3868,Z7662,(R u74 Z498 74)⟩,⟨(R u91 Z1430 91),(R Z5156 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2333,(R Z6368 u82 82),Z2333,Z2333⟩,⟨(R u57 Z2954 57),Z6979,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z707,Z4252,Z7813,Z707⟩,⟨(R (R Z1631 u16 16) u64 64),Z5394,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u121 Z2523 121),Z6540,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3201,(R (R Z7104 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z973 91),Z4486,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1881 37),(R (R Z5785 u36 36) u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2674,Z6732,Z2674,Z2674⟩,⟨Z3384,Z7337,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,Z7384,(R u65 Z20 65)⟩,⟨Z1014,(R Z4558 u36 36),Z1014,Z1014⟩,⟨(R u101 Z1933 101),(R Z5973 u82 82),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2694,(R Z6794 u82 82),Z2694,Z2694⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3750,(R (R Z7585 u21 21) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1329,Z4945,Z1329,Z1329⟩,⟨(R u44 Z2172 44),(R (R Z6117 u21 21) u85 85),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u128 Z2887 128),Z6895,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z560,(R Z4084 u36 36),Z7721,Z560⟩,⟨Z1513,(R Z5322 u22 22),Z1513,Z1513⟩,⟨Z2382,(R (R Z6406 u21 21) u85 85),Z2382,Z2382⟩,⟨Z3052,Z7010,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z752 80),(R Z4300 u56 56),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5441 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2570,Z6584,Z2570,Z2570⟩,⟨(R u128 Z3292 128),Z7132,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R Z7503 u82 82),(R u1 Z36 1)⟩,⟨(R Z1145 u85 85),Z4600,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1971 37),Z6006,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2748 u85 85),(R (R Z6814 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u72 Z334 72),Z3793,(R (R Z7608 u21 21) u85 85),(R u72 Z334 72)⟩,⟨(R u91 Z1382 91),Z5033,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2230 44),Z6152,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2908,(R (R (R Z6946 u21 21) u82 82) u85 85),Z2908,Z2908⟩⟩,⟨⟨Z631,Z4148,Z7759,Z631⟩,⟨Z1547,Z5352,Z1547,Z1547⟩,⟨Z2424,(R (R Z6442 u21 21) u85 85),Z2424,Z2424⟩,⟨(R u121 Z3136 121),(R (R Z7055 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4348 u22 22),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1799,(R Z5562 u56 56),Z1799,Z1799⟩,⟨Z2606,Z6619,Z2606,Z2606⟩,⟨(R u128 Z3310 128),Z7159,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R Z7536 u82 82),(R u1 Z99 1)⟩,⟨Z1193,Z4656,Z1193,Z1193⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6053,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2797,Z6843,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z398 72),Z3833,Z7646,(R u72 Z398 72)⟩,⟨(R u27 Z1401 27),Z5085,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),(R (R (R Z6352 u21 21) u82 82) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2941 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z691,Z4202,Z7788,Z691⟩,⟨(R u91 Z1590 91),(R Z5376 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u80 Z2465 80),Z6487,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R Z3184 u64 64),(R Z7089 u82 82),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z905 u22 22),Z4428,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1857,(R (R Z5764 u36 36) u56 56),Z1857,Z1857⟩,⟨Z2645,(R Z6717 u82 82),Z2645,Z2645⟩,⟨Z3351,(R Z7318 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3665,(R Z7564 u82 82),(R Z162 u8 8)⟩,⟨(R u72 Z1237 72),(R Z4696 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2112,Z6072,Z2112,Z2112⟩,⟨(R Z2831 u56 56),Z6870,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u74 Z506 74),Z3876,Z7673,(R u74 Z506 74)⟩,⟨Z1470,(R Z5174 u56 56),Z1470,Z1470⟩,⟨Z2345,(R Z6372 u82 82),Z2345,Z2345⟩,⟨(R u121 Z2976 121),Z6986,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z711 80),Z4265,Z7835,(R u80 Z711 80)⟩,⟨(R u80 Z1646 80),Z5400,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2537,Z6551,Z2537,Z2537⟩,⟨Z3209,Z7110,Z3209,Z3209⟩⟩,⟨⟨(R u91 Z982 91),(R Z4500 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R Z5819 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2678,Z6737,Z2678,Z2678⟩,⟨Z3390,Z7353,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39138 ok39138)
