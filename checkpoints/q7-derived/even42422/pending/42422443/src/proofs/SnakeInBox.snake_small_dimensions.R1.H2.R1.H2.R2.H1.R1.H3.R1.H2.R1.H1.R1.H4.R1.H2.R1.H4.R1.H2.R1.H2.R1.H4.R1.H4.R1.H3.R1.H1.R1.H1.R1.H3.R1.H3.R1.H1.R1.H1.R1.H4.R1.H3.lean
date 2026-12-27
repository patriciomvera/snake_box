import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s27815 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (node (lf 6789194545579406164104) (lf 9298023790048298139676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12027664488512300269574) (lf 15973376110) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104396091565) (lf 140753461313646) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918820095555379332) (lf 864783491727163403) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11215908654132681343016) (lf 9297996775047603634216) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5839151175) (lf 6936606350433440595976) (lf 5839151175) (lf 5839151175)) (node (lf 8389566565) (lf 8117414159328276348964) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421711769747) (lf 1135033559599251558) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639513) (lf 1080981570393391156) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664186958) (lf 87970325725196) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513900345131228) (lf 8781650099156684619868) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521357631641) (lf 1117002668952191000) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697948) (lf 9372081032898448162936) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16443547813) (lf 8707863078881247084556) (lf 16443547813) (lf 16443547813)) (lf 3383707))) (node (node (node (lf 872488965) (lf 3375461) (lf 872488965) (lf 872488965)) (node (lf 33538393350157) (lf 1144046257217454108) (lf 33538393350157) (lf 33538393350157)) (node (lf 876623) (lf 135800424103968) (lf 876623) (lf 876623)) (node (lf 13503516619794991923246) (lf 8117459189826991996954) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805715085) (lf 138554572242955) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320616) (lf 9372062974519473537064) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510256153) (lf 122054918258696) (lf 6510256153) (lf 6510256153)) (node (lf 2089207) (lf 8707863092075386617892) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477261) (lf 6641539518842936737816) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819341499) (lf 9150620990736868098106) (lf 12819341499) (lf 12819341499)) (node (lf 9371954918370892693662) (lf 693631313797922828) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358887647)) (node (node (lf 8265006124671624773784) (lf 9298194924635115274264) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 990890333439754248) (lf 17114341567) (lf 17114341567)) (node (lf 16175128805) (lf 103364830920736) (lf 16175128805) (lf 16175128805)) (lf 3440927))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (node (lf 15906218125) (lf 9297969747952281223198) (lf 15906218125) (lf 15906218125)) (node (lf 15906480269) (lf 891816092325429308) (lf 15906480269) (lf 15906480269)) (node (lf 9372022478413690945710) (lf 792721500716531744) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080563219) (lf 837755302262030364) (lf 2080563219) (lf 2080563219)) (node (lf 134702859493557) (lf 7896161321232462676012) (lf 134702859493557) (lf 134702859493557)) (node (lf 14967070931) (lf 8191075019440519381000) (lf 14967070931) (lf 14967070931)) (node (lf 16980599003) (lf 8781650074967428808752) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084556) (lf 7822194189957278826520) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570860077) (lf 9372081002112122585152) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010313297) (lf 6936714439023520940044) (lf 70925010313297) (lf 70925010313297)) (lf 70927023611969)) (node (node (lf 6641602578041397330052) (lf 7084306414808068325404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228420168508112928) (lf 98415686582284) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16712081577) (lf 108863462883376) (lf 16712081577) (lf 16712081577)) (lf 3473717))) (node (node (node (lf 7379454317793297612932) (lf 3408255) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450159) (lf 900814494748737576) (lf 1450159) (lf 1450159)) (node (lf 22549241934) (lf 135804584968272) (lf 22549241934) (lf 22549241934)) (node (lf 2056437) (lf 1062937480238071840) (lf 2056437) (lf 2056437))) (node (node (lf 101715631349897) (lf 864793392700719162) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466519) (lf 9298167915131978907694) (lf 1466519) (lf 1466519)) (node (lf 139103053766813) (lf 8191246156226359771144) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224768237) (lf 8781650087062056714310) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122608365609119) (lf 8412526029114077249560) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187741) (lf 1144046261109768278) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 8781496932788888633356) (lf 6913040483) (lf 6913040483)) (lf 141304224751857)) (node (node (lf 31338833158153) (lf 900818891990007836) (lf 31338833158153) (lf 31338833158153)) (node (lf 9445602264933595480224) (lf 12013797408) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040943843) (lf 129755660517446) (lf 16040943843) (lf 16040943843)) (lf 3350935)))) (node (node (node (node (lf 90119) (lf 3227993) (lf 90119) (lf 90119)) (node (lf 12550774947) (lf 1144024266984898588) (lf 12550774947) (lf 12550774947)) (node (lf 127008023044231) (lf 846761400327438362) (lf 127008023044231) (lf 127008023044231)) (node (lf 9298240007368016167116) (lf 8117288053041151606810) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10671497351) (lf 1134999473395925003) (lf 10671497351) (lf 10671497351)) (node (lf 1369129474381414440) (lf 8265006128515753967656) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1108007568553951430) (lf 8190984947447971807240) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114389) (lf 8117459195324550135844) (lf 16712114389) (lf 16712114389))) (node (node (lf 837756402579759250) (lf 1135043455203901560) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 1117024661063794740) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 108861046964236) (lf 123710025195735) (lf 123710025195735)) (node (lf 9335178535360133824700) (lf 8781713150650979549278) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 106113677910161) (lf 9150539907251877609496) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592303) (lf 16577003528) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 9445795892225754628108) (lf 16443547813) (lf 16443547813)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (node (lf 59927477723173) (lf 8264898036627138740254) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695949) (lf 98417297195044) (lf 1695949) (lf 1695949)) (node (lf 140203907735787) (lf 990876586591518746) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879587985) (lf 774702708455473176) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827363070096) (lf 1080962878158569516) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12691900407449786155032) (lf 5903651732698609958920) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 13872528070710259515448) (lf 891809488611885104) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10478164998020239958042) (lf 6346436649659320827928) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819325083) (lf 1144024269400817728) (lf 12819325083) (lf 12819325083)) (node (lf 53332690051153) (lf 8781343810401557757964) (lf 53332690051153) (lf 53332690051153)) (lf 140203773386943)) (node (node (lf 1351843) (lf 9298275989428408090648) (lf 1351843) (lf 1351843)) (node (lf 12819226783) (lf 1112519958971924488) (lf 12819226783) (lf 12819226783)) (node (lf 16712081639) (lf 122056528871456) (lf 16712081639) (lf 16712081639)) (lf 3277089))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (node (lf 130304812916909) (lf 8412724190796216795166) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449747535) (lf 108863664291910) (lf 7449747535) (lf 7449747535)) (node (lf 17248952559) (lf 8781442900588476366880) (lf 17248952559) (lf 17248952559))) (node (node (lf 10268893319) (lf 131951999713310) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675520925874) (lf 1080981569856520236) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16846119067) (lf 6936714436824497684488) (lf 16846119067) (lf 16846119067)) (node (lf 17114816699) (lf 8781541995173441486908) (lf 17114816699) (lf 17114816699))) (node (node (lf 990895282853224588) (lf 9150359763266782461976) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723839311925) (lf 131956429357152) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510223393) (lf 8191093036038052151308) (lf 6510223393) (lf 6510223393)) (lf 70926620958785)) (node (node (lf 8412526040113556504708) (lf 9150341751067296202780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171377) (lf 1112510063635562508) (lf 106115557171377) (lf 106115557171377)) (node (lf 1117024664420122792) (lf 129754184122416) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3424567))) (node (node (node (lf 221195) (lf 3277185) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 9150368779262130241576) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 135805524607056) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 8707854082677108604960) (lf 2023651) (lf 2023651))) (node (node (lf 101165338640520) (lf 131954281414720) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023575) (lf 7084387492795500675124) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 990866690986868744) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180221) (lf 9445804931310846591046) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14966579351) (lf 7896044216647034552344) (lf 14966579351) (lf 14966579351)) (node (lf 103916399599773) (lf 9298194964217533874272) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 8707754992490189996044) (lf 1876069) (lf 1876069)) (lf 141304224686273)) (node (node (lf 92919941079177) (lf 1080962877084827676) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295867593) (lf 16577331248) (lf 14295867593) (lf 14295867593)) (node (lf 2056427) (lf 14898937936) (lf 2056427) (lf 2056427)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (node (lf 128654538801314) (lf 9150593952646429409308) (lf 128654538801314) (lf 128654538801314)) (node (lf 1035945575462789254) (lf 1062947928685772826) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9298226494919463764140) (lf 8707601877799440515098) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13892968593) (lf 1135001672419401772) (lf 13892968593) (lf 13892968593)) (node (lf 132503030849681) (lf 1008916278968844328) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798001593970114710) (lf 84671522357256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 990882084149657636) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952621714) (lf 6198808653873847435288) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 1008916280176803898) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 129751768203276) (lf 122610245099679) (lf 122610245099679)) (lf 70927023726687)) (node (node (lf 123705863938201) (lf 8486511163792654336024) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228341791) (lf 806234502379896840) (lf 4228341791) (lf 4228341791)) (node (lf 13208400238163494748198) (lf 103364428267546) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3244301))) (node (node (node (lf 1351813) (lf 3260781) (lf 1351813) (lf 1351813)) (node (lf 12685025453) (lf 8264916051025648255006) (lf 12685025453) (lf 12685025453)) (node (lf 1925327) (lf 999897534573559844) (lf 1925327) (lf 1925327)) (node (lf 140203907735759) (lf 1153006175592775706) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 792721505079361672) (lf 109961364504600) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1532083) (lf 9297996777246626889772) (lf 1532083) (lf 1532083)) (node (lf 6241869907) (lf 693629114774667272) (lf 6241869907) (lf 6241869907)) (node (lf 1153058410315284664) (lf 8781541988576371720240) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186381) (lf 900812294651707416) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 9298167925027583557696) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838175) (lf 7305631306099873546252) (lf 8657838175) (lf 8657838175)) (lf 9445881518900173848766)) (node (node (lf 1351717) (lf 6862900449926877265948) (lf 1351717) (lf 1351717)) (node (lf 35738356260913) (lf 806229005090111500) (lf 35738356260913) (lf 35738356260913)) (node (lf 16711999657) (lf 103365099356196) (lf 16711999657) (lf 16711999657)) (lf 3522863))) (node (node (node (lf 1188972292462395396) (lf 3187075) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884109) (lf 9150611968144450551838) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966972615) (lf 1062958375723958342) (lf 14966972615) (lf 14966972615)) (node (lf 16175177905) (lf 891800692518862880) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429708439) (lf 837764098355052588) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123072213014) (lf 9150593961442522431532) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605853) (lf 8707601867903835865096) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 1062958370958999622) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86441664369572614550798358) (lf 900815593186639896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33538661785629) (lf 8265105231896812109908) (lf 33538661785629) (lf 33538661785629)) (node (lf 123710025212065) (lf 792710505600253964) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002361)) (node (node (lf 6912598055) (lf 7084324429206577840156) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728433) (lf 1062947927746248716) (lf 141300197728433) (lf 141300197728433)) (node (lf 1117024664285675688) (lf 12617121852) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3359035))) (node (node (node (lf 1206988891270258698) (lf 16107307075) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1958063) (lf 8264952085320225423400) (lf 1958063) (lf 1958063)) (node (lf 14430134419) (lf 140749501890640) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 9445732852826087604256) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 117661167124566) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 9150422829054728552500) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811278492) (lf 1152996279988125704) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224719037) (lf 1153042459476590672) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 18144022470681) (lf 9150422813661565763608) (lf 18144022470681) (lf 18144022470681)) (node (lf 139101174472885) (lf 9298276029010826690656) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676963) (lf 999876089399083020) (lf 15906676963) (lf 15906676963)) (lf 141303419248833)) (node (node (lf 101716705222821) (lf 1080966175619760156) (lf 101716705222821) (lf 101716705222821)) (node (lf 125358554317000) (lf 655411) (lf 125358554317000) (lf 125358554317000)) (node (lf 68726792429613) (lf 122060555403356) (lf 68726792429613) (lf 68726792429613)) (lf 3260743)))) (node (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 9150620974244193681436) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 891811143248035872) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324271) (lf 8191147086930162090010) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 113261375783046) (lf 1008923970718318603) (lf 113261375783046) (lf 113261375783046)) (node (lf 106114751733905) (lf 9298167911833444024360) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120967255) (lf 103363220307976) (lf 8120967255) (lf 8120967255)) (node (lf 991351) (lf 1153011673150914596) (lf 991351) (lf 991351))) (node (node (lf 51129505521691) (lf 8486204919017992585240) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 8486511182484352008250) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 6051225687487578062860) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 115457138711704186097745982)) (node (node (lf 106113677861009) (lf 9371954879332323426328) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341855) (lf 891811141637423112) (lf 8523341855) (lf 8523341855)) (node (lf 16040911047) (lf 122056126218266) (lf 16040911047) (lf 16040911047)) (lf 3162395))) (node (node (node (lf 4764803079) (lf 3211631) (lf 4764803079) (lf 4764803079)) (node (lf 11611185293) (lf 6862999530218191224862) (lf 11611185293) (lf 11611185293)) (node (lf 1941709) (lf 891811144321777712) (lf 1941709) (lf 1941709)) (node (lf 9372026984762366017710) (lf 8191093047033168429088) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161240211) (lf 131951597060120) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 9298023798844391161900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967087323) (lf 6051252706886319079432) (lf 14967087323) (lf 14967087323)) (node (lf 8389615675) (lf 8191345257408394657840) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682637) (lf 9297915701458217795608) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504365) (lf 1135039060378615872) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329633) (lf 8707583855704349605900) (lf 70925010329633) (lf 70925010329633)) (lf 70927023841377)) (node (node (lf 125905692565667) (lf 9150296715071022415900) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567457) (lf 1112479277309526028) (lf 70922862567457) (lf 70922862567457)) (node (lf 16711983305) (lf 122056797306916) (lf 16711983305) (lf 16711983305)) (lf 3309873))) (node (node (node (lf 92919001325703) (lf 3416479) (lf 92919001325703) (lf 92919001325703)) (node (lf 11142328850567662002214) (lf 9298275992726942973982) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1827023) (lf 120952453726259) (lf 1827023) (lf 1827023)) (node (lf 974965) (lf 8781541979780278698016) (lf 974965) (lf 974965))) (node (node (lf 1677910025) (lf 837768496401563700) (lf 1677910025) (lf 1677910025)) (node (lf 1515671) (lf 8264979110216524578862) (lf 1515671) (lf 1515671)) (node (lf 12839366271999406669852) (lf 8707655911099364409352) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889361469) (lf 8707854103567829532742) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606352326811) (lf 6862999526919656341528) (lf 122606352326811) (lf 122606352326811)) (node (lf 95509714830349899919622172) (lf 1144046260975550548) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123709958095008) (lf 8781442889593360089100) (lf 123709958095008) (lf 123709958095008)) (lf 141304358969585)) (node (node (lf 8486285992611741450374) (lf 9297933718055750565916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695649) (lf 1071933685114978316) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960235) (lf 140750105870396) (lf 16040960235) (lf 16040960235)) (lf 3178813))) (node (node (node (lf 112710479126669) (lf 1134992876326379548) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941189365801) (lf 9371756729744811786280) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804051) (lf 5682227753418909384712) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056518695862450) (lf 8191147092427720228900) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590831888008332066826) (lf 131955757809750) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 9298023803242437673012) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 8707863076682223829000) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527069) (lf 1071986461069115472) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10625612834976808796184) (lf 9298023787849274884120) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103915996946589) (lf 9298276032309361573990) (lf 103915996946589) (lf 103915996946589)) (node (lf 16443613413) (lf 8191345237617185357836) (lf 16443613413) (lf 16443613413)) (lf 9482770506746634698944)) (node (node (lf 11342749833) (lf 8265006121918684200988) (lf 11342749833) (lf 11342749833)) (node (lf 125358554316932) (lf 14765416540) (lf 125358554316932) (lf 125358554316932)) (node (lf 13429788191944845590572) (lf 129757271130206) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195211))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 90117) (lf 90117)) (node (lf 11745468579) (lf 9371810766343270563868) (lf 11745468579) (lf 11745468579)) (node (lf 12027736546106338197510) (lf 16577839214) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507057627309) (lf 6936696432321592819738) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828891648401540) (lf 864783491928686632) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369121227842879528) (lf 9371783751342576058408) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6376054855) (lf 7305541231908302716936) (lf 6376054855) (lf 6376054855)) (node (lf 8389566517) (lf 8707709969688055742500) (lf 8389566517) (lf 8389566517))) (node (node (lf 120407194837147) (lf 136355549151352) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 1080987067951611956) (lf 12953526453) (lf 12953526453)) (node (lf 105784551419033653416149022) (lf 90169349013516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872513900345131196) (lf 9445732885811436437596) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521357631633) (lf 1144024266716463128) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808194401632412) (lf 806221308240166920) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876133) (lf 8781650055176219508748) (lf 1876133) (lf 1876133)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 59927477755949) (lf 9298275991627431346204) (lf 59927477755949) (lf 59927477755949)) (node (lf 647179) (lf 999897534305124384) (lf 647179) (lf 647179)) (node (lf 13503584176538449985582) (lf 8191246166121964421146) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 11879456909) (lf 138554572243011) (lf 11879456909) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 9372080988917983051816) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120868889) (lf 129751499767816) (lf 8120868889) (lf 8120868889)) (node (lf 2023655) (lf 8781650068370359042084) (lf 2023655) (lf 2023655))) (node (node (lf 51129505521677) (lf 8412426949922274918424) (lf 51129505521677) (lf 51129505521677)) (node (lf 12685107355) (lf 963880284305670208) (lf 12685107355) (lf 12685107355)) (node (lf 9371950412022486253726) (lf 8117261023746805940236) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358887615)) (node (node (lf 8265006124671624773776) (lf 1117024659184746520) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 1112511162878771208) (lf 12819325103) (lf 12819325103)) (node (lf 16711999717) (lf 108862389141536) (lf 16711999717) (lf 16711999717)) (lf 3490079))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 8412553054010376405022) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 990895284127760444) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 8117360113933724549152) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838725143) (lf 864776900026302492) (lf 5838725143) (lf 5838725143)) (node (lf 134702591025317) (lf 8265096202707324796972) (lf 134702591025317) (lf 134702591025317)) (node (lf 16846151899) (lf 8707583853505326350344) (lf 16846151899) (lf 16846151899)) (node (lf 16980598971) (lf 8117459208518689669180) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282853224602) (lf 7895981166252251250712) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860061) (lf 1008923977697722454) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555735073) (lf 7305649320498383061004) (lf 53332555735073) (lf 53332555735073)) (lf 70926889590881)) (node (node (lf 8412526040113757855906) (lf 8264898035527627112476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691421857) (lf 76973800554508) (lf 106115691421857) (lf 106115691421857)) (node (lf 16174882985) (lf 11811815472) (lf 16174882985) (lf 16174882985)) (lf 3506485))) (node (node (node (lf 7379454317793767399558) (lf 3441023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040468655) (lf 1080958479843557416) (lf 16040468655) (lf 16040468655)) (node (lf 184724396580942) (lf 129749620490291) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007267) (lf 1071944679627030560) (lf 2007267) (lf 2007267))) (node (node (lf 828750302635278472) (lf 131953878761530) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564839) (lf 8486529190285791756334) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 8707754990291166740488) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768221) (lf 9445732873716808532038) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10671579287) (lf 8486313005409049673752) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472891) (lf 1080989269927690336) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 891789697402585100) (lf 15504023779) (lf 15504023779)) (lf 141304224751841)) (node (node (lf 31339370061833) (lf 7896017197248293535772) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933327044768) (lf 12013830180) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846282987) (lf 130855172161606) (lf 16846282987) (lf 16846282987)) (lf 3375425)))) (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 15772115117) (lf 9298122869240100470812) (lf 15772115117) (lf 15772115117)) (node (lf 1035945575865450695) (lf 891811142845382682) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9298240007368016167084) (lf 7305649328194964455450) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745239175) (lf 1134999473396146216) (lf 11745239175) (lf 11745239175)) (node (lf 97318524526737) (lf 9150449844055423057960) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108007568553951382) (lf 8707493781512778776584) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 8191246171619522560036) (lf 16712114357) (lf 16712114357))) (node (node (lf 981871590655615122) (lf 1144050654458658936) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 1144046258828066868) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862871) (lf 9395896332) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872510601273245884) (lf 9445804944504986124382) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 123705863954577) (lf 8265105198911463276568) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592287) (lf 806229004821676040) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 87971265249306) (lf 1892455) (lf 1892455)) (lf 3326217))) (node (node (node (lf 1122437) (lf 3539303) (lf 1122437) (lf 1122437)) (node (lf 59926403915789) (lf 9150341752166807830558) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794253) (lf 990882084149420068) (lf 1794253) (lf 1794253)) (node (lf 132507192090799) (lf 999883785980477466) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 88520417976457) (lf 810731505474502680) (lf 88520417976457) (lf 88520417976457)) (node (lf 434227) (lf 9297969755648862617644) (lf 434227) (lf 434227)) (node (lf 1549304248956256280) (lf 6051225685288554807304) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 17249018101) (lf 8117459201921619902512) (lf 17249018101) (lf 17249018101))) (node (node (lf 88521223397517) (lf 6641584554839210524696) (lf 88521223397517) (lf 88521223397517)) (node (lf 16845856923) (lf 9298122889031309770816) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329693) (lf 6051252709085342334988) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099734106334)) (node (node (lf 15235063971) (lf 9372062965723380514840) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 1153019920025387016) (lf 17114325167) (lf 17114325167)) (node (lf 16175128777) (lf 129753110380576) (lf 16175128777) (lf 16175128777)) (lf 3326241))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 8486511167091189219358) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 135802974240838) (lf 6375989319) (lf 6375989319)) (node (lf 16175194289) (lf 7305757417884556427296) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429659287) (lf 864783497096069160) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296319140) (lf 9150548925446248644652) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675162) (lf 7305649318299359805448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 8781641074365243818044) (lf 16846250171) (lf 16846250171))) (node (node (lf 1302559) (lf 9297933715856727310360) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 1117015866312949856) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838113) (lf 8707601870102859120652) (lf 8657838113) (lf 8657838113)) (lf 14167680482238421467232)) (node (node (lf 8412526040113757855876) (lf 9297915703657241051164) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171361) (lf 999897532962947084) (lf 106115557171361) (lf 106115557171361)) (node (lf 1080990369708572840) (lf 130853695766576) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3473719))) (node (node (node (lf 1155085) (lf 3309953) (lf 1155085) (lf 1155085)) (node (lf 1433767) (lf 6862999535715749363752) (lf 1433767) (lf 1433767)) (node (lf 14698586323) (lf 130853897093200) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 8781641058972081029152) (lf 2023635) (lf 2023635))) (node (node (lf 828750302635278472) (lf 1116998270368809024) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361316282518) (lf 900822192135553076) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344076) (lf 999873890375827464) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139105067049149) (lf 999920069864292432) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14966841503) (lf 8264979098121896673304) (lf 14966841503) (lf 14966841503)) (node (lf 139100906021037) (lf 1117024664016584800) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930162520101) (lf 8781541968785162420236) (lf 59930162520101) (lf 59930162520101)) (lf 141303956250849)) (node (node (lf 11342766245) (lf 9297969746852769595420) (lf 11342766245) (lf 11342766245)) (node (lf 15369609417) (lf 12617932860) (lf 15369609417) (lf 15369609417)) (node (lf 1941613) (lf 15838576720) (lf 1941613) (lf 1941613)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (node (lf 128655344124076) (lf 9298167905236374257692) (lf 128655344124076) (lf 128655344124076)) (node (lf 1035945575865442438) (lf 1071955127940530202) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9298240007367613317292) (lf 7305703371390492999706) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13892968607) (lf 131954280759307) (lf 13892968607) (lf 13892968607)) (node (lf 106114751766697) (lf 8486511172588747358248) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510272597) (lf 87970057289736) (lf 6510272597) (lf 6510272597)) (node (lf 16443547861) (lf 999889283538616356) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 6862891440528599253016) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 1117002671233892410) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612319) (lf 130851279847436) (lf 140202699612319) (lf 140202699612319)) (lf 69826438225983)) (node (node (lf 106113677893777) (lf 1080987066072563736) (lf 106113677893777) (lf 106113677893777)) (node (lf 8523341883) (lf 1112479277041090568) (lf 8523341883) (lf 8523341883)) (node (lf 13208400242012120989734) (lf 108861986488346) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3260685))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 9371720695450234617886) (lf 11879686285) (lf 11879686285)) (node (lf 1925339) (lf 1112511164757819428) (lf 1925339) (lf 1925339)) (node (lf 140203907735727) (lf 6936714450018637217824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1204243) (lf 954846693550620696) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 900825490133614636) (lf 1466531) (lf 1466531)) (node (lf 6241869851) (lf 8117261021547782684680) (lf 6241869851) (lf 6241869851)) (node (lf 2056315) (lf 990888681219424304) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 8264898033328603856920) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026797) (lf 9371954901322555981888) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338081) (lf 720652911562194956) (lf 6510338081) (lf 6510338081)) (lf 9408965512754617893054)) (node (node (lf 29140078370853) (lf 7084261378811794538524) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738222010417) (lf 1112473779751305228) (lf 35738222010417) (lf 35738222010417)) (node (lf 15503794345) (lf 108862657576996) (lf 15503794345) (lf 15503794345)) (lf 3211569))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707709976289488437388) (lf 9150620975343705309214) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 1071965574978715718) (lf 16040714439) (lf 16040714439)) (node (lf 141303419347121) (lf 8117459193125526880288) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429642887) (lf 864785696119324716) (lf 14429642887) (lf 14429642887)) (node (lf 1515699) (lf 9298167914032467279916) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 8781388844198808289288) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732019261) (lf 1071965570347958342) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10551960982613844549654) (lf 8264925054926368129048) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 68723570810925) (lf 9150548947436481200212) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490593) (lf 8117360102938608271372) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002353)) (node (node (lf 11745435815) (lf 7895981168451274506268) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 1112518859728715788) (lf 141300197728417) (lf 141300197728417)) (node (lf 1925227) (lf 120958896275516) (lf 1925227) (lf 1925227)) (lf 3391803))) (node (node (node (lf 9887652997285959254020) (lf 1008889885857349643) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452263) (lf 8486313014205142695976) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 140746079264848) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 6936768495413189017636) (lf 1859795) (lf 1859795))) (node (node (lf 50031738724379) (lf 123158725263456) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639449) (lf 9297996781644673400884) (lf 3825639449) (lf 3825639449)) (node (lf 9298154428528259072156) (lf 8191345235418162102280) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224653533) (lf 1062971565098647632) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53328528793629) (lf 9297996766251510611992) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557073053) (lf 9372063005305799114848) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876195) (lf 1062926485121794060) (lf 1876195) (lf 1876195)) (lf 9482770506747171700960)) (node (node (lf 11879653541) (lf 9297996768450533867548) (lf 11879653541) (lf 11879653541)) (node (lf 116561924391044) (lf 1466448) (lf 116561924391044) (lf 116561924391044)) (node (lf 1639378441399517284) (lf 129757136912476) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293511)))) (node (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 9298194926834138529820) (lf 33538393350181) (lf 33538393350181)) (node (lf 1646729) (lf 87966299349024) (lf 1646729) (lf 1646729)) (node (lf 69826438291503) (lf 8707655920994969059354) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 113261375897744) (lf 131955757334539) (lf 113261375897744) (lf 113261375897744)) (node (lf 132504104607913) (lf 9298185926231953539112) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510272537) (lf 108860778528776) (lf 6510272537) (lf 6510272537)) (node (lf 1040503) (lf 8191345250811324891172) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025421) (lf 1080949682676662296) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638710399003) (lf 1080987068354265146) (lf 34638710399003) (lf 34638710399003)) (node (lf 8265145767599913156766) (lf 6493947545257412608012) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 115457138711701987074490430)) (node (node (lf 123708011454617) (lf 8486529178191163850776) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575611) (lf 1112497968739041288) (lf 12953575611) (lf 12953575611)) (node (lf 16040911015) (lf 130852219371546) (lf 16040911015) (lf 16040911015)) (lf 3195163))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 15906218149) (lf 8264952079822667284510) (lf 15906218149) (lf 15906218149)) (node (lf 1679501) (lf 1112497971423395888) (lf 1679501) (lf 1679501)) (node (lf 8855513644349823500462) (lf 8707601881097975398432) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 945853788618670227) (lf 1116976280136253464) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11363716799950966136882) (lf 131954818514988) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832853203) (lf 6493974564656153624584) (lf 14832853203) (lf 14832853203)) (node (lf 8523833403) (lf 8707854091473201627184) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719763613) (lf 6641602569237720039448) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504349) (lf 1144046259633373248) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510321745) (lf 8781370831999322030092) (lf 6510321745) (lf 6510321745)) (lf 70927023841345)) (node (node (lf 99517413531813) (lf 9297870667660967264284) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862469153) (lf 806241099718197260) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711983273) (lf 129753378816036) (lf 16711983273) (lf 16711983273)) (lf 3375413))) (node (node (node (lf 6198790635083801870468) (lf 3539325) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1360147564766552102) (lf 6641602578033813061672) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 1958095) (lf 120958292295760) (lf 1958095) (lf 1958095)) (node (lf 1007715) (lf 9445624766435030515744) (lf 1007715) (lf 1007715))) (node (node (lf 2214797321) (lf 864790094165835828) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 9150422825756193669166) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861148) (lf 7305757404690416893960) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727329366109) (lf 8781641079862801956934) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805829783) (lf 7084360455804573614104) (lf 10805829783) (lf 10805829783)) (node (lf 95509714816837451367415836) (lf 1080987070233313366) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1153045214564941984) (lf 7305757406889440149516) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358969537)) (node (node (lf 1384489) (lf 1080959578549895196) (lf 1384489) (lf 1384489)) (node (lf 141300197630113) (lf 1153019920293822476) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726115) (lf 13288210502) (lf 15906726115) (lf 15906726115)) (lf 3277117))) (node (node (node (lf 112711552868493) (lf 131951998779403) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622125) (lf 7084387486198430908456) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443482325) (lf 5903588682303826657288) (lf 16443482325) (lf 16443482325)) (node (lf 8389599349) (lf 8707655926492527198244) (lf 8389599349) (lf 8389599349))) (node (node (lf 85232590957989897477251082) (lf 1135024763506229334) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 131954818580532) (lf 8120705081) (lf 8120705081)) (node (lf 53332690001951) (lf 8781650052977196253192) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664527037) (lf 1153051255569743952) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10625756950164884652056) (lf 963880281621315608) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971869) (lf 1135043461646352504) (lf 139100905971869) (lf 139100905971869)) (node (lf 1941733) (lf 8707854071681992327180) (lf 1941733) (lf 1941733)) (lf 9482770504547611443392)) (node (node (lf 12416589993) (lf 8486367050803601473564) (lf 12416589993) (lf 12416589993)) (node (lf 1630279) (lf 14899634270) (lf 1630279) (lf 1630279)) (node (lf 1639378441399468076) (lf 130856782774366) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3244363))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 12550791341) (lf 1008916278163537948) (lf 12550791341) (lf 12550791341)) (node (lf 12027736550504384708614) (lf 806234503587856410) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104127590573) (lf 7305631313796454940698) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828892453732493) (lf 1116985074618007563) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1369129474381430828) (lf 7822284270745919422504) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122609976631495) (lf 630578719991365640) (lf 122609976631495) (lf 122609976631495)) (node (lf 7852564533) (lf 8781496945983028166692) (lf 7852564533) (lf 7852564533))) (node (node (lf 102815008776339) (lf 138554572406908) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 9298167918430513791028) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424664121374) (lf 96766418878476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345000124) (lf 8781713149551467921500) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 106113677910173) (lf 7896161310237346398232) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808193998979228) (lf 1112466082901360648) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443613413) (lf 9445732841830971326476) (lf 16443613413) (lf 16443613413)) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3408231) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 9372062967922403770396) (lf 59926672416781) (lf 59926672416781)) (node (lf 876635) (lf 846775147242684452) (lf 876635) (lf 876635)) (node (lf 13503584176538181550126) (lf 8707755000186771390490) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805715081) (lf 702645114417414168) (lf 10805715081) (lf 10805715081)) (node (lf 8855301943827497320592) (lf 6862999537914772619308) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120967193) (lf 130851011411976) (lf 8120967193) (lf 8120967193)) (node (lf 2023639) (lf 8781713118765142343716) (lf 2023639) (lf 2023639))) (node (node (lf 51131384602653) (lf 8486213926217247342616) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845873339) (lf 1008916280579457088) (lf 16845873339) (lf 16845873339)) (node (lf 1843297) (lf 8191048000041778364428) (lf 1843297) (lf 1843297)) (lf 141304358756543)) (node (node (lf 8265006124671624741008) (lf 1135039057694261272) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325087) (lf 1062947927477813256) (lf 12819325087) (lf 12819325087)) (node (lf 15504023753) (lf 10738073632) (lf 15504023753) (lf 15504023753)) (lf 3211553))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 9150422816960100646942) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 1112510066856788028) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363565) (lf 8191147090228696973344) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268893331) (lf 131951865495580) (lf 10268893331) (lf 10268893331)) (node (lf 846777897163571364) (lf 9150539918246993887276) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14967070875) (lf 8781370829800298774536) (lf 14967070875) (lf 14967070875)) (node (lf 17114816747) (lf 8191246184813662093372) (lf 17114816747) (lf 17114816747))) (node (node (lf 8117414157133615939724) (lf 8264916047727113371672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221977645) (lf 131955758268502) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010313249) (lf 738667310071709708) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590849)) (node (node (lf 8412490009117514285188) (lf 8412471988117571960860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744817) (lf 135799081926668) (lf 141300197744817) (lf 141300197744817)) (node (lf 16711753897) (lf 120958090969136) (lf 16711753897) (lf 16711753897)) (lf 3522869))) (node (node (node (lf 7379454317793767399556) (lf 3539327) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12819243183) (lf 6641611585233067819048) (lf 12819243183) (lf 12819243183)) (node (lf 184724396580942) (lf 129754385449040) (lf 184724396580942) (lf 184724396580942)) (node (lf 2007251) (lf 1153009474127659040) (lf 2007251) (lf 2007251))) (node (node (lf 87971199107208) (lf 1135009370343440442) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564823) (lf 9150620984139798331438) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 8781541966586139164680) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768189) (lf 8781713137456840015942) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12819095707) (lf 9150395792063801491480) (lf 12819095707) (lf 12819095707)) (node (lf 103916399665325) (lf 1080990369439334496) (lf 103916399665325) (lf 103916399665325)) (node (lf 15369789603) (lf 8117459182130410602508) (lf 15369789603) (lf 15369789603)) (lf 141304224751809)) (node (node (lf 10920724719606218145828) (lf 8264952078723155656732) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602263833815416992) (lf 16577232932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1958123) (lf 140750776959046) (lf 1958123) (lf 1958123)) (lf 3408193)))) (node (node (node (node (lf 548871) (lf 3178845) (lf 548871) (lf 548871)) (node (lf 15772115119) (lf 8486511165991677591580) (lf 15772115119) (lf 15772115119)) (node (lf 963883583378350214) (lf 98416626106394) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8855504637150434525356) (lf 738675006653104154) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11745353873) (lf 131952938418187) (lf 11745353873) (lf 11745353873)) (node (lf 97318524493969) (lf 9298023796645367906344) (lf 97318524493969) (lf 97318524493969)) (node (lf 1108003719927611542) (lf 8781280757807751200776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549861) (lf 8707755005684329529380) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983952629915) (lf 1144052853481914492) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 8265006138411358617658) (lf 12953526425) (lf 12953526425)) (node (lf 123710025162911) (lf 120955675049996) (lf 123710025162911) (lf 123710025162911)) (lf 2089087)) (node (node (lf 88521223381137) (lf 8412679151501408124952) (lf 88521223381137) (lf 88521223381137)) (node (lf 8523358271) (lf 806232303356608520) (lf 8523358271) (lf 8523358271)) (node (lf 61029808365639) (lf 90170288537626) (lf 61029808365639) (lf 61029808365639)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3178861) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723149) (lf 9297915704756752678942) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925325) (lf 990890335318802468) (lf 1925325) (lf 1925325)) (node (lf 140203907735783) (lf 1062934181703188506) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 97317584773261) (lf 837753103238774808) (lf 97317584773261) (lf 97317584773261)) (node (lf 483379) (lf 7084387488397454164012) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 6493947543058389352456) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 8191246178216592326704) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914654638235) (lf 6862945483724127797272) (lf 103914654638235) (lf 103914654638235)) (node (lf 9224227824150620029082) (lf 1080987068756918336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051105) (lf 6493974566855176880140) (lf 53332690051105) (lf 53332690051105)) (lf 9445881521099734106302)) (node (node (lf 1368227) (lf 9372080980121890029592) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 12013633548) (lf 17114325151) (lf 17114325151)) (node (lf 16175128745) (lf 130852622024736) (lf 16175128745) (lf 16175128745)) (lf 3457321))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 130304812884133) (lf 1080987066475216926) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731143) (lf 999907980940656710) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363505) (lf 8117414157129253093408) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671546515) (lf 1008898685172187176) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675319574692) (lf 9371909854331165917228) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810525) (lf 8117306057544056471560) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 990900775847329862) (lf 16846119099) (lf 16846119099))) (node (node (lf 52229017165851) (lf 9371720692151699734552) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311917) (lf 136355549610104) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010214945) (lf 8781388846397831544844) (lf 70925010214945) (lf 70925010214945)) (lf 14167680482238421467200)) (node (node (lf 3154452519) (lf 6641602571436743295004) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728441) (lf 1112511163147206668) (lf 141300197728441) (lf 141300197728441)) (node (lf 1117019166727536808) (lf 140749300564016) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3506487))) (node (node (node (lf 1206980094170578948) (lf 123154966773771) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040452263) (lf 7084360464600666636328) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 135805658841168) (lf 14295916691) (lf 14295916691)) (node (lf 2056419) (lf 9445723845626832846880) (lf 2056419) (lf 2056419))) (node (node (lf 101165808427144) (lf 1135012668878323776) (lf 101165808427144) (lf 101165808427144)) (node (lf 1515577) (lf 8264979113515059462196) (lf 1515577) (lf 1515577)) (node (lf 8265136760400524181660) (lf 1062924286098538504) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224719085) (lf 1062970465587003472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8191210140627843104918) (lf 8412553050711841521688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100906021021) (lf 1135039062526099552) (lf 139100906021021) (lf 139100906021021)) (node (lf 64328745918501) (lf 9445624755439914237964) (lf 64328745918501) (lf 64328745918501)) (lf 141303956250817)) (node (node (lf 11879653543) (lf 7084387479601361141788) (lf 11879653543) (lf 11879653543)) (node (lf 15369674953) (lf 13289021510) (lf 15369674953) (lf 15369674953)) (node (lf 68726792478821) (lf 15972810832) (lf 68726792478821) (lf 68726792478821)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3342685) (lf 1335429) (lf 1335429)) (node (lf 128655344107682) (lf 9371954881531346681884) (lf 128655344107682) (lf 128655344107682)) (node (lf 1646791) (lf 1112519960179884058) (lf 1646791) (lf 1646791)) (node (lf 1957999) (lf 792718202181648410) (lf 1957999) (lf 1957999))) (node (node (lf 95668115996806) (lf 123158724870155) (lf 95668115996806) (lf 95668115996806)) (node (lf 106114751766673) (lf 1080987067146305576) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120885333) (lf 90169080578056) (lf 8120885333) (lf 8120885333)) (node (lf 16443547829) (lf 1062939679261327396) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236557) (lf 7084252369413516525592) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 1135017069743407162) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 140746884644876) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634747966)) (node (node (lf 123705863938193) (lf 9150593950447406153752) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228243487) (lf 806241099449761800) (lf 4228243487) (lf 4228243487)) (node (lf 16040911075) (lf 10335420442) (lf 16040911075) (lf 16040911075)) (lf 3293453))) (node (node (node (lf 1543577607) (lf 3342701) (lf 1543577607) (lf 1543577607)) (node (lf 15906250925) (lf 8264925058224903012382) (lf 15906250925) (lf 15906250925)) (node (lf 128657491869900) (lf 1062947929356861476) (lf 128657491869900) (lf 128657491869900)) (node (lf 140203773452463) (lf 738678305187987488) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812127763) (lf 963853892805378072) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 8265006130714777223212) (lf 1466515) (lf 1466515)) (node (lf 6376087579) (lf 8191047997842755108872) (lf 6376087579) (lf 6376087579)) (node (lf 8523849851) (lf 999895880608383024) (lf 8523849851) (lf 8523849851))) (node (node (lf 121508719730843) (lf 8486258962213521129496) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026781) (lf 9298194946625347829824) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329681) (lf 8117288045344570212364) (lf 70925010329681) (lf 70925010329681)) (lf 2105473)) (node (node (lf 55528894308389) (lf 8264852999531353325596) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738221944865) (lf 1112477078286237708) (lf 35738221944865) (lf 35738221944865)) (node (lf 16175112393) (lf 11006509092) (lf 16175112393) (lf 16175112393)) (lf 3244337))) (node (node (node (lf 1188972293469052934) (lf 3375485) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1433647) (lf 9298194927933650157598) (lf 1433647) (lf 1433647)) (node (lf 1695943) (lf 1112519963132674118) (lf 1695943) (lf 1695943)) (node (lf 17248952497) (lf 8191246169420499304480) (lf 17248952497) (lf 17248952497))) (node (node (lf 1253401) (lf 131952939237420) (lf 1253401) (lf 1253401)) (node (lf 1564857) (lf 9371954890327439704108) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 7305703361494888349704) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889492573) (lf 1153030364848586822) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 88521357615255) (lf 9150368770466037219352) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810909) (lf 1080987070099095636) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474209) (lf 8191147079233580695564) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002337)) (node (node (lf 15503532199) (lf 8264916049926136627228) (lf 15503532199) (lf 15503532199)) (node (lf 106115288670369) (lf 1071933684510515212) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449976939) (lf 122058407919676) (lf 7449976939) (lf 7449976939)) (lf 3440955))) (node (node (node (lf 95117487743109) (lf 1008889885857701912) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583343) (lf 9150395800859894513704) (lf 16040583343) (lf 16040583343)) (node (lf 981902380739747986) (lf 1071977669606621276) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1859763) (lf 7305703376888051138596) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 16107765904) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639541) (lf 7896071253637961613364) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976408625308) (lf 8707854069482969071624) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304224653501) (lf 1071978764487606352) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53330676293661) (lf 8265006119719660945432) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472877) (lf 9372081019704308629600) (lf 139101174472877) (lf 139101174472877)) (node (lf 15369789605) (lf 1071933684510752780) (lf 15369789605) (lf 15369789605)) (lf 9482770506747171700928)) (node (node (lf 101716168319113) (lf 900825489059872796) (lf 101716168319113) (lf 101716168319113)) (node (lf 125358017413252) (lf 974928) (lf 125358017413252) (lf 125358017413252)) (node (lf 1639370194860933164) (lf 130856648556636) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3342663)))) (node (node (node (node (lf 89070240841860) (lf 3318163) (lf 89070240841860) (lf 89070240841860)) (node (lf 26941055082509) (lf 1117024659453181980) (lf 26941055082509) (lf 26941055082509)) (node (lf 647235) (lf 98417028759584) (lf 647235) (lf 647235)) (node (lf 13503584176538450182222) (lf 8117414153830718210074) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 113261375897734) (lf 131956428505099) (lf 113261375897734) (lf 113261375897734)) (node (lf 132504104607889) (lf 9150620980841263448104) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120885273) (lf 9127460872) (lf 8120885273) (lf 8120885273)) (node (lf 974951) (lf 8707854084876131860516) (lf 974951) (lf 974951))) (node (node (lf 51129237069837) (lf 9297861658262689251352) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751533025091634) (lf 9298167921729048674362) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9371954918371161194654) (lf 6936669403027247153164) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358985967)) (node (node (lf 123708011454609) (lf 1080989265095852056) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575599) (lf 98415418146824) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 90170691190816) (lf 15503777959) (lf 15503777959)) (lf 3490077))) (node (node (node (lf 10134560903) (lf 3309935) (lf 10134560903) (lf 10134560903)) (node (lf 12684992653) (lf 8412526032412612132894) (lf 12684992653) (lf 12684992653)) (node (lf 15906611405) (lf 98418102501424) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762365821102) (lf 8781388857392947822624) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2080579607) (lf 1134990678645768216) (lf 2080579607) (lf 2080579607)) (node (lf 11363716797751741530148) (lf 1117002670294368300) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16846135515) (lf 7305631303900850290696) (lf 16846135515) (lf 16846135515)) (node (lf 17114833147) (lf 8781641067768174051376) (lf 17114833147) (lf 17114833147))) (node (node (lf 121508719730829) (lf 6862963498122637312024) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 9298276011418640646208) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838173) (lf 9445453618654073847820) (lf 8657838173) (lf 8657838173)) (lf 70927023808609)) (node (node (lf 95119098552453) (lf 6641584557038233780252) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268288241696) (lf 891811141905858572) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369576617) (lf 130852890460196) (lf 15369576617) (lf 15369576617)) (lf 3391797))) (node (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702695) (lf 6862963506918730334248) (lf 11879702695) (lf 11879702695)) (node (lf 184724396580942) (lf 120954265763920) (lf 184724396580942) (lf 184724396580942)) (node (lf 111830139851395718072385586) (lf 990879885126402080) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410057) (lf 131953476108340) (lf 3825410057) (lf 3825410057)) (node (lf 1564851) (lf 8265006131814288850990) (lf 1564851) (lf 1564851)) (node (lf 12839492372788973043740) (lf 891787498379329544) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 68726792364093) (lf 9445723866517553774662) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12819112095) (lf 7896017195049270280216) (lf 12819112095) (lf 12819112095)) (node (lf 95509714830349899516968988) (lf 9150593984532266614870) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140752589668512) (lf 8117414146134136815628) (lf 140752589668512) (lf 140752589668512)) (lf 141304358904033)) (node (node (lf 26940786663433) (lf 6862999529118679597084) (lf 26940786663433) (lf 26940786663433)) (node (lf 7121298999747529801888) (lf 12013748250) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846266603) (lf 120959567364166) (lf 16846266603) (lf 16846266603)) (lf 3309885))) (node (node (node (lf 95118293049477) (lf 837761893560287243) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622121) (lf 8264979106917989695528) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283858) (lf 6051162634893771505672) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131093) (lf 8781442902787499622436) (lf 8121131093) (lf 8121131093))) (node (node (lf 85232590957988797898440714) (lf 131956428898400) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825541145) (lf 1135017069340753972) (lf 3825541145) (lf 3825541145)) (node (lf 69825498701855) (lf 8781713103371979554824) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664395965) (lf 1153052355081388112) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625756967207516225564) (lf 1008916277895102488) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905906333) (lf 1144050660901109880) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676901) (lf 8781641047976964751372) (lf 15906676901) (lf 15906676901)) (lf 9482761497348356702400)) (node (node (lf 11879653513) (lf 1080969474154692636) (lf 11879653513) (lf 11879653513)) (node (lf 56630687948871) (lf 15839158380) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104396091621) (lf 140752387571806) (lf 139104396091621) (lf 139104396091621)) (lf 3178833))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 15772016813) (lf 1135017067730141212) (lf 15772016813) (lf 15772016813)) (node (lf 127008023060679) (lf 846775146571595802) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127393965) (lf 720660608143589402) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828892453707908) (lf 1116985074618228776) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1369129474381430824) (lf 7896071247040891846696) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 122609976533143) (lf 8117197971152999383048) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 891802891542118436) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073901723) (lf 139654084034686) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 9150620987438333214772) (lf 12416622745) (lf 12416622745)) (node (lf 105785658228184424395685918) (lf 103363488743436) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513899808129212) (lf 9445804943405474496604) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 123705863954589) (lf 8265096191712208519192) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592315) (lf 12013600776) (lf 4362592315) (lf 4362592315)) (node (lf 15906676901) (lf 8781713105571002810380) (lf 15906676901) (lf 15906676901)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3424615) (lf 9463472261) (lf 9463472261)) (node (lf 33538124849165) (lf 9372080982320913285148) (lf 33538124849165) (lf 33538124849165)) (node (lf 12175328519692063621130) (lf 891811143516471332) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 132507192090855) (lf 8781541976481743814682) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456905) (lf 756688309945958424) (lf 11879456905) (lf 11879456905)) (node (lf 8855301943827497287824) (lf 7084360466799689891884) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1549291054145634328) (lf 140746616209416) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2039929) (lf 8707709976285125509168) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 9297870665461944008728) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393243) (lf 1117002671636545600) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510338141) (lf 8707556834106585333772) (lf 6510338141) (lf 6510338141)) (lf 140204578824415)) (node (node (lf 11208532131) (lf 1144046256949018648) (lf 11208532131) (lf 11208532131)) (node (lf 17114325179) (lf 1071955126732570632) (lf 17114325179) (lf 17114325179)) (node (lf 15504023721) (lf 120957017227296) (lf 15504023721) (lf 15504023721)) (lf 3244321))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 1080969474288910366) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 1071960077420576828) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 8707655924293503942688) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671562903) (lf 1134992877669023772) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759972) (lf 8265105209906579554348) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569883) (lf 6493992579054663139336) (lf 14698569883) (lf 14698569883)) (node (lf 17114816731) (lf 8707755018878469062716) (lf 17114816731) (lf 17114816731))) (node (node (lf 990895282651873420) (lf 1080958478769815576) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221977629) (lf 1117010368754810966) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838161) (lf 8117306059743079727116) (lf 8657838161) (lf 8657838161)) (lf 70926889394241)) (node (node (lf 8412526037914533249156) (lf 1080956280014962716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744801) (lf 990890333708189708) (lf 141300197744801) (lf 141300197744801)) (node (lf 1117024664420122824) (lf 122057602613296) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3359031))) (node (node (node (lf 106507) (lf 3211649) (lf 106507) (lf 106507)) (node (lf 131404458762415) (lf 8264925063722461151272) (lf 131404458762415) (lf 131404458762415)) (node (lf 22549364817) (lf 129750358917200) (lf 22549364817) (lf 22549364817)) (node (lf 2007219) (lf 8191345248612301635616) (lf 2007219) (lf 2007219))) (node (node (lf 101165808427158) (lf 1035933477075992640) (lf 101165808427158) (lf 101165808427158)) (node (lf 2023615) (lf 9298194936729743179822) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 9445624753240890982408) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067180253) (lf 9445795924111591833670) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14966579355) (lf 7084387477402337886232) (lf 14966579355) (lf 14966579355)) (node (lf 139100906021045) (lf 9150621011627589025888) (lf 139100906021045) (lf 139100906021045)) (node (lf 1053968771944571042) (lf 8191246158425383026700) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304224686305)) (node (node (lf 97318121824421) (lf 8486313007608072929308) (lf 97318121824421) (lf 97318121824421)) (node (lf 581699) (lf 12013928496) (lf 581699) (lf 581699)) (node (lf 1925347) (lf 14764703824) (lf 1925347) (lf 1925347)) (lf 3440961)))) (node (node (node (node (lf 548883) (lf 3195229) (lf 548883) (lf 548883)) (node (lf 102266259734690) (lf 1080987066340999196) (lf 102266259734690) (lf 102266259734690)) (node (lf 1035941177416278150) (lf 135800021450778) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9298240007368015970476) (lf 8117306067439661121562) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13892837521) (lf 131952938606636) (lf 13892837521) (lf 13892837521)) (node (lf 106114751783057) (lf 9371810772940340330536) (lf 106114751783057) (lf 106114751783057)) (node (lf 1108007568553853078) (lf 9445363544462503018504) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549845) (lf 8781541981979301953572) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983818403986) (lf 5829873772398985314328) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 9298023806540972556346) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 122055186694156) (lf 140202699612375) (lf 140202699612375)) (lf 70927023824991)) (node (node (lf 106113677893785) (lf 9150548914451132366872) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228341807) (lf 738665109102297096) (lf 4228341807) (lf 4228341807)) (node (lf 13208400242012121219110) (lf 96767358402586) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195149))) (node (node (node (lf 1155205) (lf 3195245) (lf 1155205) (lf 1155205)) (node (lf 11879686309) (lf 7895981169550786134046) (lf 11879686309) (lf 11879686309)) (node (lf 1794255) (lf 1112510065246175268) (lf 1794255) (lf 1794255)) (node (lf 132507192058031) (lf 1071941381092147226) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 97317584773257) (lf 864774701003046936) (lf 97317584773257) (lf 97317584773257)) (node (lf 1482931) (lf 1080966176693501996) (lf 1482931) (lf 1482931)) (node (lf 6376104027) (lf 7305604282303086018568) (lf 6376104027) (lf 6376104027)) (node (lf 17249018041) (lf 8707755012281399296048) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506840682651) (lf 7084306412609045069848) (lf 121506840682651) (lf 121506840682651)) (node (lf 1548349) (lf 9150593972437638709312) (lf 1548349) (lf 1548349)) (node (lf 6510338129) (lf 6936696424625011425292) (lf 6510338129) (lf 6510338129)) (lf 9445881521099733975230)) (node (node (lf 1859747) (lf 6641539521041959993372) (lf 1859747) (lf 1859747)) (node (lf 1581121) (lf 693631311851765772) (lf 1581121) (lf 1581121)) (node (lf 16711999689) (lf 96768029491236) (lf 16711999689) (lf 16711999689)) (lf 3440943))) (node (node (node (lf 1188963496369373188) (lf 3473785) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130303739076749) (lf 9298167906335885885470) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1112511167039520838) (lf 7449862223) (lf 7449862223)) (node (lf 17248952557) (lf 8781496943784004911136) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429642899) (lf 810742500590780460) (lf 14429642899) (lf 14429642899)) (node (lf 516153) (lf 1080987067414741036) (lf 516153) (lf 516153)) (node (lf 53332555816989) (lf 8191093033839028895752) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 999907975236288582) (lf 2072701) (lf 2072701))) (node (node (lf 10551816850933027127318) (lf 6862972505321892069400) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 68723839311901) (lf 138554572865660) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490653) (lf 7305703363693911605260) (lf 141302345490653) (lf 141302345490653)) (lf 14167680482238421270592)) (node (node (lf 6912548903) (lf 6862963500321660567580) (lf 6912548903) (lf 6912548903)) (node (lf 106115557105825) (lf 1062926485121556492) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117024664419893416) (lf 108864268189756) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3522871))) (node (node (node (lf 1206988890263601156) (lf 123154966773827) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1564847) (lf 900818892795314216) (lf 1564847) (lf 1564847)) (node (lf 14698602707) (lf 140746078945331) (lf 14698602707) (lf 14698602707)) (node (lf 2056403) (lf 8781650066171335786528) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 1144019868133081152) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 1080966177230372916) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344028) (lf 1071931485487497224) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719069) (lf 1071977664975962192) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1318945) (lf 8486340027006813945880) (lf 1318945) (lf 1318945)) (node (lf 106115557138605) (lf 1144046261780856928) (lf 106115557138605) (lf 106115557138605)) (node (lf 1603345245797105700) (lf 990868890010124300) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 141303956119745)) (node (node (lf 11342766217) (lf 900822190524940316) (lf 11342766217) (lf 11342766217)) (node (lf 14295834757) (lf 16577511494) (lf 14295834757) (lf 14295834757)) (node (lf 68726792478765) (lf 17180917840) (lf 68726792478765) (lf 68726792478765)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 128655344124066) (lf 8486529180390187106332) (lf 128655344124066) (lf 128655344124066)) (node (lf 13490512009) (lf 738678303241830432) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324327) (lf 8117360110635189665818) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 113260302041222) (lf 16107765827) (lf 113260302041222) (lf 113260302041222)) (node (lf 132504104607917) (lf 9150593959243499175976) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167513) (lf 96766150443016) (lf 5839167513) (lf 5839167513)) (node (lf 16443416757) (lf 1071946878650286116) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477275) (lf 7895909108658213191704) (lf 33537319477275) (lf 33537319477275)) (node (lf 9150449853405299277976) (lf 8412724206189379584058) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699514015) (lf 5903651734897633214476) (lf 140202699514015) (lf 140202699514015)) (lf 115457138711704186634616894)) (node (node (lf 123708011454621) (lf 9298167903037351002136) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341871) (lf 846775145363636232) (lf 8523341871) (lf 8523341871)) (node (lf 15504007367) (lf 120956614574106) (lf 15504007367) (lf 15504007367)) (lf 3326221))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 12684992677) (lf 9150368773764572102686) (lf 12684992677) (lf 12684992677)) (node (lf 1810637) (lf 1071955128611618852) (lf 1810637) (lf 1810637)) (node (lf 9372026984762366017742) (lf 8117306070738196004896) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10403111059) (lf 1008889889079164952) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 1080969475228434476) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 8707556831907562078216) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1062946276331094064) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638221) (lf 9150341748868272947224) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311931) (lf 1117024661869101120) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332689952801) (lf 8191075021639542636556) (lf 53332689952801) (lf 53332689952801)) (lf 70927023841401)) (node (node (lf 95119098552483) (lf 8412426952121298173980) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862567473) (lf 806234502648332300) (lf 70922862567473) (lf 70922862567473)) (node (lf 16175112361) (lf 120957285662756) (lf 16175112361) (lf 16175112361)) (lf 3260721))) (node (node (node (lf 1188972293469052932) (lf 3391869) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1360121175547961382) (lf 1144046257351671838) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 16040845519) (lf 1153030364848906310) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011731837104) (lf 8707755003485306273824) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18143619768329) (lf 864786795630952494) (lf 18143619768329) (lf 18143619768329)) (node (lf 1515687) (lf 8486313017503677579310) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861204) (lf 8117360100739585015816) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492541) (lf 8191345269503022563398) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10805829787) (lf 9297942723055982067736) (lf 10805829787) (lf 10805829787)) (node (lf 68723570745373) (lf 9150593983432754987092) (lf 68723570745373) (lf 68723570745373)) (node (lf 140752589668572) (lf 8707655913298387664908) (lf 140752589668572) (lf 140752589668572)) (lf 141304359002305)) (node (node (lf 15503581351) (lf 1080958479038251036) (lf 15503581351) (lf 15503581351)) (node (lf 141300197695665) (lf 1071955127001006092) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255283307) (lf 129754989428796) (lf 8255283307) (lf 8255283307)) (lf 3522875))) (node (node (node (lf 95118293082253) (lf 1134992876326060043) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 9297969753449839362088) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 76974940848136) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 792723699739787300) (lf 1728691) (lf 1728691))) (node (node (lf 85231410240267290920763402) (lf 1008923973939626070) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543145) (lf 8265006135112823734324) (lf 4362543145) (lf 4362543145)) (node (lf 1826911) (lf 8781641045777941495816) (lf 1826911) (lf 1826911)) (node (lf 141304224522429) (lf 1153043558988234832) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 53330676293657) (lf 1080969473886257176) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472861) (lf 9150621013826612281444) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789605) (lf 1152998479011381260) (lf 15369789605) (lf 15369789605)) (lf 9482770506747171569856)) (node (node (lf 12416524453) (lf 7896071240443822080028) (lf 12416524453) (lf 12416524453)) (node (lf 125358554284164) (lf 2023504) (lf 125358554284164) (lf 125358554284164)) (node (lf 1639378441399517228) (lf 140752253354076) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3162443)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 1135039057962696732) (lf 59926672416805) (lf 59926672416805)) (node (lf 745551) (lf 87968916832288) (lf 745551) (lf 745551)) (node (lf 13503584176538450182190) (lf 891797393983979546) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9731940489) (lf 131956428505155) (lf 9731940489) (lf 9731940489)) (node (lf 7084346957107568115856) (lf 9298275998224501112872) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120967253) (lf 120955406614536) (lf 8120967253) (lf 8120967253)) (node (lf 2040055) (lf 8781641061171104284708) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569883) (lf 6198817661073102192664) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550665754) (lf 9150611983537613340730) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161129118) (lf 7305604284502109274124) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358985951)) (node (node (lf 7084274890716363292816) (lf 9150620972045170425880) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575583) (lf 74774777298952) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 96767761055776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 15906349229) (lf 9150395795362336374814) (lf 15906349229) (lf 15906349229)) (node (lf 14832738445) (lf 135801497845808) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762097385646) (lf 7305703374689027883040) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5838675991) (lf 810733704497758236) (lf 5838675991) (lf 5838675991)) (node (lf 103916265447589) (lf 1144024268058640428) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 8117288043145546956808) (lf 14832853147) (lf 14832853147)) (node (lf 16980599019) (lf 8707863098672456384560) (lf 16980599019) (lf 16980599019))) (node (node (lf 846764701413228684) (lf 7084324427007554584600) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33539064438813) (lf 9372062987713613070400) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321697) (lf 6493992581253686394892) (lf 6510321697) (lf 6510321697)) (lf 70927023808577)) (node (node (lf 125906229469349) (lf 6862945485923151052828) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288176160) (lf 1112497969007476748) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16712081609) (lf 103365904662576) (lf 16712081609) (lf 16712081609)) (lf 3424565))) (node (node (node (lf 7379454313395251101828) (lf 3383707) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819243183) (lf 7084324435803647606824) (lf 12819243183) (lf 12819243183)) (node (lf 184724396580942) (lf 122057803939920) (lf 184724396580942) (lf 184724396580942)) (node (lf 2023669) (lf 999887084515360800) (lf 2023669) (lf 2023669))) (node (node (lf 88520954929289) (lf 1135006071808557108) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466535) (lf 8486511175887282241582) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441811996) (lf 8117459179931387346952) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658288700) (lf 8707863110767084290118) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14966595743) (lf 8264952076524132401176) (lf 14966595743) (lf 14966595743)) (node (lf 106115557187757) (lf 1135039061855010902) (lf 106115557187757) (lf 106115557187757)) (node (lf 140752589652128) (lf 8707709956493916209164) (lf 140752589652128) (lf 140752589652128)) (lf 141304358904001)) (node (node (lf 26940786647049) (lf 7084360458003596869660) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602264933595545776) (lf 10737836064) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1941739) (lf 122059079008326) (lf 1941739) (lf 1941739)) (lf 3326269))) (node (node (node (lf 112711552966797) (lf 837761894164414504) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605737) (lf 9150422822457658785832) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 6493884492663606050824) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 7305757420083579682852) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590957989897410068490) (lf 131956831551590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639529) (lf 8265105214304626065460) (lf 8120639529) (lf 8120639529)) (node (lf 69825364418591) (lf 84671790792716) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104127525053) (lf 8707863122861712195676) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10625756967207516209176) (lf 131954818351128) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7084401006900703232156) (lf 1144052859924365436) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 2007269) (lf 9445723834631716569100) (lf 2007269) (lf 2007269)) (lf 3547567)) (node (node (lf 12416524425) (lf 9150449837458353291292) (lf 12416524425) (lf 12416524425)) (node (lf 12027736550504854511682) (lf 16577822828) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132507057823917) (lf 130857722298476) (lf 132507057823917) (lf 132507057823917)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p27815 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25a800c4211bc217dc41788531fff1ffc7fb4ffd80423ef27fdc35906323fe62f282169fef151c2334fe59ad2110c211878f1fca01c401d8121012e029472b4ff5824201c27f9c4c502153fc63cb87e1100e119a7f7c4e71fd72ae403b88ec9d8b108476f8feb1d893fb621f80a102720202725c4211cae392c7f5c2230bed3fa628f8b2d1fcf18a432b4fe58f1e20bc21085f719c635a47f1c02100dd3f8623382891fbf3ec44024fdb8ffe119a7dec4211fa13ee635286a10a453c1e35286a10a3138160b583ab013931d60d4801c8f43192c31d41538a761e840a98449008e151c21b84291f763c1a594c0a9141309a404c47b182be3ee23d0c53b02a6111421b85471db91b4e010805085830c8c08641539f7a054c16044079cae3f3c69842c18a760b0218dc15f02ce3812160c437088a1124292842b08523b6c390851f02be152472941d78352094a0a9cfbd085610a429281530a321c8428d84370a920c6a0a9c549086e3ef424284870d4a3f6c160843908921084292842b0852054c18d851f0e3e1c9429d843708523b2c63a8f051cd6011c04b809d045a02a405282551d7a33dc010806f0f2a105440e840f10661ee40eb85970bea0a0c17586790ad2076c0ef8e9f006206a416181c68637112429d815f1cd5054e21b8525085610a4390851f063614ec203811b02a5101e0af81671c110c6e29d815f1c99054e20f8423085210ac29287210a3e052c7be80ef086e111c22484210a76101c11685f700e21b4c3ca878d103a21443dc879901f60c6c390843700d61cd42168429080e08b42fb833702a6057c72182710e33193431e440782be39a20a9c42d08520a141448255039a190412d84070f621fa44328719165228240c28144818303ec07e80c10f42054a7eec1a9042d3f6e21b8fbd08761124292842b085214ec6be85490e4234d40af851e9fb31c8428f46f180560182372c6e50de219e27ebc041082e103a160c2c1008e10a47dd42c1808e14942248fbd087214ec210842b085210dc63a8f050a9239ac0af851b012e027424384850152029412a8ebd19ee0894010806f0f2a105440e840f10661ee42ce85970bee0a0c36781db03be3a7c28f83d30d421c7c39282eb0cf21abc1608317031a08dc1c24fd5846e3f4e0d481c49efb20b44198851103a1e643ca8f7c9fa33f140374fcf8dba08b40938fcd8bee3c740384fcb9f46204a7e4c3c707b20baa7e3c2b5056600727e2cf1d0bed3efe29d85491ccd3ef621b84291f7e3ef40238fba9f87038402e4fc18a7635e27dfc445088e14ec76b4fbd888e112429d8f009f77166420a840e9f7309c404e4fb78d9e17da7dac77d0c661dda7d9c27101313ec640e87b89f5f055c0854fad82be146a7d5cfab1f5a14bc29d8f029f5b3eac77885271ded3eae29885470a7a3baa79cc43d1e713ea602f805d0622039a7d3c15b02ba0baa0dec1cf03793e962a184669f4720744194fa18876021a290c03107ed1476290842f0a393e7e21884330a3518a6318862908693e76067848a9ed31a841d38f688e5f1a843974f9b86d61b0c3814f99855e0c1c1644f979a5a04747214f958aa213c27c9c06f1f23117c7c7c7970fc2201a7c6c3a107bd21764228786907f20fc42e4f8b90a620ba795c69f1e553e2618a8f2a9c2f048c70b431f855a03c418f4f87855a0c7a7c2c7e31f07217c42e4f8185ca0f8a7bfc19307c13df6036800501f13dee78f878c9ef311a42464f77902e21443fe4f75909a1efa3e8c85f0fa132a608e8ca88ae315c433c47c59b220aea180c2ad072203c434c8301017a1f127b9c39f07c53dc633787049e8f0eac31d45fd8d1a17f214dc30b07420a6c1ef47c582a21e861688f470f411dfe3bf87c485770aac15d4f6f8d421af4395483f90be211a3d6c83f0f59134e26980f11b2d3db63f3884b909a212a166c2af05993dae35e87028bfb17f43814d918f7a2122420cd91023a374a414c83f10511e063c088410cb91ef642c87bc9ed31b2439747c78f021f1c1684f678246362a7b2c11d022a369a7b1c2b10d421b2433c42c7855e0b1a165c2af05953d8635c831d855a0c727afc6bd0e593d762ef8f5b835208427acc0c501d11c2e4a4849f12811c1e25f810a858b0abc16246618e1619843834f57938229b419d8a7a9eab0bec17a8a6c950f1a94065846909152a16347870887cb2a2c5438495150903b6330866f08f9039607682d901c90f861f282d507c13d4e59b8b7b0e762df27a8c1391e9f00bc04043c587ae0f141754f4d85c60f7a78ac02f1e29096612c8f4b85a23d263d78f47909a1f224c7c02f0876020a4c4c2450105261e4c38989131e124c4ca49879e8a262c24a89869e8b126424f89849e87009410e806f05063d063c788530f653c6e04b809900be017406883a906223c6a79fc2630c753cf63c98f3b9076204279cc5df08693cde2ec84349e6b09043064f33898219e2798c4c5086901be033806e9e5f077c796c03900a13cae34386b09e53098404c41fd83fa017a793c30d07c51fae42887ea9e4b0b443dd885f0f8d3c8e0fc805e9e43037c1754f1f90a21e6278ec833103a1e5278dc6a303aa0baa78cc3a70d920cb278bc45b01393c5621d83f49e270c340cc80ea9e23075c2cf4f0f8196122a786c1fb03da0baa0dec5610b1d06de0db81bd0039) (ReplayFast.packedGroup 6 0x85c00c809c9bcb376c2248de50dae37826f2c44302be378c8098de49caf3f2417586af0ef939562238dde9203347c22189010f52358c7288ecf0e3604841da87950f1e207442987b90f4a0a1412a9059013200ec81a8cdc8f53347c22184471caa359c1da871b02421e543c7881d10a61ee43d2828504aa395c04c809b0076052c3d48ce09caf111c72a8ff51acd240621b8d1f03c61b3c13b8443097224047688d631ca21b5c38d8121076a3b543ca878f0a9e207442984f10f721e9414282551cae394404c809b0076052c3d48cdc9caf110c058803b20960272480c4371a3e09dc22184491d8a413c72b8d691dca0ed438d878f10a61e9482680b11202209c2a6814b02f9413672b83b51a3e35a438d8795103a1ee414282550f1e214c3d28ec5088600ec826504f886e078c36b904f12033b142248d1f03c61b3c2218da320b60ed438d87950f1e207442987b90f4a0a1412a89010135413e0f186d7089210dc68f86cf04ee110c058803b1b46413c82dc4b91ada35ac2a79013209613c2827c3b51d8a110c827871aa0b3358c7288ff582423fd282bc28502fa09540a5809ca0a3111c76f4ff584ee02c401d8443084641446b18e511d9e01c41da87950f1e207442987b90f4a0a1412a809d02963fd2828c03b0886108c2238e5520a2359a82ad0531da6113c76750538892111c7705051876a01c4827c7950f1e207442987b90f4a0a1412a904d92020272825c167027d3dae25c90131ed6147a824c4c50219411e0d782169fb3154c7ec50458632084a821cedf1f9e3b5a820c423084235b47738fcf1db940fe390863ca07b1a1c3844c57805a315a81dc4b9205140e60ef8db2a06f06a410750358a66036c0bf50278256409c040503395020cc453b5031861a0f72817c52b09b540b618583dea057108c20f882d1066214440e87990f2a03e40028072a04f10ac085486390a21e6443180faa04b108c2108ee51ad63f3c76d502180223eca80cc013021d3fd6299817c9efb10cc10b41e383c6376a763c239041d3b1668481211b45396e41d87da9a3f088c1108d68995f1f843cb49018296240238dc4231fe9078e38d844703c6057c6ef4863863209c42f282171023006404c41e39b9e112476384470886108c0f18e551d8a0ed4417883310a620743d98795050a09544088ce10076026404f8ff51acd20460f184471caa3b14418883b1022218c76b83b508923b1c41788530f660a243d28edf0e36052c7fe81df1ace3a2c21f802d0f52044c62bc239010d2e6e324871d0c791ea606d8178863720ec3d441e383c61124763871b0296059c72d831b076a2e6c657811718ad32be22184211c4a32bc2fb803b013e20bc04c885304aa338e3d9828498af110c2108c570bee338c01d809f1f65315e1da8c5697370ed438d814b08923b1c13b8b9b0242045c68f4b9b884610845cd8d1f1f9a38925cdc42308423df42fb8d6900e22e6c3c74f7d8846107c4168e4b90a21e6407d82711a630c640ebc5e5042e075c109431b88923b1c38d814b02ce396c2218423083e392c65e831b007609c404c809f1a62046c7be480f90a6203a0f1c71b08923b1c21081e30bee37823dfc6490f5f179431e41e382ce052c417883110a620ec3d287b30fb6368c1da8285051207340f181df0f5e045c6c947af82f20d641ae80d7055a0e3c32cc659109a1ebc12d46598f921efc16886590579400600c8ffa9cb711242108ee51cb2389c2fb83b5022e315e4178b9b90a61e94480c54902f9218e20f902a8e37373c2248ec72002111c22184230842396c801871b19c633846728b9b19ce40642a9872119be147c28e8fcf0982320c05080970086123238dce5b08923b1c22384430e36408476f8ee11ffa359c050882784e2026a38dc449088e3b1c800902d088610847748ee718ae198481385f7014220bc04d890510a6095431786330f66240448682850506073c2c9838d0e36209c4268862a04311247638e5b0886154c81080a1013609c46f150218892110c8108721204a147a811c443204540b62218fdb2042409c8098edf1ffa359a813cee71ffa35b2810cee51ffa35aa7edc0a11fda004404b4e5b888e396c7ed8ec5105e214c3ff8fe58a92119a7edce5b08923b1c8008421083e3f946f085f7106220ec4088fdb20563b727edc42108923b1c6f085f7204e110c7ed87210a3e10cc1da8443105e214c3d9828504aa4082815c54320113f6e2248ec7084214946f085f7105e214c7ed50278892108420f8ee51db617dc2a1812510623cec26d4fe588923b1c8008fe5088610fc25c90271dd240a62f28434a04f110c80a87211bc5396e2248ec72002111c2218e5b1c96395472c8721105e214c3ff90270a3e149423350278886111c72a84491cb21c84812c433204709c4810c6490c79405e25c851e9fcb09dc2219017076a3f9442987b3050a095480fc09b203b027480dc03b01613f96210882f0bee3f9280ccce119ca339c809c4b90e42404a80bc4470892110c21184211cb6395472c84070e42394c80ac4b92027153c28f4ec78432404c7638ec9043e404473f50138432086c1118e8d1dca404613885e51eb540362a8900ca01f1534233500d887e04e425c851f09da13c4393868f0e05402e01d809f012d402609284daa00f10ec01790058b060fd2801c03b014a)) (q (ReplayFast.packedGroup 6 0x1fd455b85f5080a1dbc2b4858b0b91246e1da82230886108477786dd0bee20bc418885310761ecc3ed828506b2095418c809d002e0442433c443076a088c2268445084227ec4338445089a27ec0a1844320160ed411182770dae1b747788ce901b6192455b891b1e2623124fbc4450dba1b5c77886cf13ed27ee221900b076a088c2108eef19de1b742fb882f1062214c41d87b30fb60a14144835904aa077c18c809d1d2e006476348678bee20c441d87db10cd27de13b84430c92416a433c35910670c643d1c2710bca3b1238dd02b03c5096e0b981e308961114211842104b60ff67758d711f9e3bca12dc1e3088a05cc12d83b5089a09dc2218bc303c611140b9825b089a108411183fd0296059c38d86dd0bee20cc40e879520e11c6e62e8c591ade3d2471443fd83c61114226817307fa09dc2218271203d189e40f87a287fb108c2108eef1f9e35d212dc4230842398472e8fcf1a6505ce0b98c6f0aba078c12d81e302e631bc8158525088a0ff43138167148d189e0898223076a12e40f18445088610847dc8def0dae17dc417885310ce1d3c3868523148e1c1c05c80b709190ff60f181730e3631bc13b83e120560ed425c843f089a11142218ff518e6143459589fd13ee10d41fe862713f52cae21f84450886139c6f786d716722cac21a83fd0c4e2cd2639c3b5097209dc1f0843f20163ee463989fd086a3f9c31585e30a460274021848d0cca11a438184f298e7088c1da80e518e61b5c7f74c7399e2036c49f8077115d31be0f181730a9e41aa38dc525088a09dc2218da5076a31bc6b98221024231cc38d4c6f888a11342928fe90a9e36941da82770886108411190230296059c63786d70bee20bc4198853103a1e943ca871b1bca412e08b8d20a0470f8480f90230242342a811c2711feb3bf432b86d713fa139c59c4fe98896111413b84431ae23bcc72f822502420ed48258c738f2a1e3c40e88530f721e94142817d04aa052c80f417383c63fd4835817304b5240610c821b20223a523ecc35901f63c7c3ec425b888a37aa0b9c4b904b610fc13b83e1088a110c210822320560ed463985f7105e214c3d9817302ce291c4804ce3889a11146f64901876a10fc13b8ab71202195a55bcab711d105ce13b90590a3e026c7f48fe702e52ade8368ab698e7111436b8dee84b7096c2258445084235c477b8ef3044a1b5c7e2904a84b711342228277088612e46d283b504b62f0e6318c671ae6088438d8795103a1ee41428255203e052c0b38f491c59096e1da844d088a10841118ce30296059c63786d70bee20b4417883110662144429883b103a1e643d987db0f2a1c6c14482851786348408b80b5839a1134211841f06b20d7415682f1071e03e405a825a98df35dc6398c6f1e9238c2671c223076a09dc22684450886108480f851f04aa408c36b85f7105e214c671502387c23bf4638863320453fd60f1844d089611142218ff518c63bcc6338ef91cc212e4809814b02ce38b47a48d73087e40a27a4c117076a108c20f82210e361e543c6878f103a214442987b90f321e94142828901f203ec0bc81cd071e02d417e825b85a23d2412d4ff583c63fd4225844520e637a283acd310cf141ce21f844d088a12e44808dec948f045c6ca4173948e2adc0b9906d80ee27f2815c4451b493fd621082231fea17dc419881d0f2a078c815904b889611146b8871b1cbd40ae0f1822308423fd42fb8833103a1e54836882f10a61ecc22282770886412c80986e3029605ac0b3902b076a1c6c1428bc104aa0cb40eb50718e36342a815cd331c0e046c815506d889a1114731871b1ae9412e11181e3089a111421b904a9feb41b436781e31fea41aa837c5690be93fd621f844d088a110c7fa8deca0db078c21b86cf04461134222904b20d7112c2228de8a097110c25c84f11fea35d413b84431cc60ed438d8795103a1ee414282552096407a82dc72120b541a60638fa8a0cf036c02a5065829a14cc831c0db02f5418626c905f901e1ffa0f1c1e31b9d417641788530ffd416e3bc8773061e0f740b582750a3e10cc31e4fa58f2e1f844038fa4a0b309541424ff5a02605a47fa5023956e094c13885e50352085c80f863d02ce3c623dac43720451e1e18683dd05ca03a202bc3b501b60a243da88450f0e015602b800100a9069606a81a49e273c4c186904f85ca0f72811d02309d5413623d84790f51408e23d8479204540860d481c69a63179c21a44078bd2179c33c41e39bb6078c22384071a623b5c36e8ede9dcf00ec04f80989a63078c2038d31089240847728ee720871c843248443208309c43d750218dba37727cacfed0142408272ac4b91f29101e2038e54a06b00ec013809f00bd40963f087aaa0471ea421a4ff58972153c39084eb0a323de63528f788f53178c2f08678880f101c25c87a9087e240622190288f5311246f1440783c6110c4808ff50f5211242238407204a34c482090350e423b642199022a06b108c21090429db3057c7ec4d318dae1b6476c47a99da21b74766440783c624047fa8d1f04ee110c211841f0892409420383b502421c6c3ca878d0f1e207442888530f721e643d2828504aa1ea480f814b02ce37942a18e211a6203ea7facd690dba3592203c4230842101c7294de5876a05f2480c1e31202379472a8dda9d8b) (ReplayFast.packedGroup 6 0xabc1644f118d463c422cfc6a30b3d3c3e3528f0e89131a9424444918d4a1242245c6a50915123e352848e98e7116c6394f5184763d727a4c0a904c2055c04d84311eb53d060548f29808e1154794481b9076206a796c22f1eb53c660f981c49e2700c421b847b0b120fe2631c4bd18c531d60148c749ddf0cac33c483d903a20f2763c5730afe19e2762c22f04c206a41078f5b086217a4196809a9caf1c443114e4b88b212e42a88fac9413116c5044e098baa09543104e07807a381a3f0c0670fc134760558d1c9c0f00fc1754e038baa188a691c437015a3d4268ec43f0272345e01380808fc3008468b478b8fc21e2a68bc06d0f2f1e5c3f0880708c133c6097870680cb14d4231406380c600440324ced8bca098c1084ce38dba136a658c0390da5321601c81e2839707dc17541c3839600540e14c73808a09cc04c4c6f8d1a1c22633c46b099531960b182ea98c712ec33c4c5d9e32410262dd0550896113477a4c5983fe0baa622cc450242412a622cd330236381a3e7c2d10fd21f3a621c779207a1dea3cdc8530f352f0e11c9010973f2e7c08f81251c0d2e7e72e81171c512cd618583dc9657179c8234ab785d60114135809c93f71e940bf46ab8d561df2419c4c502ce20ca4fbc9f71a5e347408c8d5c93ef27dc08a81231c3927de726811d1c0527063c2878f90a61e3a48dcc43188a0baa480c0db01ca22e2433c3bb1bb1218e01883f490870ac478c4833821620be00b80968feb1b1c39747df8dba17da3edcf4105111f6610384348f7f3d0414247b984de0baa3dac6a50086123a196c2b1074a0cb23ccc7990242045c0928d228f5709c478b47998f32049c08f8d168f3334d408d8e088e37151426d465d85620cb232cc2710bca0842246c6a50919108e1da828484b71e3c429878503c7036c027405783c6015c12d441d8472263a1fec239078f06a410a40c1a026403202bc05703c611342258445088603041fe83c702be055c77a8e2b1f2a047c77543fd80ae030405081e3089a112c22284430846108420f83c70296057c0ab8ef51de638ac7ca865d1dd61b742fb886310590f1e02b80c10142078c22684450886026c1388dec8183015c0f1844b088a338c060814b02be055c715865d1ae2046c13b8423083e01c4725878c8763179410940c183c6015c671844b088a110c80180c107660ec464e43b39a16049c6f343b19bd237ac22190131bde197436b8ffd1a15030622180572006078c2228ce30cba112c2118421018232146758ced07623f3c67443b18886400c2118421202633c436b8fcc818303040f1844500ae338c32e844b07620ecc7758d711de61b747fe43b383c6015c06083b1088a338c32e844308460ecc6328c691dda35cc0388795103a1ee43ee828504aa027400c804500863fec36c8efb1f921eaa1d9c1e300ae03041d8844519c6197422184210766111422186d70dba1eac62d8ef1078e3b6426284c3065a1e8a1d8c44519c61974225844308460ec46b88c5f18c23bcc7fe80710d9e1b5c3ca8ef7103a15543dc828504aa027402280430c923f243bc87231cad0ec62228ce30cba110c21185510972404c7dc83b118ca35cc0388795103a1ee43ee828504aa027400c841d1ff50ec6222865d088610841d883b38bee20bc418885310761ecc3ed828504aa400404e43b1888a110c36786d718e21ed2060c44300ae400c0f1844519c6197421184210cb203046428ce91f9e33b2060c1e300ae338c222865d0886400c32c844b084610841fe81e300ae338c222865d0886400c32c83b107660edc1d7816f0896108c20f87ab0e36318c6338d731df6008476c8071098a1e343c78e2d10a2214c41987990f0a03040ee8f2c8e37015c0f1844508863ff46bb85530e423b64261871b0e121a1c324877a8f57111436787bf0dba1eac77d47bf888a3bc43d5c5530e421c6e32487788cb30edc225844508861964675901319e1197611189008cb3112c2228de9076e111422185510972404c7dc8efb1aee31c47fe841d8d9e1ed21aec4690cf1096e2228dd080af078c22280571ba105e6129827102e717947ee40b59086197202bc1e3089611146f4825b02e6078c226844504ee110c02b8eed1df2398409283b5120202d40a581671c5a05e41ae831904e2179410982171dce08e400c8ced1d2a02640ef807700f640a4289841d0c8218f41f085ad13810d76211841f0fb105e60f1844500ae05cc2268ef91dda110c36c87ab1df502d6222844d1df2240405a8eec81af3fac50040b5888611142268ef9106639841da8125083e09c405a83590fbe1f8440a84db0a8a3bec39087be816b111436c8efb088a11348218ef880af096c0b981e30e36015c2228167016a045c0928e28816b015c0b3814b044611142108ce30fea17dc416882f10622144429883b0f321e943d987db076a0d741ac844d088a110c142828902f2095477380d7173e02d465840d785e20e3c0e682ab01ae077c32c47f588861b5c36e8ef10f571c8420ec2710f7d015e2228057024a379a02bc3b504461134222842110ce131448d80570bee20bc418885310761ecc3ed83590632044400b90591e2d015e222844d0886402c43384c512360ed41118421083a1b5c36e89f71de233a429287210072148c06d805708fe05fc0ed87a50f56214c3f08649105e))) (q (q (ReplayFast.packedGroup 6 0x3d44163515d871a0ef28adc6bd0e5d40be257902ea2b312e422b84349e3300c40d485831e31455e012822b00dd455622d863aa2a71124230515184c2179422d8b291e9210d400c815720aa3fe2762c8531d89453e88f8300a29b048c88e9124a2970eb439951498a8211728a3c02d1fd945163e6882d0bed26260168988a28710c47cf8519075a1cb23d6c7ad0f810f5632583d4a28312e488d513f80860f1289ed13922773e3c8925139804244de091806ca26b217464251338f16117a898c4bf021d42de309860d0d7e42da83cc57b20f144be22c815f012d44b6018858307f144a63c791290ffe117a895c5dd0bb611ec23c8678a25300e43c687910fd62174200849b009d449e3e687fca24b150c22f51238ffa11723c5c78b100d4486390851ca23f1fbc400511d9f1e01b288dc4590a35446682e8300a22f201423051158042444e1808f8f00dd444625987f6a21f057c7a445658aca158c00e8411081e11447af50b18bca42c2885c02321c5425e22090968467028c119910aa21b05a404b510b84c2020c04c842d0032084287bc4c321ed109e3f78426a213106c86151078a7e05ea882c2d50cb9215e22a8041081e215c2065103887e04cc040510185ea1a6287fc4f109da1a3c35f8678a1fb09840518098874f1b241d3872ca1f711640b3900aa1f311a423e50f3805e10ec8794f6b81463daa87bc5e9086941a6834805c8927124c20050f3814643ca87ac583038d43ce1198082a1e310f430650ef81a2123a62cc1ef18b143b625c8f38a1d7113c3e6427384e609d417547b982960c6407b426b84d61ee2874c16902d60baa873c471091943968708c84a1c7321401c901f8896407a870c7850f1e3eea86fccaf00dd43762428474a1b703540bd50d9829a12d407c50d78086011417542478872091a632c16518c9435642e81e2a1a700640e350d18c7a168432050cf8e42157a866c5d50be93cc62ec8f30848f161c12350cb8bca3cc276cc4531db143261088015010d093e220824f005a021a863c21d00dd43160d78566a15b1a2c85650c3887215ec7ca50c184323f4a85fc6c30659400e0af8459200542f6052845b18e63e9c80150bb814a00ec7d9c45b1f652ca622d8b28a173177485bc5db0cf142d634b82c6a1671a5416646538ca61bcc30750b184e2085a857c439086942a621c90a89f5b176422986431f5942b618486b0a157006c0e250a98b0e218a84cc21d03be426465850a786120b22852c21d03be27067f189c10da5428e2ef8235042142860ab809c898f131c33c509f938201ba1eac0a91e9209a4639815d02b63e9c78683d5054d42761388f50a13710f430486f918c610d283dc64f0e09091e2ec824720f542664e08fe2a0b7177c11a905aa12f0904041509588b6402a800c02b2001424e21e86f30c1142461fc908f860a1a5c164508d83be32c2845c0310b0e0fe2844c77d0ef6421e35e8732a10b02640c1809c8af30e9c36487328ae315e42b85083885210c430647cb90521f2a840c09700860baa83fc469091541f62ec907b8c8e183283cc5d90c86183283bc2611ea13c8618282c881fb12cc07e40e181c23c82823c4af208d41ce657806ca0e3206c3f8506d88721614308868f07f141ae3f58782a0b710e4328857b0c19416630884e907f1400620b804100b92136324884d0e42400282ac6cd0659414e36a85faa09716642054f3188ae3cc2823c52709b1410e2b4847707f14106020801ca07b1b542fb502b950e1032811c02303be014280fc4830f061fac20040c188ae0302806c429010102b6056900ca02711dc1f94f4f88763d3a806c233131d400621986369ffb04740384575835615d27fdc3bd0fa61f927fac42f1fdf098404d4feb88aa011c7f4c25501393f9e25980fa90cb1f5c4324fdd8bee3f6621284da8b13005410845778aee162433c4fcd88360fda7e4cf1f096603e400787cc9f7700840364fad8b3218ea7cec2251fc53dae134809a8aeb15d42ca85669e9302a4134845b01353d1621882108b371154023809c83b3166c0ec4f1b8906100276cc599081d316e02387e897371154023809690d710dc7ca4869808231d242fc45b0f45216622b8f6a90af00ec78d47e1888a1f82180c44508c105c60b8830090a708bc7a448518bc62e6a426c4571fb1211622d8ed8837b1a740de46a9894a3d122c8c69d0b21164e34e85928b1f1a742c746998d321aa238bc69b0e2d1c5634d871481ff01a407f40f780d203da07ec06901f903ee03480fa87ff0f9c1ff440587ce1012201c3e7080503e603480f885730aac15c42bd85560af2200c3e7080101b6033806c80e3019c038407380ce01ca41dc81f18b520de22d904090671164419481f888a414a3f4c4531f751f5e3f487d68f9321343e447f790a61fda3cec81f0f3902d642c80b49047216442b481d90b2208a3e9c8590fa512de42f84b68f3f217c3cf4817903a21aa3eec81d0fb9202e41d88689013211440447ef908a1fba3e6c8510f991fee42888368ff3214440b44b7901612da213c7fb084d1fde3fc84268f9b1fdc21342d18f9a0b423e5c7cb05a11f263e482d09f2b00ac1fa4f898d3e3e227afc4711f393d763508f5e85371d7c14d4f5585fe3d52395c6a10e551cce35087328e5b1a8439647318d421cc205dc2b501751ac634f86b08593) (ReplayFast.packedGroup 6 0x9841198083002200547a2809884670984214842d0b1208ca042c44104a202128e3c3b505114716259811901f1470e092852d095e338a8e0c41b1f2946fe0d48323042946ee01c8402a373089403751b7884208ac2fa50fd844a3ef23c4c7891bd941ce010812321c94016068848a9b37136c839881488eb02e423a4c038d1e11f23c4c443088e46dc6cd8dcb0f1208646018d13044a08746ff8dbd0bbe10e40188587168e42bc836846b097211f2601cd9b1b9611146f18447236e43f46d68c03237200bc21d9005234b152406d91a508cd300e3c4821910af027c4c747899b36372c2228de3088e46dc2218c011806344c01790fd1b5a1e246528417013e215a3c4c43b005e011c80280db0f12015287ec0a12187057c5cd47898f1221747d888010506119c12a8549013202846d6500583be36f420a90049b3711146f180470886366c60190c29b37110c2228de3008e366c861d0fd1a25366e10c84451bc6011c22391b70886107c8dd8dbd045600946ff8f410bbe09846d6809d0426052c0b383192186366a8decf7b00d946ee10c84451bc6011c22391b70886107c7a081a904c236b404c809d041e029c0a58167063246e46cd8021218704540368f7b01f538061e482a08a1b2e6c28688f29807300c6528447236e400c6d684451bc6152420b91bb218638046ff51bb8056107c7ca83f7086e11dc6fa91778246437e8bb80709c0310842b485830bea36f441a802521bd300e010806f0f1e1ffc3ca8fb11f4611146f18047088e46dc2218421180637fc700815f1736027423385f5015209540a985691b960a0c0ef8dbd10c7105443150b98a1a25f2601c02100de1e3c3ff8c031c033f946d64c0388720084037878f0ffe11146f18447236e110c6008c0302be119c7fb85250a7638046fa84b922821bcc857848509d611ec85c51b9993a112465251b79bd211246fd51b588760fca8d9cf8f060146c60b3811088cb151c23251af8972114428c502d853240b28d6c02f07f11f1e01b87c6a35711342004ac395a2128c56151a9a042094a8d3c80308bd46963c58054a347011c22a840ca097114c82551a185ca0b54075519f886e0fe28cec14b1e2d466e14a83e0a333152422f51978036071a8cac33311b5462e01583f8a30b089c0394fed886e0fc27dac43f027a021a63ac577168f00c41fc4b2786960d4419f8ae8954b2a9455889cd06622742558caa5066a0cec5534aad855e2ac45938aab06862732552c9cf154a0d1c5564b2795620cf419d89d895630ac41578ab1154a0d544e74b2585620abc5a34b239cf6355a355c6ef0d55261e4c38ab915560cc45584987930e2ab419e8aa6930f0cdc1a48aa48f47210c31e4059930e016423d87a289df2c9459384991645016663a84ef027201627b1c02f1fd93d664218640818b0324062801c98eb261c37787a38866192403a918518c5191620d83f280b32d4402c87a3097a12fc2779195232e063c3be8fb50c8a075a4c3c2b10cce09c44c34b5182761bdc2774b4782760f4c37b838080b32d1c34f84bb0866192402c813b07a61bdc3bc807518c63d8c157838080eb15cc63a4059968e1e8c18a869f035e12f425f8059027234740748f5905c20b9406380c918c6197400e859516ba2d4403a81a280b30c54324869f086610bc02c85a304e218ea02cc2c9035e10cc63a8c63056a0ac41708987042a03a4131805904a61bcc8c54c758b2a43125a3c4bf085e1bbc3448b4709dd016663a805918b91e5e3cb806ea32f210c8af8776a32b0f6c326877c8f4710bc25f87a3168f04ec5a351518f2e01c2753c0cf003906be15981af18c531760d48029038d261e7538986968f09c484280191ff20ac43248c5c8f4712f425f842f04e23a9c8ca91510f461bcc8c59055168e261a8cac6f709de11ec1388ea7130e0ac46318433085e19242ca863aa327192441b4ea7886610bc35186a10c813a0e34b82ca9abf357c73d918d1ce708b41158e729cf73a0c75382271cf53a0e110821d1d05357e682918d1abe2d2e10d8d4a968f1bbc34984ee93030ea41d28ff892f725ec5a3897d093226025a3c49d09362d2a4bdcb4312f612945a34b1586aa0cec58a51918a5e463e2238464921f26e44da84a5121d4636112821f044635028c5c4330856191430451018cfe44028c4c9c3094a24428c3c7d110a924d62528934a30b10cc21791838d461a8431b4b5d886610ac043801504292d5e08d8070809301242074b53850a015c7d8911696a310cc217875b0eda18da4d8c9bb135e0cf44d849879ff22cac1598c628d53261c3548b510936125c5ab4b5196a612845ae46a989461aa424e8b50a303381c0305151897a12fc215842f04e245443d1905503ae3fe400a8fec8f4706848af87a2a2ff175422487cc8e331c8438c517d8e6a157a8bdc14b08fe141a893d12708c545e611285f6a2ef3cf426c44f5895e111c3fb44ef89de10ac27a51758a76117a8b9c115044a01c27e2cfc500e545c6015841710ad45be120916d8bbe08528b5c42d08560c8c087916980360852806c03908011b06013900d1dcd184e22d8ee68c17182c21686128d7f1afc3608434a2cf0c54075516584ea057404d51638832010476c5161886e10d2796c5e51e593e1e35d8f86a2bf0e6c32e4f51808e115404c43a38d221b0c32e82d50746)) (q (ReplayFast.packedGroup 6 0xa0a960c03b0f5507d60fa81e905d54afe2419018a57b09fc13d8a668847088c211511782ce34da1d2c83d222d033606683a49bcb05346f252bb846e404295cc70d1c054ade29b8fbe9fd7052c7f552b582ce0b026f2c1171bc94a6e22a929a8fbf088c3ef482f88b2059c4178110a56312cc95851938e42464a8a2c5d522894ace3868836a19310fc09e823d21914ac608c84d88103005c21f81330e0e022404052af84ea05ac78b41d9835a0762956c3bb0a7205f2955c0151ff145ae0d4916aa55301a42599125243345fc3fe41cb83d6072a41cd1251f921ff2311c5d50ffe20e48e492190c4501e6262816708b209c404e809b002e042c03c9028a4331c3490c516b864608dc1075019829a12d42814b5d847a0c8c098916b16ba406404352a78e222cea943c069250d0e961d2810502d94a96090817ca54704846d24f67807600a47e3426584ca026c1cf82a49ecb3d947b38d96a157004c85552a1855e0acc0e4529f8242049c72e510d8086443294ec4b3023a136a307c42b0866183a94dc6a30d4a011c209529982ae043294bc1211ba54a566d381271b414a4e72781271cd54a4608d8c90a51f1124232528d8892111c7804ce5889211146724e598892111472c4e718a521504738490d88522432945c44d20194a262239287896a1f32942c4b3095e38aa07dc4b5029a03ea941c5df04c2084a940c5df04c23d1293fc2b50562043a3c4c4490f113c0e29b854d1e0549f62ef8608a4f7052c3868504898f1324263436783920d9c3084f778bbe3dda93cc01b021149de2ef8610a4eb10ac2198610a4e71ffc8c752719f2201b2919c45902be026a8f0c45901391a5615f81c2858f1a5416350819f4e42028e9c6a501a20baa72bc44f1cad186621086188eff1ce43bf4669845a474a2b2c6690ac93f260348fc887073dbc1c14b27823a4782558cb27156148b622291249f9f11248a4484d88ae21326c8c0671f9d0bd617a8d9082c3154c0b04b57845a2d5a739c2251ce501662aa80589d8b02a476250278142409a1c6c38d246547561c9922ca37f19fc8ea4f19846e46fa03ac5e700e92d462aa8b50874708bc78c436786ce0e8a7c3c3931f0d459622d91649ed7116c7b54e0588b23812909c43f242516262ef8588a36b00bc8da51ad887646b2862c5e721893a0e1838e828bc3032c7bc45758bc215d27afc6a51ebd2436218860e9217242c47787451219489621e92249ef73dec07b526f897e04bc278526d87760a12935c4af0a0545a62ea86209eef0c8c8b481088c3312bc2948619231e3ddc282526984c63d127a3cf470c6d499e25c855109d949962c18520931310ec4c44fa1805e3e827c4c4171f291d8e3b18f888ae312f42b85263888a46ea930c2310642097c107525f8a66120c2258502a4bb0c54358525b844a49668928f8f243907f6015841b03f9495e2249198a4ab114421a5253821610bc04b47c78f8e1f8c1de52518c7e1412878c5df21e143ae22390eaa49f12bc26d524d8046077c8f447a18bca1e82925c021249308ac906524780723c6a922c0390f1a1fac78d51a789b2111c79d91a6a18702a4861523b8bbe0842845c43921154156015841707e5041e0839054a1d714dc22f486588d2122238ac4af21d518fe1c986bb063a219438a46398c7e10c431c4d91a47636448804f1b88963c6a1c1c7311ed20e841c14f2d84c63cb2921c6b90dbd27de34282ba8f331e644fb4f998d2e3e6217fc2ff0d3148ae1c9922aa4831f447b0523f8fa21eea0f2c1cd03c948f634182baa47719fc15c47658eca0c3c7955239827648ba91bc6830dbd48d61d58730a4671cec35a87168eff1ad41c687bb0f7a1dfc7c187e510b61c5c1de852d0dbd48c636f8823109106862a881a0a3c312cc8f08f7b00e148be37b84f0a45b1aec38b522b8d7613f438b522981da2a12184c3090d160b1a913c3c50ee9489637f860e9f1b0c3c3ad8f8ca04f055c09590270102005c214809682c31c940b0851ea4470c44175522186e60f8290fcfdf05091d3e1db86d90e9d487609180708c2709c4309521b80520afc0fa81c0a433149428f42f785060bdc1425217847a3ed290ac21b0845484e09e91fea42308840938070a18f0094863520f80424836037920b8f1e1ffc8a946fd8dfa19e2160c4bf026a0b02904c2eb04d60c84107520786460422902c1df05051f1e01a87c6a407011c00e51eba3d63fe28ffc02d23fd4806016824b010547fe1258086a3cf0edc8f351fd8f16119a8fdc023190947a601c91e8a3f311540238b9b081a052c23f8502a3d347a418051f788b2057c7ed51f58bca1902312c047100a189441e84250c391b0601d86c10302025247bc48311ed47ce4048800a3e30e8422c8730a3df083c8f6c01b021d47ae7b48640a3d31e2c028438986021e2c6584259871209628f3c6d906b1479621f81331a2d055605b81550215478e18282c49eb708dc7ad51e1823a03e28efcf3d00e1477612685df237d189622a88050ffa20f43fc85050a02052c23f809d082609542c58624a3b706540c38b9aa3b302740c58098a31f14a48c7415388c2054c23351d780560fda8eac2f50579474e36e85d51f89474615683910f9d473e0e785918ac216428e6c3750cc1472e22d87a184d21e828e4c44908c53d1619182128b1308ec1e342338146) (ReplayFast.packedGroup 6 0x4f269e4817a862f0f1432a816b0a2a3c3418b53cf895e113c2ea87110e3618743fd880ca793052c9bb431785d61abc2e88775062e160c2bf86e5059941f62c193c88b0306d40d990cc85870984118907c83870b0c2c081c2a79b009488951198dba446496e527389ea49ca9b1d0cd1f464d8a226d0f308994f2e0b3809ca79300c421b83f4a23713140b3911aa76f1b3c26f52d5a6fa327c89d80709e8b0084975444d87463d146da80a7192a340c226802125d636727a2cf4525aa4eda9aecfcf20ba4d722b8c4bb0ae14b5696a93c91a0208ac82d8daaa7934f2468047ef8fde491a9e4c023278f44a403752d580464b529dbd3b71b494f1613082310646083a146c09d051a025a9dbcf4520b64edc68553c18e3e19e29dbd09f1bd54a062ef90ae9e8b3d140538c769e8b4edc9e08f4525014e2622c90eca503029c6494f45804a3d142268249004a029c23087ff0f1e01b408a928119213d1622680a719664e22408c3231e8a083c2188810a787195415253c1814e31dc0538ca3277f00949dd53bd8af60fc2975c54925d54eee11591128fe3113424192470e221fc440d8500a77313140b3810aa76f029c64e53b584924a029d9c3e7095e109e2139246a13f008c84f53578daa4d5a9d8c6dd09bd41f625f813520f9427e642822b213d0a7e117829ea75f43cc69d53ada1e6344a9d5c03b00563f1a941c23525054ea608d9184a74f1e3c9d2c7ff21d546160129184a23b447487553a39006463a982d38700dd194e21884290ca51fbe3f79304a74319bc381539f89062d6a9cec0cb091d029e053803b03f94e6e1e78f70a73341748664bff97fe2ff4175510d88b244329cbcbb317620baa9cac26121454e4e3888b60a697150c2948d36a52f11242238d829ee309849a5419f82ae067a6cbc6651ee12106420811b024e365a37ec123252d1bae37586fc9e07150c78153918a8a3baa6c9cda3022a364a9c7c1231bcd4e361188210a6ff0d244ec4cb3a6fe324a654cca9024604546595291a52232628f7c58b1e7d374e0918dd2a0fb0c8c8f742a981b636aa151c6510c16183483e82a90546176c3b28f110b9142de124860b0df642da894c44522514e2e36c84de88331064206538980da4e1e3c787ff23314e1637f843d0c2132a66548cbea1071944841528fa6d2417494753838dc61de2951d2a31ba10f5e1eb82a0a70311640b380969e7f179479f537f824232629bec123193d47b61918f45041e10cc8f6537b84c63fe212dc25b00d942ae39087af84c61eba676cced00323c5a121c243026a42ac38353798fd61e329bbc2610b354dbe9b78ceca6eb19541e882a4a6e715246624fff8f1e3ffa9b8c1570221067e096819ea6df09a47fc883704621b24196536da6421ff29b5c2b10566085a9b4c6d725b94d9e8b49365907a4d8e4029152a6c3076c1c4535f815230561309232853f02a476283cf04c20a7a024c5992096012431b8f47091619bc3974c1398263054175535d8daa4b729adc04108214d66337870084bb165c86241e783ce097414f53578baa17ca9aac6a10c714d4e25784d6a43348648a9535184aa4d3e2c591689bef049c6fb534d884a135a9a5c231053d4d2636b8904a68f111422e45cf879e173a9a2c4210bed4d0e34f86a10ef54d060ac812d04cf0c8c824404b8caa114c2cc804b0092099c786404b8caa012a76cc4290a3519a609386688b9f08c4152404b88a6166476c85cf0092012c35782eb04cf099c3918638a67f011c206471b8daa1c6a99ec69b0d3a187288ec11522394cee01981e2a67314cc95f524f8a5a493a426c15f10994cde12a8f429e4700ec0528f22a66b192439083d30ef14cce3c793318ffe4642997c21d1b751ee62cd87b9041d4cb609784bf25314a1e2259286a64731942cd51bd822a46f49915329a6520842995c3bb02fd06ae0d5801ca6530c8c1295327822a37a40b38d94a64b12fc0885323822a43628b4c44922d13e3e1808f8f218d4c760ab931ca4a7111c7844f2380523c8a813d253204d4c862279286a63f11640af809ca63b3c64191812d086604327e5cfcb0bf54c6e23f814b24d5494e00880130142055c0959252a63314ec96791238892448a98bd191262b447c78d5313a0ba1172988c6a50d421472987c2230dba17ea986c0a104e248ca031cc5901c2018a777d0c51ddd3d6613881a91eb24042985c6dd023e136a984c84303ad1ec622c87b08eaf1d5c7ae530782ae33c2982c80123214c0e1c2820507014c0682e85faa5ff0e741ef52fd8016078a97dc5c325b14be61db8e64a5ef1e6c86c52f58baa11343e652f38baa11343fb52f184461b748a252ef87421cc27acc2371eb23fe27dbc43f026612fc0438fb709e54bb68628678a5d744cc642527b88b609c441b927b01393ede10c8fb6a5d3002438a51c78446471a973c80110ba036c96d8054a5cb045c0bf519d80664672967c069259d4b8e2948cc0a5c3088c96fc6dd25bb17542fb52db83b64b6601682391fa53f7611186dd024a3f72427c829109d0afe0d48237057e072296ad2d522a54b5e18092d5a26a2002969c45b0d421a8c8fac27123e94b46257925ea59f12cc8bf52cda4321172965c39f06e60f7205bc0b700394b2615782b3038d4b1e22284471d590b162a18eb8837706ec182837905894b1623092c39fbe)))) (q (q (q (ReplayFast.packedGroup 6 0x3d607a80e304ee02c44d988ef22a6119c180846102a6111c0818fe51831040e2218421044a0b7433b82e1008e3d445cd8fc704aa007c03790fd0f2a3e8c7d885f505ee0a1414186810c3618bc209877f0c5610d42888c2302da3c3c0bb8175020622923bfc2b1055e238c46e88ff06620ae40de88290f8118be15882af0c5e18d447188dd120e0cc43bf461b8062186a4d9c9b301ea038c13b93ab01623d4447790c70f1e1ffc0128225241a0c0446d8c5293674eac07188ef04aa3d0c0ef90c70f1e1ffc0d88b8d04e2495c30d48ef81ea2eb246dc2b3056242c23bfc77f0571045e46b81168f7f116c3df8f16917f3f7c93647bfa036026a303c41f2249138621c857b0c11045e5f58117088a038c5f083b50566177c158821704aa239c90f8460822f045c0718be1076a0acc2ef82b1042e095447380f5177a04841fec7bf00e1045e0718be1076a232c15985df0562085c13b82dd05a60f7407a83fd011a138408b8607027e304c0a4460785620abc78e89de822f0ac415a81130242045c0848bb089c303d4071827705ba0b4c1ee85df11962f841da83fd05660ac410b808d08aa0ad43008607086a23bc08489fd0242045c67f43fd88aa0ac415783fd11b623845cd8607067610d445f84e102060512477c4e10291239e10c88ca91af08fc465c2b3056245b233ac34714d503d607a823d18810ff615882af051f236c470833d11d903d687a80e317c209dc16e82d307ba3df414783fd0076038c1da85e50866174c13b82df05a6310410c8239040e080446580f50c372e9c0ef8c3681eb038c1da8f7d04ee19d416f82b1055e011c2cf80f511ae236c47088e911ce0cf432b861b11da1d4c47740f5876a086416982df04ee08044658f7d008e2d4c1f3844905620ad4044807702224364602830100d2045c3ff89ed01ea26ca86cc1df170d2d4e5cc81df184d0ff67be83fd188208e45a94c419efa0acc158898f0116083a1fec03b1ef90a3e87a80e317c209dc16e82d307ba3df415883fd051e00ec5a9cc2501c62e5c0ef8423804647a40238c40851f0acc158821704aa085410c83fd1efa09dc16f82d3076a0a3c10088cb16a630d42118fb1100a0c040238c2696a70ed415982b1042e09540ef8ba508461ecc7c582b10566085410c8217055e09c40458ba721b24332147c255051e0ed45a950f585660ac48b748cb85620abc52f8f5700ee232a86cc8cb036a236a7bec02f1f8d3d16010879698270ac415a932498233df4088428f804e410212dc2b3055e43d2071cbe117ce029c12d828f01c62e1a1e8c439082a4ef2071cbfb014e0b841698c1101c60f42608cbed256a2eb452bc4451e891fde1599394851f43cc5f340f581ea1fda12dcbe705ba0b8427b90d902da4c9c92182dd05c213dc0b68447014e0acc15a8c1104b60a2c99f911d008e007c00e428b85660ac49bd425b829a0acc158825b178e493c27b867105ba19dc1708b9b0522166c134828b051e1ccc5eb824317a2295c5ed86f30916182c3ba85b92345295e3888a5684b700848de81150016096a608c0a717162ec401082df05ba0b4c1708c11182609a42cd92eb181530461598243272a304288ed11d17054cfe0538ba7089a2e62921c2e105ba13dc0b69243264f028c7b58b9b180211345f65243814e4e943c79243175943665f380a721b22fe48c787ff0f1e490c96ad0f317594ad60538b86a49f2ef4226937b17ad490e89c8b86a1b3029c7108113026614dc2238b87175a3e447dd504185660ad4820482f898a20ba78eca01067a27b2460c683248522fe15882af118222fc19888c29c4312fc93f497d820e166a458c1151c4120e611591570f733c748664725823220e2006c009001a45fa18bc655090e12142cb859d062d1b9609293b08aef1b942bb4707a272048c92746ab82ce4dda2bbc77d0ef21abc39282ea85230a445cd4317878a153c35586790e3e4e0a146c22d26d1090e22680a70486326c1218317089a3424224913d1bba152422f920f0ffe08b43c78dcf1f760b0c6c94243862e029c458897d18ee11242ea80a704864df464f92d51b2244941158c990ffe1ff464a878f04c245ac0368c91000e4b3a121c04708aa4a6c0538b870a9247243ff878f0f36455c64a87b9022632cc08a8c9102ce41241468707064e090c05c85768f73029c0368071000a08641168c9904c24ad40d487b9192142e620a907c92fb22c418b80a718ee1754053806724ae1ffc3fe878f194225f464f937d0e2a001c036497d814e495c3ff878f19421e6c85c8cb3022a25f285cc0a700da01c4002822d21b232644bec2c3192122c618b80a712fa03941e8c54901b610544bf88b107a20a46148859a92fb0c5c05380e50a92036c20a897d12fe19542ae43d188aa42e499f4317814e327422680a71bb6342c01083d101ca036c18b938f1bce01b4927c53f0f260c6c9e44317808e115420a933f090a121c27b840f0b2e167418b907d1b6a08ac0378793063609842cd814b264e05ea18bcbf317ee14942a58def0caa0f1418b86ab278240521e8c44d1bb6011c22a8415081e162c99f847f004237a422793d1271e379c036852d095e4f3c3c687931bde1fe479d86550a02470c927870d1ba21b3c1e885590ef14f469e892a3022a0b0c6ca53d1889a376c6f48533004201b43c9831b01b6) (ReplayFast.packedGroup 6 0x235e46d86570bd6045c6388c3d05ba0b4c15882af11ae232c1ef8dd10c020edc5368a7b067a2a32843c4470f2d404e09b8f4e987300b49644b95882a404a472cc39222a2e5246fc8df06622392248c515075a0344397866f09211fa63f48011082a412c21685e307e60fd42348ec69ca739149c08e42943b283c8438a1c9163394c4588d64a7830e8439749ed8bb227b29d8cf6527623432799c6c71e654ef6335847c834f00a40d353b38232349a9d8cd01023233fa8dec39f073a4e8a0f4d1bd1af6087c6a341a783d2069a9c7d38f1b494e9621c83f8863f0e4418f53a3807602529ccc7430e7228929c1c01b042d4e0629685291c814df625f84eaa5ef20fc8ea52bf8a5e3efa911cdd1023e36528d3cdbf024e047c68d516f86864002891c4290856147a877c39f02d9289e39e8a26a1c7284450987371429421e3a18a1ea0031d0c6ec41a7834e0712420c8412002341a838c44d197940de6228dd0a05f10a4207422f845e40da800c84119fe047c68646c38d86457a7efc09f22e13db67ef90009e9700947c94f378a7a1b5494e4d318daa40ba639cd3121fd2c1610f920495e7009c04f80828193116c01d8c7300ba017c1d480c924450ec613183b095d343bc7af848908de04424fbc33b13ed2b56362872a84af3d2c12b4acd88b63cda2f3c42d0bce43fa563c5df0425206629984b5029a112c95f90711032002c97b4ab9960a0cc45984aa5901e3e2c55247b588964eca204cf5f003a10243da42d585c60b541004aab8f1e1ffc553c53b08cd28ce2f28ba4946304648324a2fa2fe448a4f9c02121c527ae9cc91c886af006c088427584ea3c5a1a7c6dd16d90d2e1a5834f06ae0d4457c434f86962ae41aa8aa686970d2c1a7834715550f061d59086877f0f0416783be93bb277419c835306a227ca4eec9eb13ba0d5c57949eb86820cfc4f547c586a60d0457444fd8cfe1f1488044fb9eda440227cc4f9158e28c427f8ad489f313ec51784f9146513ee27d84fd15990cce199834d068a2bca7a9d1a71ea645bc59d50018082105c015900100be2a1c2d3935aa6f710ec68bc09f1a2d4da60238f51263e02c2797c0231e5d4b2e0158417008201828d3c70d234d45b639f916c91830cf446046c1813e1b02943c16f089933b61388cec83cf08bc0f3426d87ce4a1a0ecc26d03b14ade0c292caa3cb05bc95b4f77847e3dda738c5431ce105d6055817484b700c412d4b5387262d4a0e1c1f7038545c69d591708103004404050e78bca4792067c0cf21cd30760718c1c8c4b113c31250ff886643fa99fc6c508694cae29f90dea64f308c992c78f03fb1ffc8ba40af815e07f2899c52f22654596639916521014c562ea844f0c414bd61f392f48e33115c38c52eb84e2059c55850bd88c611dc8304fc3807642f40528fc2a56b13448bc502b882e01040fc85830de23e248eb8429205549b610e8796a4d3106c8e0925fa06a16dc47a52578836401a92ac02f05ed493e09c8c56a487160c96c521f83be4692025c415009547fe22d91fea27f2824639913ea2f317548bc52038ce6198c23e51ff9f6617941388019086a026c0838ff8a3cb08c493443c7846e0f1a8f0c127230939ee31983ab0e5939ce7398e7aa37b08741128e9ca34f3d4c8d3916f8e7e45ba8d3c737167145be3a28b7ea2db1cdc39e8b30a2b30b8433b848aa29f08f47d05133a62a117a838cf1b20e2497a895c09f23c9447629484af234d43f679d93a2a1f315a48d6460f8c1e13c287ac5492266078a86cc47b0cf1434e234840ca15702a4226504d898a495281fd12b22c1406e01d93809fbf1144020840f0b4e017a678c15919e13f663c789889f5b059c28f4f1d88ae42aa703d04d174931462a191250ffe203c7c58fdc9883144c31e4c23823a3eea60cc44922e9304e2998de497ff00840394be1826247fa558c03b23c12a967ec85f88f8702ac7a7479d8d1243e2094c2bb02521e743e149ed921a18f24efcaa5156227b44ee833313bd27b61a2833913d9032606380c9012d23b639b88ec97a309c47d64ba5886e45621d4c0990752025a5c6c02921a601825a9c6bb063926ce01481c5060a07d470380b69313047403648ff888a44f2477c545265511c623880cf01751ac634486b091bb453c9314829806207cc12d47c1808e11542074177898a0ac415a81768eff115c81f4085826e0212317c1df1e8518ae15982b52405186e0978e208887176421e915882eb10ec0958d16822f045c0ba42f788720bda0bac1750382110c15982b5003a011c01993ab0c5e239c4e081db0c364454315462fa7562e6431788e7279a2e42317c2b10b1118ae5a98c388c370acc1578587038d110e87a8bac83830b7c16e82d305c22ffa08bc17501c60acc15782b5014e02a400e80470fee2e946288117186a26245e88021278e08649b081c0822f05d415982b5003a011c3fb8c51014e2e94011811704324f1c8798bd0822f029c0ba87f7174a008c15982b5003a011c62880e30152263c08b8bd085ef15ec20a83f482ef05640884175806200ac017817517062e945c887f7172a431c3c787ff11b6454c5d34175806200bc5d68bfd17c60acc9ca85df17ce4dac0ef9336822f4f1c081c2b3056203d610c8261041d038e16f82dd05a60b8408b8bff2756038c477822501ea1ffc3c78fe3170d)) (q (ReplayFast.packedGroup 6 0x4e4140920d180a30dc0ab8f488503038c037878d01520acc1588261042e3d0491985d3184e09b4618413997ce4b54414825b0206038c05482b3056204e4140806f0f1a1e3c3ff8261042e3d0491985d30602019c03e8c4d10e24a22140c11701c63d049dd8c0a82074b5403582b305622e7401087f70516098410781c118d6086403782cf05ea1e34081828118190ad615882b5098a46c2140c2b3056209847a08217246631242e9826d18bd096e0108025172104e6054810382ae3fd415882b526e101f60818be700fa0864465825b027201f410c81c1043e088c5db8c251852038c09b8fa084b704e403e8225043a239c61a413980fa0864465807d027208945fe413980fa086415982af04b616dc0e4802d1759040e081807d80fa04e41599395038104e603e81390caa0b7433888db0e5a0e4c5f980a7084643cc1404423814e108c5d5920f21e62f6a211c3e7014e4d742118ba1241e43cc5e344238892038c05382df05ba0b4c1708d230c360ef45c3920f17964e5c25a853500d24b321dec4590aa2057c80b439380fa04e417a8f28866b468c2d5841285030a045de42f5814602a4167c24318390a069078b988273236c09c93ab174d04e646d8c6b01c601f409c8bd71fc61e3c3ff83011e82314a09cd0f300fb2fcc03e81db05be0b4c2d685b70b864eac10087c1170e0acc1589007006204e41fa842d042e095414187b31f621e3c4028fe306022ef20bbc239254104e64728bba8257473c079c561104a20742b7407d97e62f9c46d80e3022e17ac32b807d164a186c079813918022fac5ee8bad24162d5a079c0e311b6045c2f5865701e62f9c03e8b2501c6045c2f58c0117d6175409585f70bea1b3c2b48aad066a347461c8b8703be2f8a095c0e30c362f7408b8835195e2d5c5d68d1d170e077c8a38be280fb045c0718c010f122fe42ea807d02562eb40338d9117d60a0436792dd1fa220b441a8fa3000e32bc402917f00e2133c8e4412b81c60ac4157812b17d60f4c11e837e8257045c2ea8bf90bd6038c3388667065e1b743ef8709105a3e8c402812b023e2f740bb918f17f504ae08b887710f24b3c8bf8bdd095a49fa03ec1170baa2fe42f580e30ce2199c08982cf175a04ac09b8bdd0e122fac03484b30dba1f7c8a2883107ce224479d8bed00fe01f45ca84dc859f044c038878f0ffe3062140c2b1055e0f4c1c040f397ce235c46d86710cce2fcc07181170bd603cc167832f050206c417a825302721c241c986dd17f10e4e6388a2d108e2a3217ac2b1055e297452d8331067a297c516884685030a0412d8c368503044c08b80e30baa0bd41c9828104b62eda140c32f0bd619c433381390e1231c414087b31f161f7c2fa8c2d0ad230e21c9c32f0bd619c433382d305660ac412a936b041e10c419a8139047201dc3848c2d013631c436e92b715190cd612d825285eb045c03887951f463ec42fb8c3d05110b3e07182b305620b3c12a82f5026e0cd46008393041e08dc5db43938226482c038433581c60b3c17a8b2518020954071812d026e0acc15882172756112408b80e308624214023833517422e2c5c18b99096601a486392f50f190cd601191e90f2e2ef217ac25501c64dac218825b275642146128423172d0b3e167825b17c50b3e5f58f4301c604dc5d640f3822e236c15982b1059e03cc2e985d5188e0f1c10b8215186e095411e8f4317ad0b3e15882af066a3d5c3b68847059e0cf41a189bc859f0ac41578a6b06aa26fa079c73505620abc07982cf14f629ac4df875f0eda1da43b88a8314fe2a0453e86b50cfe440426a9230859f03cc08b8735077a13ec35d82f50cea0b3c1c984fd15161d7c55046bb8e6a1b3c3b487530ec217dc4418881151e2a2c4168f8722024a2497b467581e60ef427d86751ec22a3233ac75f16a63d8455142f58e6a1db43ac876b151e2a2433a82f510a913ee39a87d50fae212c42d91010cea2a2c3b484fa8ceb1cd43b6876b145a2a2429d88c089f71cd454589c9153e1dc446084d5152d0ef639a82af14da26f43af876d0ed21dc453c8a7514ee29c435d83930cf6135418e91870dbd03ce071816f0e6a0ac415783af01e629ac1c384fb14ee1ae418e87d310c21f941de8f5514ea1d643b58a7914e214bc1c644fb870e1cd43b387530ec229c453c8a7505f60ef43f182f59f0614bc8ea40f3875e038c0b781170e6a0bbc17a8387077a1f9c3f187e510961f447c18823220203cc36787530ec217dc4428887154220b47c3928923a903ce08b873511b60b7c16e82d305c20ac41578381188e112427d891b11823884444888b1396301c079914489f73d84444888b13962a7c8a2876b099e2a6217ac3af01c605bc46d82df05ba0b4c17082b1055e29744df84fb15020e0417a8c471236112433a42f5875e0ac4071816f09f62a0417781170bd61cd42aa8a7d05ea1d64541852f071a3e148ae42f58aaa0ac415783810e6a19c416e8a7f0eee0bd439981b11caa10fc1294675856221f443f84d509a2449a27dc2ef0e6a1d4c3b08a8314fe13ec8ae433585620abc81983350ce940ce15882af137a0cc44df4a2d8eda1d845464847865e1cd416e82d305620abc3af87690ee20f745518a8114ee2a7c54c833b2202272c42381851f0648ac5164c7185620abc8198c3d85620abc19b834914d5) (ReplayFast.packedGroup 6 0xa741d0875f017a1b1c3628f7f233606244ff812925de03040a8c459086904a636386330c621a1481440f1886a03063018656817b0a741d0875f06de0a6c7bf919b033206244ff83df05da06740b78f8d075e1cbc73d872d09ee41243168685017a25bc48c85690bfe17f472a80c102e22d9c5838a1914a62de426a81510d0603c4094417182e206d41a1833d13cd06d66ec8dd70daa1d0c70e8a4b01e228320b8ca1b14aa2b9c50189a082a30cec19e8a1a81832a4c5398a9d121e1eea05ec29d07421d7c1b7829b1efe466c0cc818913fe39ec39686850e5e0f7c176819d1f1a030405e85fd0b6a2c4c575815112d6244c156897282a3129458840bd8c2a054405e8a39148a290c0de81b5104a1ef48df40bd839e1a7430a8171163e2bc44b88adb037a0aac05e82bc82e305c457684a512b105c60e7869d0c2a0aac0b880bd094a2c5c56c81bd057b0e543e54171839e1a7430a896d129e06f41ca86291056143c3e780c312d105464968a7d094a29fa060c29d07421d7c1b7829b1efe466c0cc818913fe39ec39686850c5a185439784f707be0bb40ce816f1f1a1a84386807d075e0e3c0b880c10bfe054431490c51e65054639789ff1cf61cb434286011caa05bc30a838f209217fc30081cf0c2a13dc314850f057a134c0a840c1875e0a74386875f07420dbc7c6829b1efe466c0b7819d03320f7c1768e7b0e5a1cbc27b818913fe18541c781710d0a0302156c74306aa37620a8c15112c103060e786152092115c27b83a10ebe0f7c176816f1f1a0dbc350807d1656075c81480c10a1e3ccc8e682bd09a605444ae895f093225920a8c391055a1a7405e82d10c4e054407889e309362792269c391055a1a7426980bd0f9e0b443e4882b0c4e1f542c781510cb603c418e833d1426288c24c8a0a89a70e44156869d09a6030c3e782d10f9220ac31387d50b1e054432d80f1063a0cf448e44d39316263448b869309a6261215ec1cf0d3a06f441591d1017a030c15e895c8d0b01ec30181d6857b06f441287bd036a1a1415e417187220ab434e821902e21d343db89c914d224dc0e880bd1e4a27da3dbd189067637646df82890c861ecc7d88dd71ba23e2c402846708c21d0c9a24171937a24ac53a817114c91d3610c890f1bb236fc14487b7123e202c4e48a970e9a03c426a89be923f1eec4e1893314ce05c60e88170921f0cec19e89cb0bfa27123ddc2191bb236fc3a182890f663e2c2fd8dd70c0217fc54d438f871e28ac51484a5123d0e3e4878921124628dc52889b9071e17f419d8a590f7648f2491c67f124626d45248a35067617f41c78a4f05761eee92087ba9247248c4db85fd137626c48004923867637643a184a5124617f44934921947e28ec51e89af0bfa45bc520490f837a20943de890f124228fc2528a3a921f1a140da82b90676243a48cc72d0c5a1cbc82484f71cf625bc48c8a53124a1294525491992322a4c49a8a9c9233258c48c8b7713362b8c5018a1692330e44156891915ca28644cf81cd067603c44fb80bd18123c9248cca111322246419d8dd90a8e3742508ca11094a2832508c171039a129456f496395ae2c1c4f38963140707340b8496f92de2c842528b1893ff1b247b488431cf61cb47f980171e2d0dbe181836f07bd26fe34183550251183621c85870c19246e0928d0691cb43dc83a48d78bb2190c31b48c184e21efa370c64f0dc21822448c33d1399222e2a0931320a522262b88acc910f3fc4863488596d62db43a28b2c9107155491748819f22431a43fc43720aa11e423d8f890082105c015842f097a102c82085650cf121f611287968dd73e448dc44f1886e00ac20d91c107e615cc2bf847918c61bac27848798bbe08fc912440b8d4a1a8c20548778ae249d2438c4770955215621b84bb097a3b1c1f8847b085e10cc63185970ace0064207484b96e62dd43a28b32908f318c40ec4790f52458237ac6f50c9e182a30bc2390352185c96c481b86060c2c0e347f18b6e017a2f9c4250be50b5616a8b348fcf09042ef845b04e248ec1098019013a041c33342c9848211042ef8611005a093c2c481a925b20db41644085814202123f2c51120091f4620a84791fd91ed6054930702ae005c04a4761825a3dda3acc36924ed1d4e25c92388e1314a425791268e0b12b426b46bb80464b5a329c2350ca63ce235ac02b1ed9091610f8dbe8467091411946918afe318a1c4d113071208640ed8fd28d1702948b8425f8652097c60846678bbe110421a43c7826a44c21c9c225072636aa192c5e9064a0f1a1c9c667072519d633a89ff14061cf44fc46758cea28943a08a108ceb1cfc3a48a148ccf08641108da10c3747741b342c983920c1434882c88c2f3c840e443678bbe10e42c481a90b0e00c41b3460f8a761586830845c89fb1a3c235847c89f711041208af2899f14ec7c940e7818a039a211c41b20f90eae8348096872708746ce41ab835619e217ac3ab0d7a456c7ae870508861c0a167c68924b90a2e261851885031a2c85340d381a63a9a09ec47721f10386128813d0dfe183a031c483084a108429780631036140430b9191223e0ffa031c803232100fe070803f007a018a070c05d00be07bc070425b8a621fc209cc5d50f69040e3678d9a81eb2f9c0538be705660ac407a8be725aa20a412d810301c6))) (q (q (ReplayFast.packedGroup 6 0x7bc0ff828318ca3fa2190c39109be31ec20d886b1a6a14ec8eb8477007600ac03080d506de12ac24186a71a6e17340b38f111561084e190826f0425188e22283e71a6a4b844168fa31f164b3c4028d8b08c6248c22c84c502ce188c12a8ab0921f0e4469c839109be442463d4889845a36fa331ce711cd9159e26f890e835f190c2ec843d159a22242b886630b2a06bc2b349198c9a3c723d0c47b0afe46b2307c4770c1d0e461c8843b0f421b844c74863805e485a1c8cda312321e84017891f07ce0e4488187d91b1636b46d48069096a14bc51740c5807601747d49069018a080c9d14391923e1e844c7823d123224d472c89251b4e406c4c7823d1e9e044c10c843b083647048da856908ee43344188f3b12b21b741c88863095e3efa4acd01b208e375249acf4f022639ac72786dd124a406c73784db895e14a487e84da924b050c7a747d9887e2bcc22c84b90fb23b9a48fc7a1005e425c6d5491989be324a46ec64f21251e8626f809f19251b26134845b0136282400c89810bca085c021864b1e1a1ebc9b782a70d92059c89f93c08dc308f48ff44df9b46137c46e86e1123e116c48c822b0f4124666d189190072111449a89191b46137c48f8925146634d24a7c45b2075249622d8445124924d68998d36924b45d43dbc9250ff91e863d087b6924b1fac49249278d464d52492d2630f43162c3d046e18dc236aa491d34b1a6924867dd8d00923f137c489c9131b59246687984de91bb137c1d18d9c8dc3416c26f44bba1d205b223ac4bb08f211d226fcd9f1b4649346d186e11a02137c6ce86999e26484c01785830c2d137e6d184df0d32367c6d583010ffe1e3c7ce8d008e973f54697469989be368c34c924d1c8e390c48c8e49004600e4222830111ba20143fe88010b16205c3f5885d08b6403402785e504e218ec32086490e1a0a4c6e6849d0daa1d2a48cc3e722a61ff49678d8b16ba36fc12291188d33367c6d184df123e10ec1f383010ffe1ff47c58dab0d32369c6d692cf25c224646c5469987ce38dc71e92cf25c21a6248fcbc31b391a6634c8e3292332f846d044df9b3e368c26f8919123e0084680491f888a34041c984ce923334d472186e180420e4c9e344df9232368c26f802323d2077c6cf460b848246b423b84411f42184408993b689bf368c48f8301088a1ff43f5900d0ffe203c120857b235a11fc23b84411f42044c88e853b09be1b3c30586110c9e17746d4855f0dc1247e48b8e36923b049c67148898bb2116c21e88892135246e21d8075205212f425d8c631d8e11ec8d649198482180a48bc5870591244e2268da2921f029c8388cc4921304b41919298910710dc09784f28c6b09c43d585e510be006499443c18c6a0f02182c5df042d0b2e34b830505950d76349835c90c74c4c866483f847a263a415c0a1202520962ac88fc8c0f11dc8eb44218daa209423b86070bee1084212846320be135a303c8311f463cec402860709ad20968d685692602403a163c73b0e7e24220dfc305037e0b1a405c47909d91d463a88f5c85330a6416a47f58fea4cfc39747e5886e11641ef47cf9556431a3e5c7cb022a385a3e5cf971b151f261cb82568f8b011c7a8845504aa4d3c20947bd882e468a3ddc323025a49e410b4365842e0d9410847b7a4c64de47f14245845209123dac121045a01c217dc67b05f51eb60b38d8a8d332d746c542fb85f61a6441f838c8eeb0b64827411f9b1e36fc08f8dc48edf2e7c6e842978ed20a5a1c3c3871ff60c723abcdd71ce62d2c59147538d3e1a843ba474d891a034428f431d8d720e1c19b831c8e1734d436e8d2e8dc310cc8a141cf8322073a34ec5dd0dc11a1609d88828cb7153c3a946318d423cca316c34d0f8918a622593388c37093430d46278b06218a1b3c23b06cd180e21c907888df11bc3f245ff87421d5a157c2af1365012622980488a1b14348d145fd885a43fa18fc0252491090e0b7824285e30f9c97940f185e203c2094c129063d163e11e8842852f0a5c1f045178132062404e44d585ae3d32269c697059912960ed80d500b5128616c8f808833010420c449b939a4dfc4e843df897211ec23c88e486af19949d0421586ae08521cfc12d02ae3dda14ec541271502de14e80b7073b04840928d0c84eb0eb413a410fa706043a1cac2610f690e468da8f1508ee15a47e584dc871f116c138816c86df111425391f308bd0b4620a904a857b3e2c40785410daa4d3481e42bb873e06141ee42ad84963e82155c1a9046e486a14ed2951a010a6e38584a1094a2b12149ce430a76390205bc0b71ba6246c6ae40b7a52a34ba01ec03d016d079626284591f59073e272855e83670e7c1ce809a81e31a0c0d982b90f5a03c20dec76f24b906d63028c6e831f063c818417186160a4c1ee40f184f2079205ec49b1415006e0b880bd01e2006c1e5875f07421a8403e816d0c6247c20b6d0d7013904a691f82ba81e302f411e829d0ebe006c05e81290c661efa00dc3a10ebe0a7405e835f06e606241f182d901e2006c39785130c5203c404483a10ebe0a7405e835f018206241f1863300f602c4955830b0836018200dc6330d8e1c9c00d40f187421d7c078872c803705b4087801b1ff103c636286c7053a1d7c977851701e105c605e875f053a18cc094c23f0cad03060cc8f26817b) (ReplayFast.packedGroup 6 0x116c48d44ab813e1b8457943b9887e253a1c8c00507220e4c1dc44a78ad247021dcc0f70772129c35d80e30956113464b44ab8a9247244028fb10ffe3e2c10f90cd0ad246b423d8549005e2e2490b87e519320b346508865076a4a3c8e38483194e160457a8aff0ee22c02253c3b901ee10fc25388671929129e2ea80e300720c043ff88071f1640940178be50a924c5c06d844d1b7236bc90b87e51b623edc41a8d8c877303dc6de86bb194a0e4e013843f013e129c5794391800a03ec1c98391077200bc651809f094f106c06243b9887e2bcc65143939b7603ee12085df01f50e4635d80f681f710fc07d4171872637341dc8dbe82a312e40a840fb805e15ec82c8fa0812f46f40b8400ba3fa408a002c3910d22001400580a71a09002e1c8803b01ee24d42a189250d22001422284630ffa1fe400580970f564bac0a592d11a1d025e07b8543088a118c3fe8c510836025c2ac80fb1a1e0dbe257800d262d03ee6b08d830646120c5748b42812f03dc2a18463100a20f47d88c510836038c22c84c502ce2ac47dc8255012e087c1b78d1322d2380c4f5858b0e1a15a42e581e50abe1dac2e64097898a35346a08e0306461c3448f81108017150c2228463100e40943fe87f90fd61ffc3cd880f0076038c04b87ab029603ec2538119256247140bd800b092e1002253d2d11a4903ee01d87ab02964b4c20d816902d6316437880d5276205ea04bc543088a118c3fe841b07ce025c2ac80fb2552175469288950e2903ee69480fb1b05025e38d821f0a86111423188011012201441e8fb10ffe3e2c01d80a708360f9c68992a90baa4cf44f5935d25ba2ecc5d785690ad615b4368809723ae1bc423b8e8301aa129c2558481016a212417f910114dd1c6e22283e71a9a4aa468c439181ee24d42a189250d220014222886d0722256432582690f6e44943ff87fd0fd61fe438d8c790e9632242578f1b006649ea3a5c26908b6059c04e803323de100a38dc80f07ce046425981ef0c521c6c2e98c890efe323a1c8c543088a09dc628846301621d2c3ff879b072217941388fb30f7e00640a5821706320c8c63c81191fcd0e461c88d028f6f116c3db922c90db21b42268c8d0d763532436c86d12b331fc35d8d3e90db02c42a1844507ce3144231874b0ffa340c1c88c8d2552175463c8323105e32242ac886d0e2924d634880051a190dbe01d836e924b1a440028d10923f033c2914803a3863cec4019124921f156443644a5804e027c01d8ee7201609540a58283094a05ea07dc3e7088a150c23187ff095e201c81287fd0ff21e6c6288119259e053407d92ad24a123ce20d8027013e00ec4798559221a3ea21d5c03b07550016210800490cf470420d886691af15244f54867813e497a210c09f087649a207ed05d1245001607b88670a8611141f3800501fa108495491c90ffe235c487891e924708a496f491f9f1611346568b5d048a4b7c6df490f81ee111462880f7088a0f9c9548c9116ba326246bc44507ce4aa4655844d198e31445ae8cc88843325421090f3192d222e36e90088843111407b8c510a86329410f8421043e32646538649106e08f43908559159d03f607b88671946001635d888b21e648b43ff879b088a235c6de92d7000a36bc6288db10bca2d7411e827101fa363246bc44507ce4c646d78d8d18a22d746d840fd8232411407e488b8d7636ea433cdb701ee1aec64f4835876a4b92416c44d19f91a4682d86908f3312bc241850107fe1c342c588d68e9732046df83911a811a4607b86910e96442468186bb18ed1e2e2af88b68e9703dc22291250ffe203c2a1857b0c17177c30546918d22351c6a99109243e321a348c4fb0a9236dc233880110ba47ec64f46238882177c79a45678882094457944df8e1a448a1c9c3b510cd0e46916878b1e5d0326013809f019107be034911081ef03dc6d1409788b200ec07181db03fe07bc14190e904aa407404b42f1a19e148a07bc0f7014e03dc1c98f2d09be0e4465c8025072603dc222905b0bca330c11582f11f262e942978cc087230e4407b84df014e31ea1c9c56701ed0bc62228cb90d2232fa082c6bf099503de6cf810501ee0e441c98623222600041789317146636a2348c53b1e95188e1c99113064300946ce42f1872611148a892bb016d04166cf810501ee137c649802b08360bc42c181f920fa36b42ea8da71b220c82178c3930c460bc44358569219a20d465791571b39188e9e68e3c86433f546d042f18726019c2229153063e45443ff8e371f164ad4178410589be324c8848daa81ef0c8422d84df072231ec01d890f0c4603dc21b85e5035209c43d590291ff23d6c08340f7921e0e4426f8c7b06420c043ff879b0c4600ec01585e5035209c43d58ff9003a3d6c0a58319016604143cc80f71b15188e6968d2b043e116c5da844501c6106c2f280750c464584348886a8c4700ec3d5814b04e2179423087fd0ff21ffc7c5841b08b634d429d862323ae11dc15e8d3d0c9220dc5a487210ab1188e2b490d1111617d43868d3d084a14143908d368643137c1c88c7b0642243c69d8d2d0056106c2c181f920fa188c3a5432189be0e4463d803b121e34b4695821f1a762ed41f380e30836454c3ff880510023e2c7d88809219a15a48e091d710d610a469a93191b16480c190836f83b6)) (q (ReplayFast.packedGroup 6 0x44546668ccf0a763cc422f866b195518d664a80ad07f6008452b877f225203dc74e8ea11846057c31a8e108f3311143f7852f262e333422f80010ffa21f43f587f90f323342438c02524d9219e43380ad1a0921b62f58117035d219e1fd800521761b04056924d18ed20d620d8b48903b1114797906b2019141e41b85070f551ede7ec8e1a8eff11143acc02110f91d2e012821d26091c6e78d8d808d8302b4681466ba0be4a72303c5690c0d188e1129150823f02b463b40c988b6037a056c11f015a04cc21f8c57023e3d8c064460fa03e3cba08fc06b07f608cc81380ac81bf3c4c2ba8583108e0fe2056c0ad0d32037c064c3fb00d6032206fcf63015b01ac1fd823301be02b408f8dc5193e493420e8db6848300bc12085df20da10ec2bd83f90c461844076907a823f43cc08f42ad826e0ab20ffc54301ed037e01d93ab015600bc21d91c1083615fc8da903500ba11f40ff80df0d8219ac135411f823e01ac1fd8233083b028420e411f80d60fec1198421088a0f9c38d8d8f087612cc050882b023e183c6e4931923fe372a307c02f087615ec30783f88e371c6c1f3874b249a363421d9319014220ac8ff8dbc8e97324421d9319014220ac8ff8ca48e371c246dd924d19451c2601787058142425a37acca11e5e36e2372c43b014220ac8ff436d86da1d62370c0a719291aee10f821b1bad17ce13183b1108618e2127cd1715e6044c10c824e857b3e2c82990430579129636e934d0fbd0dbe2618434859311649e542ab84f22b72119c005046609ce2c1841b23ae07e4014803b0d75091e014858303f20b22119c0f70e361114892800504663cb4123871b000a08cc5e1844501ee341462892bb1a0d091e40088090ffa1fac07b871b0a8600141198bc304e6192c0f982471916498c2c591cb0b0610b42e48b470d4e0aaa139c807204a200442e87fd0fd61ffc40780f70e36150c00282331786111407180b10b060dbc6458bd31aae4034931847f0b16036c92380551b02076c88684a50c921c842e486390d5e09ca252cd890abe23bc88d93b286df116c2ec86432116138485784770d9e1c12164c41b0dc10aae06d8870849f201c81288051f62116c252424d8be6092e09e86e48467001422280f7049a08cc1258543049e0aac689844d23921ff41b780311aaa32242c18c5103f23f546ea42ab8a8611141f3804d1a2611342ea80b11a1e243c384403d805206a4155916b007a09aa127c0f70496150c002824d0466093c1dc8715089a00c42c182c90dea322a164d109211602c443282c88e2b36048848c888773361c8848c8c849f03dc1258005049a08cc01c922d0ffa1fac78d8d0e8497001412682331af200c42c187ef0e2908ce22283e701ee0ee42a1824f0e961dfc95491c90ffa0dbc119843b1b8e31446ea824b17c22bcc65a477f81ee0ee4127874b01ee150c4798ca48e9711141f3874b0baa4aa43bf8709000647a40ed92428eff08cc21d8dc718a237545f08d988e9748b43fe87eb248e37ea127c3b90efe093c21d80f70a8611141f392570b0615645a3912510ca1ffc407874b19f2120c03188990e11093e3bf83b924ae093c67e477f81ee0ee491687fd0fd61ffc407874b248e37e23a5c5430b06182a127c43b0b062d1c23b824f022644746fd43b981ee0ee421d80f724ae401c2c191e50ab233cc5a3848310ca4bec5ad42c98ab223da126c0f70e36150c12680050592116422283e70062160c689824325524724402883d0e961edc63f8d1b083600ec0fc8167098a475c0308ab10bc21dfa3dbc0f70486160c0188c510dea02c463c8c810f170c8c417477f8a46095495c474b888a0f9c9548243009a02c46828cff18a220bc1918d068e3700141648d0c8e2b321c37ac41b007607e4370d1d70d770184348cfd51f324082126c0050592343412680f71a22150c22c84452212422c23b91250ffe203c9588c7909b31314940424d81ee00141648d0d1a26113491687ff101e344402680b10a8611648458477049a049426c84ad250109362c1804d1a0e039412686f501b61e2a164c43b05921a4407b45f38dba17cc4454691888a160c92b8b4708ee152422f87ff101e1a4464f92b10dca32445f08c988d2311142a492e708bd0b26348858324ae0b24651469181ee0ee62c18391a5b64692002c0f70a92111400280c90722117c3fe87f90fd6038c22d8a33086e1a441dc802b083647041f985730afe4b4c42343b98d76116c2a4844508be1ff43fc8c890c520ee463c4691886e2ee46a492470c5231f468c802b0836470425f83f30afe2072283c14b0e1a141a2c0c45b205106be22d85d90c86460c0d74391872200140648d131a061134682843701ee1aec2a4821f13d615a42c045cd886e16068e08c768ae322dc45c854f0cad12ae2b88f388723032400280f7072212ac68885810b9a11346aa910b221231fa2e6cfe510022174797910918ed16068848d83221632322b6c5df047e4e12255c39101c64e246c38bd3089a10dc6ab8fe5100221747978c8b0fca00ac32243919a964e246a493170072442463e40c9800a0e4425580f70192116c35d80e31712246a255c43f09550ee625f902881930ee407b80e30ada106c8da88650192120c04f88f0819330cc064456d8a92111422f87fd0fd616040718b930ad916069238db88adb) (ReplayFast.packedGroup 6 0x11148ba87fd0fd646ec29d806307f603dc00280ad0b16201440b817304e21794426845b0c8218ec98f870d0d421ca403e80190086072c0e38d1506ca1d3c683417388b6179413881730772190431d832b0652192439744bb87f603dc00280ad096e31da1ffc52926a50ee622d8f58864f427400241f389664c2a031c0ad1a260fec07b8063000a07cc14f406384ca0fec07b8327000a41f42c1841b22a61ff43f58063248e1202031c0050062467c23c8f13015a2e0c5c280630fca3222031c0ad170a2e0c8a987fd0fd61114241806307fe31e42c58eef26590c9e0568d05077202b468691530ffe3e2c00280ad07ce4c649708cff263a341a086c12d064e043225bc41b1e4512ae23c908a890302b422287fd0fd6403423f8e4b1a1d0dbe009919684cb047c00241c58bba0dba08fd0a9006215f40d4823b0bbe07142e1860c815f1bfc43b400584ca0fec057800526be047a151c4bd0869099605780ad1a1e1fbc132426d8aae23f2132c0ad04ca02bc6814095846a0252132c11f015e02b413280a720b6322a132c11f04ee0fec057800501ea02b41f380a7170a0f5464691530ffe3e2c1368c8711de0994644426d8152029c056839504c231e491980631911099698c8923113102be0578a57023e09b437040af823e09dc07a83fb01ee09b425b80af0976008488a912904323eec24080a904ca049c2554265985e3a7474d86510af610e422c910d04ca3c341514481845a120225dc0a70152305466740af87f603dc13b80f5096e4c5c3f78033015e2e4c66683d511de334a25bc3fb086e12dc0538c95004244a47dd8113015236e425c85511c9644347bc84ec896f12dc98b87ef00662ca46698063072a32aa25bc0af00664c5a240d35f1baa02a424044ab87f623fc07b80a9007211148ba880110ba1b4c0ed84ab0af610e415144ab8152375c240c3cf26c23dc2201c45903da07ec25d4099a5a60f5204ac0a925064e541308019054a026404a83cf121a055c85f426d823e100c136822b04320fec07b84810c06295c0538ca28903047c201826d0456416c1fd80f7014e295c416445f895643c2136c40307f609b407b4403823e416c08f840301520094222879723d208ac11381db2736375a201c0a704ee03d4201910f16520f5401993171745100e05384031945018e22283e70a5e018c9b6845e8807029c18f8ca4877302b4688411f815a047c682811f0c6a372c08f8daf08060ee408f83fb004a12dc24080f6896f11142a4845f0ffe1e3c89b8a5719ad12066e2844511de00948a987970ffe089c3c78dbf1312371c9a08d8e8807047c6d783b9023e0fec01293bf080603dc8848445229a3aea201c11f07724efc0129109015a111475d88ef0a763afc7c9845f0eae1ffc9a087b68773047c1dc8dae84db009413643b9823e0c7c2228dc9004a15ec3cb82270ada36fa136c4452609047e08f8f8f04d900fe01d80a5007d0e1e19b838684db047c31a8dbd22a6200442e826d0772100c02687ef1b764e2437a43b98772100e64a91091b750ee68a9880110ba0fec0268a570fde44543f080f7044236dc6dd86f51b6204740af87611b1909b68a987fd0fd6201441e87ff1f161e3c033844507ce08943bf85d510fa486486692dd22a24cf400086b70d02134498b91ab080612042c6856f104212dc3c0917318562e3c4338c16823f0ee436083fb000a18d434e826d07f6001438a8867023d1c56056803900163cbc40e93170a8e1e0c23f87eb1c961c6c6c2857b0ddb177c46e426d886e087c92691530ffe3e2c86692dd0ad21b3c8e08437015a2e0c5c2826d191212e42a887e509d509b60568b851706454c3fe87eb0baa1114241931704da0ffc0068c790b1612b4983932d1106431405c832b21b11a760568d1287731b041fd80050c6a02b422283b91afa2f1c5e487151af6442421c857b190e00e40058f2f262e151c3c18d791afe1fac22c85df0c9e1a748dd843509c2162c26086ed25d91c560568bc9178e087c9269153190e1ffc015841b1f1643342b491c100760294214803e877302b4222853b08be200442e8f2f0fbe0ee44778715200631da477c06311e51f7e10f84450a76117c400885d1e5e1ffc05683e711de17544f5856911e61f7c01593ab0836470401d9003014a10a45e6803f875200fa3efc7df191123ce222853b08be1ff41f392e9262d23c634b847c91df02b41fd8c8d0056106c01d9003014a360c02e8483273a23c23efcf8b03de1f7c44ccc792682320244ad06b2515219e015803b0836029443587f111e918d643386351b5e225444c802b17ce106c5f4866a91332f9c9df81af19b21fbc5198ebe912b36bc22283fb112a009485d910901ee15247c9845f04561ffc75d878f226d22560128445112a335c29d8f93043208ac3018cd8912b00941fd8a570fde445489480f7043208ac11386031d7e36fc75d93411846386a445c02b083619aa31ac63510cd1e66015841b25a619ae21b845b07e60fd423d8573108d18d67c7845b0c6a10dc436866b00564eac20d91c107e615fc2b98be5108d19ae21b845b0cd61e6481d8ea08f3310dc22d877f2076333a335c4450fde14bc98b8cd100021baa31ac44507f618d485d910901ee152422f87ff0f1e36ec112921d1b6d18d622d84450f3218d42ec86430872180c27082190d9e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x111c29a87fd06ce18943fc82550b16166c8bd84128d6f047493846b58a622dba2bad285096a38a21b3c455008e14d42278711100a1ff4312883d0ff2162c72b8413084a0d9a0aec0a50e6248d40ae93a288bf049c26d43d783be0f5a1a8c0051bd90cfe11a845e85370a6c2ba43398672275c554833b155d0ce619c8351067e2bba19cc9f1067227a22c3c5870d6a1d243a08b7c8d6b161c59d873d166d06de0e58043036d1a7694d93228d2b116c8b24401844e100232ec06b0f95153696986c8846708cc949438f8e6a15321aec6a506b90bee39f82fa86a7236c1c740f186a603c21bac4c121b90a5e1ba829687bf10dc1ef436d86da19721c7d2d3071d185e20a8854805b00b430b466387da1ad2323cdd51ba2447476146438e7e2afa306c5570c190aae95e82ab151118ee273855a86df23c41b7463581ee3942316cea90a6a3ab22bacac3128914e62ba854d0a724e4472f427f965a2b3c13f8a948a7314e42958e5c8a9b153473885351ccd183e2948d84858b394c29b82c48c1b3eac5a4460396de2db439d8b2c8aeb15d46f745f393be37422bec57d11d10ece1d98dd08afb240c39f8906868b15f46ec4331868a0cc21a6c47100390d0e1a68b1515d60d0c57e427d93fa271c13e89da869b281c4f7833d13c10b1e48582c711da23aa1a0c341069a2c322eecad315a21d1455a45d9875a1fd2002d09d000917368719399144e288a2c6c84b22da2dc439d8b2e868b0d1419c9194868b23641a288e0866f0cdc55c8b1c866f0cdc1a4833d16190cde576833715ed0a3e14788df066e0d2446c458993ba276444889ce8b0f2dbc5b5873f165915f66fb8d1486670ccc4c3862d15f20ce45874333875e0ccc4c345759e06198a2b8c21b07ad13f637d8678800b001427e82510c0515be0ef8a908a8b11dc0d7c1af231d14562a38dcc89fb1f9c00244d18a864b8a081c3ad22b50016081800517a2376a267c7350aad0cc646788d10662234a25ec21911ce21da25dc25523b10c9e36c83268883011c7a890a10161040e436810287af0edc29a8fe08207040c0028bd11b650ee6285855a87131454209410397a2040a1b3c47f0a01040e1dc8103000a442466f905b1d56110476b90c70f22217410e81df20ce270407b80330f61040e1dc8367071214ec012845b000a221c32185d91d5a10e40818f3107ad0e261dc8367000a111c1c44367804a176422d86470bd6045c1b380f70a86048c081d0af09c212b408144b7a27a03da11dc543047512ae23d884689030094223914c88e722fc8a44445843a3e4a220c44710e110066d782211b610f561138e75044239fa1c4c02507121e5a113c22707a90ffe99290c687af047470943d5843a36fa1dcc0051a110e2610e8dc084c7089c26741af8ffe203c1ff41ad824e461479e9046800b06b400282490c0506b60d7800504ee03d40d68167046a33b20d6c64704c608d48518927076200640d688370f563da463281fb07ad06be0d7800486cf116c8c183d4835f191c13182350be60ec442187af13da06bc841432b804a36d20d7c6c30b4e0a82002c1af00090c0601c860e835f0c040d785d904e243243f341af80022f040d7411b82363652180d1090602000464e8039214a0caa069c0d3091d0cae00280011b6a176432184e10dce1be4255857517ee2fcc33c4005800a190c2ec80011b86116c8848c9d0072008430184e1215e0864037879110ba0cac8118db486cb0eec2a2817c800b001422086430bb22b342bd91ad08d615ec2708c0323590cae27e908a864f14f494e43018002370a15fc3bb0a8a2cb211dc123243a1e543c98fb106360eec82b41f582464caa0d3c16302ca069c63281f50d2905ce015858706ce08ec0d48589065205ca135cdd102e24be472042658a7e036c4ba41f1803a11cc05d40059a1600060008004815b101c78c40639b7e4c746c740018b06018c000802100620e22014c2bf04d63d6a000c00107460012000d1b300c611140f880ad04ca0a7c03780010052018c1fd8cb3252232640938c9f260e033c98b8326853f08b41128dbe84cb188c4448070815b07c40318265053e01bc000802900c6001422283e706021ff43f5840108fe02b411b9011263a329464885d5023a4c8464f83279c963282056c0290226018c05683fb01ee02c408a8c9110664c5c650429f8052018c1128c9684cb07c40148063088a188c64b41f18052099465141e7879e06a41309261053e079c9c681f108624202157d13b0f6900a601480050b0647042168423096e018c00280ad1eca3c6405b4029800a12dc002858303f200a4031844507f603dc9c390c100e108ce09181211d95018e11982af00c605bc056844d1a2508ce05682af065617ac002823300c605bc19384230b0602c407291530ffa1fac2a4836518ee491c68743658b9a036c2b8432b815a099468843278d3a0abe056800500c605bc119832706563cb421b82ae865728cc11940c9886e00c406442afa57605e405891fe84670fec031816f046505e6053803b005206a496092bb20220074066817882e70abc0e4406382e60014796806282e70cac01c931707f605cc07b848106010cae00280ad06563d9c5c1432b80c605cc1fd80f7000a02b485d843700622e140644173897600142c18031015a05cc68641c78bca0ee20b9c0ad1a0a) (ReplayFast.packedGroup 6 0x249278ce8801312bc29386dd09ae20343f58f1b00120e1a1b8c58306e200b63d0921300590dc664e855906e119fe25785270dba135a1b8cde701ca369406d852713250c0607381f3193a36d41808dda869f0d3c2ba83708cf702c44124575882a468c09487c083eb12bc0fa437186e2342a1c9c44f0ff21fec2818feb26290dc61b8863f069e039c0f983930aea3e743ca883d1f4610548d18c5b22b237b422a929b0c2e458420a87c10b2e162c02390cd262a15a412a87d1210a47642fe45759f3a1e343fc8795107a3e8c20a91a30f82316c23f858b1bda011c22a844f0baa45e498a861d0d9e0954386859b0882145c8ec814b0aea1de47d585028727039c64e4371869e039c0588370870f149c257848308961fe497a8501256633ba1a7c0e703e6327468581371bb506f61c388e2826f49147ce40e781ce3f7c20d80e7236a3c540f981bd0f8602ac68e8137131e374443280ed036a379c6ed86dd090623ea0dec41b01ce46d492b81f310ca0e4c2ac81bd0a4e2d6c33d821f1e2a46d4076834e8cf7120c743434f8a4e2b3c11e8dd1036a0d3a062c41b087600ac06243938726039a335c407086906f62ac81bc89df0c5427745d781a24b02254c41b0b06475c0fc802b0d22106c2c181f90ba200ac5c68fd50501106620d84a92596175c543841926b610a42d191c08baf00ac82a83f70852168c7eb44a98082106c2dd85b1205e4702073c0e70836029447a40e784e6039a0dece5d1d9a14cc9cf40e7883600ac33f843707e607cc9d583cd10ca106c015843707e600ec361863f275611e4435857f0ae615a426680e7169a06f442488231576094c19784a91ac635dc5e284830dee19e45808b5f0d6648da254c32b23721e547d185f50bf6175c33d86de837b440457d40e7883600ac21b83f300761b0c31f93ab08f211dc435857f0ae615a434f86a70b7619e4335806101aa0c5416780e70dc612a46998d630a66120c5ad8ac909ca06f41298209070112a619591b90f2a1e447d18809219a398c7698533090612a233dc6830cf62c22361ce830596018233fc67f1cba106c0f986b58ab214cc5a4467f83e6149c2ac88348c7f087c1128d448c0b082c102897d08690ffe54391d683e7371c6fc83ff03e63d8c302463b886e2c9434283d32686185a302cde903e60ffc00084371bbe105494d90b92346456430b8dfd08bf1a14129918d15750ffe1ff8de908be151601784150c563c548da91a30ae618121ffcde90a8a3bfc6c080011dbe105462d91a30f823c24224812907fd151631f8de90a8a07cc20a8c5b23461f047af81290c7635e46448d831f823524553800b11ea225c5a487fd001a4b3c0ca84ad1f5e349231dc67f0c7504a601881288cff112433f853b1d36492c679467f91021bac0108cce8c773c0431d8cfa8c7f37a42a280011dae33846b3863b95563e721ffc3ff1d4115160f9868b0a8907ce0f98dc68a8b37a422fc0011bbd07ce0f98de908be038c3d083930a8a4a6c22a84150c2e46d48b08479080d151607b800119c246940ed81df24863a2a22fcde903e6117c071854508aa10548da8f15008e103c2cb91a30c0b03b41ae4545800203dc76b854319c2156406d849381ca264a22fc09f1fbe03dc2ac80011dae150c47e41f39b8e37f40f98df886a308947d2921c83e737a41a881f286e3105447a435181c60d441b880b10002117c85c929b08aa3d4430b9161040e235410f82251a91117e7708d6719c21026112920e86e3038c21183cd00020dc21e6c437083600ac1f98479238215fc43f929b08aa0ea6203916086e3207c07b8e8b0e96359a1a8c43701c6116c62d80f70002313c4458ce1243e3a2c01880de83e737a41a880010162038c0f98409082a4a6c22a804723461f045cd83a90b3a03448e986af079a0dc42c181cb0ba10f360d8821f11aa094c1e685592111102640f80f71dae496c6b341f398b607ca1a8cde903e6458c815835106e33a8c71c8e9b1a92112492d43519bd200ac0f9841b0f7a40ac8b1821f05e71f042ac92bf08122b3c101820904a6166c58d832f01a2122c337846922960fdc5b7856913d618fa0f9c0f700023b5c6b381ff044a3fc490e40c595e6027c062419983e6124c26e41298352102202cc45300b240a2070c735000a1b0c07087110d6903861a887350d8e03842ae80051ede00040948711120e06540ce8a211676133c37f86f909c6422c1e882cd16160d1c6e7412980021cd436380e10332416c2238535000a04a4271908b07a20bca094c7350aae038600287350d8e3dbc29a8b6f0e2215ec88486cf20b6000447e8129016249548d680f708ee03840d78eda825314d400287350d8e3dbc5b7871120b604a400085eb022e00140b88de306c7185c1e88455207d04a6000853516de1c442bd86cf000a04a492a91ad0a8a3b6a094c0050a6a2dbc3888dcb11fa000438786cf0e6a04a46cb827f1ad63b2422f8eda84ff300c1e841298e6a04a43b28f2b062608fc13f42f39d1e35ac4408eb083330664302898f1f42065431d4199805e4e94271855682530cbc5b5858706ee0dc41b181890332283c5818b1b149a264c179867f02511b1e2ef84e08b0b161430446c395aa3dbc2704171a5363152070c0e102e11b0656a872b0d8e10d2070c43d01c105c61f0817116590d9e22a80470e22)) (q (ReplayFast.packedGroup 6 0x2b40f9805900123714223832f0a52325c01091911f261ffc115878f1b5e308c03142ff815a0024179413d83e602b402c80091b9a04f468242298002353a09ec0f5027a0f4c37b875302761554278413d85e6371420b9163095e019c8c787fd1b96225c8bf40ad8012370a02cc0091b9a07cc0568dc300b204f405882291a5a240463f42299b7e0a7c2238f4522a2048465d413d9b7e03d400083cd1a9e000409e8e3e80b301646e18d05088e14bc14f84630ffe1e3c7f18c9680b3370c0568dbf000210dc17f8d4f0a5e3e242b48059045240ac69f40598002353c4f580591ab10bfe14f843705e63e242b491630a5e27ac6e542f98d461042179c0011b8102b66df80ad05f2111c1798d2d1006354a179cdbf05e6390c09ed3a70f6902b617f80ad1aa614a42578dbf0002353c62d85751a7e094c6ac8229027902b617f834d053e36fc17980ad19ad0d3617f8dbf00020bcc3458eaa85ff354414f8dbf1d6612bc293838685f336fc7598d511c8212bc14f852d070d0bce14f84af0a520e1a143c89f145d09361389309106d07c62258426837b198448241918efa0e843b9413d911e223451740ada6663f8a004c13d015a00240c3c0011bc104f609e802f0876039c2a2813d815a344409e8009015a07cc85c84470a5e061a09ec0ad03e60024223813d082e40ac0c881bd03e234e46c48d7b1a9612bc23388050ffa1ef48b887c11f621fe423f86a70a02406412a808d0e1a349c90a8dd70646156420c8f5f0ee60f041bb810883e307cc00480ad032204f40de902b082e111c44086b51c7506f629485371cd10646345813c830f22046dd413d830e04f433d4187801202b409e81f3088e118c3ff88050ffa1e3c7d887f90322375c0c38dd7082a111c90886a7191609542ba8757240a352a0c8c00903e602b409e8447032235ec2ba88811d39064620a91a308fe0cbc2238463100221743fe87f9100a3ec40b784af0d4e49ac28082550d360e640c88bcf191615d46a5802303be01542f982868323220420a91a3008e05d46dd41879af633d41108fe282eb00c41a6413d801214bc0f940ad801207cc0f8813d015a05d44318d1d01ee43ac4039025000214dc21d809f26f62bcc895824f11fa086427291ad0ad227ac7648de51c4d05d60f8813d001207cc20d81750d6a03da0bac1f1015a04f420d91b503e6002443287c302ea02ac4c7852f02de23e447e8187032e06442ab88c911d222e427f82f9120e1d542c781bd1209080e32f93bc827b02b400481f1027a3d8c0008c9b005b03dc000802d0b0606ba016c0f7000200b40d7d039234904f60f880ad001207cc1c8813d01ee00040d78cdf243e3a220d7c0f721d61ffc7c5880f000214dc257824d035e080c1798ccb19b6156410f823d159d080e00082031b9d0bce00091b50b7216f42d28559113e22745b58a9516ca2d54517867d05fe07744278592840711dc88e8113229d06be8d684770ab206ba09ec1f3001202b40f883910a5e04f40008ddc827b111c23187ff1f16203c09e84af000220ac73f821f040615a437282f28407080c08980a11e9d06be44f889d035e2d8a1c8c583235a11dc000852f083a156444f889d16c606bc66f839101ed06be0d785ed24e5000e001800724e50bce00089eb0bf63b6c36e8ec8840742f48d641f1815a00bc21d81f101cf10543d080e7236907c62a280ac83d3011c22a802f08760284813898f1ea22e6c103815b040607c421a413da61e04f425240ad801202b434880090952038c22f83cd08be1ef41c9867f082e12a4015800903d20bca1c9c1f3095e002429484cd0cfe117c20b8041015a12a401584470f7a1f0423f858b231e1ff43fc83930a0e0bce8b182f28a0f087c2838d4c815b12a400481f3088e0004056869f01ee14dc335469f801212a4071845f079a117c20b87bd08fe07cc00484a9015a089434f80410056111c998878f218e38dc29b90eb0ffa1fe428382f28d3f0894223852924b222046ce40ad801212a422f81f30cfe03dc87587ff0f1e1ed41128071088e14dc92c800101c6377421b8f1302f2378c4f58569231611e46c98bef015a373a33fd02b08bd12a60f9800908be1a2c348844700021a2c254852f0cd722046d9445f88be19ac63b8d0101622402335c00908be02c411288d503e6111c33f852f1102325411284470a5e118c3ff878f00e208dc65940498fd2012222fc45f1a2a07cc004845f088e1d64653445f801207cc33580010d3e1b0c5c18b85190614bc8c88415100a1ff441e86c7190e10dc30b845e8d8f1fe40008c83082a111c62d87c10d4e4d4464646c38002342420a852f2322201447a8b491f6220f40c58c5b0f82166c2c582550d674c545828d4c8d4f468c98d859a8d3f111c33f852f11023252335c00903e600042ba866b1a111a460008d088cff111c3ac466b8002111c3ac8c9a8cc714bc5a443c18efa0f043bd4009801237aa2f9c05101ba1f1a1a6c1a9263a0d321c3c127070d0dfe055837e870f477c48e437f887641543318f88831f46f40c7437181b622e21a7c37f0be50c06066801c80130d3c00482ad882a3c542bf91b5005e10ec2a280e788f24a6c22a862b0c2e19aa004c34f0876039c0f9830106e2493c6ed843b0b062d1c23b837100120ab46e892470fda203c33f8de680130ab46e8843b19ba) (ReplayFast.packedGroup 6 0x3f667c8c8b1986120466840c3994a3d0406180e98486324a061c45526ee03bc65140bf907a20148e440518a76112483b8c95004a118c3ff878f13123242025c067089228bc0039270800743cc02580c3000603f2006c6cb07f9000e00180c31e82003429d8243099a47243ff878f0d564ec4490400d818603d4006854301ea030c0068f41099a01449d8937702963064403902520c5014606186ab000500367a084cd01d236aa001c0c31e8211540238449099a4afc08385d504864ddc8e4814b0ffe20143fe88010f1e20f43fc885d029e4cf421984af0006141423f800d0e26104c028804f0b160bf405f9169039a2f7c12b410781ea030c7a084cd0ab24afc224810701ca0554154887510e64ddc0a5808d12a607f43c7814f0c3213d20aac4cd01d1053e68791391b51041e07a80c31e8213342ac92bf01ca22dc07482a881fb03f412185d5089213349bb8f4122ea1ffc3fe878f016e052c2668fbb1f921c2c6c584db222d03f67a0845508924ddc8ba84cd016e1ffc3c78fbb1a2203be9418107250103a6328841508720f4417b857b0492080c008908321a642da061d0f304c642ac22681ff02e6030c3f78c15089237541d1917501fa3522061c26321564a1c22680f503fe17540b984490186305407480690fde3492061c3cf065e133407a80ef02ae04b40cf883303464e7407485570e6a195444d889310f60efc1c580c30fc61e7c0a740e987ce49cc1e784cd1f822f349a391270ffa12b425987eb1a4a498c0ab812d033e04342c581a31f5e05540748311062a155c05c86551d8e1722131d0f302e634220ffc17303fe43cc82d90ab089a098491987ef1b0107fe0b990f320b635a20b9c1ff004219a40008173063e0e8c73f417380d6090c07b80a90002019c26683cf04c208c49198811054a05cc32a8fab0aae10620ffc449096e11240ff800100423b1482d8e8d04c6375a0ffc449264e02a4000826120b608c44088e24809707fc9d6804b1b5a44e43c787ff0f1245d20ffcc5b03fd0b46116837e83ff07fc168445381b605ec07cc7a50f4e1e6c42e92fd01f10b46879869083ff012c07b913904d207fc3c8885d0042048c168444b8f222174168c7930636036c0f1919d02f5012e02593ad05a23d0400080a90896000401084470a52214c35b8e2685a30b447a0800101523a3c8ab878f0ffe4644225cc151dc10b467a082d08867111c294926a85a3000482d8ee4809703d404c40498096114c20a840b0091012e3258457082a0b442cc840b090e12143f486371e8e1c9c7868ec70b950126325841500960122213cf2d1b3910664378a2e8387070c33c441188661eea1c4c64b0b320e2431c43fd8d9a10d20c7c3e10cc2035a04bc03b012e063c02d43cb8e6a0f063248058873308841118d72872714ec35b4391886e196a055c02b0156029401d803f086e106c3f891c0807f00ec052802b015601f420d805f0b6e47041fb8429040600fa1c3c45121ed0dfe6c88425070d0bfe36b86d91d750b3e11082251bad0af623484ea84db1504307415d9a3e375c1128d5a81cf3e8c98740ad84420ff2055d10901563724345815d0846057468e80e7015a02ac052826d1ad23a342a388fd11021544828426d800202b20aec0e7015a1cd405290030a8e09b2056cdeb0157039c055841b0e6a07e42c192650ba242b41678b8c8157039c39a80ad0156347480986610782039c05680ab1a3a1cd4809866102ba0dfc68e85470156404c02b898f04321cd4330843b005611743ff82bd00020e620aec0e70156404c6e886d708362d3a056c0e702ba0e4c1e582ff0d16151c21b802b1a9e20d42a88d55083602b217fc3cb086e039c1c9815d05fe36bc7c4856922ae1e543c78fa30ffe0e4217fc39302ba0bfc1c9815d0002455c3c787ff2322400c75643cb8726057407387350a2a0294801826c8727370c0aec68b072605741e58418815b02b41f943cb88220e4c0ae80e70836151c0008bbf177a087c015886b0ad227ac1e5441187260574208868b083300046a144118d16087c20d839302ba039c01580011aca2ef45df935d07973f0c6b543938d16039c0ae8393000236ca1c9cfff218d057620d83cb01ce379c5fb8bf3005610dc1f987350d16400c7e18ddb10ca37a46f6815d07250f2e073863f1b6a14f420d8d0b0daa00948638fd10f2a1e4c2128fa31e76135c303905287834d246df4399920a1b5c761439389064e4a1c8d1b708c905662a8815886ef00046f14371a68615da1a6c3cb07860baa0ccc6dd07ce12cc0f787cd0fda20340cc40e7a006039a0acc4b902b233c493780cf1db107ce2f287a303ad05ce25984af1c4504f65f781731b65039e8848058815b120c4328b4480b301640048dc880b30164017843b001202b46e180e705e502b602c834d001207cc05682c50ab20dc409e8fdf01ca325c06d8992827b00042238eab027a33548ba87ff100e203c81291c3146236fc5ae8e12827b027c09e43718ab20b1422380f71c86011c25791750ffa22743fc828724f639221a6c0590012370c0f482f285ff000473a413d80023aac29488fc80b30164004813d0162367c0728371192d04f60f98009015a016417980f5079a105c2ac866280c7048c29b844724b249c426d85ef000501660048d0505fe01640048dcd00c6155431d4063827a))) (q (q (ReplayFast.packedGroup 6 0x12c08b81cba5360d8a0cfc04b022e0922025c1cb0096000c07781e71af6000c0f38d810a5211843fe87f9082a1a9c12a857503ce09dc3ab819e83cf008416787968097072c08b85df023e15ec12e800300964a5c20a82f7002205cc1e88477087215ec0018455234607fc85784690f3a1384308864f04321b040f38d5d1afe351c1eb8d7883cf12b48d18455000609dc136856110820d140a784408097105417b801102e60f440f38fe30f1e1ffc0ff84e10c9e1184233804b0a824a320ffc68f087211548d190af0d7e11a426384ca83cf09dc20041cb83ce072c2248dfe8397045c0f38451000609dc0ff81a9082a160c290803108164da4023826f23460074242848703960dba0ffc00304ee1d5c9b4825503fe067e0cf8d4a83ff00847c9920d0a763c120f3c5df08a2079c26290ae83cf177c22881e70c9e4a0420a82f70af60f4421c84c10022051c42083350a22143c284859b08fa1a5c60186890c22173410283431bb1079e2ef845125020f4427084c11805070e00080051bc5067e0ef92c482b7059c5cd410b8a76042a06fc449088e3b02025c449088e3c2a01ac45b04d2011c1c4859a800700d40018c96803f06a4192823703864822001c01f006a000c0008dc1005e03d40f1401f806a000c00f804b0062316c22d843701ea000461d80de8097007c002803518b6056c0008eaf1cea455c3c787ff033e4b1c231862d0095067e00f8a330005056e62d8228803f00d417980032172000c01a82f3003e372c6e4929b08aa03d42248d051e8a11843ff878f1f76044c0ad86ff0801056e21b84bd207e13ca00fc001003e067c6a7401f81ea098c0f18015003e10543e0858b2536185c05d825526ce356473e8ec10456421a05dc455086e11047a8859b0162056c0c58183017613b20f1c41508aa10dc1fa83f30afe11e40f0c4150816185c1d4419f9d62492c73a40e98276499a001c03500063712024c44d193500d601a804900a102be05481e71d89012687980af01ea0122057c0f5000600d464f80af19463d040748ca4821714bc6794035a1e600d40f08001000a000c07a809903fe378413480010216078c0cf844703fa3b5a0cfc1fd00424afc0cf8f9283c703dc00080210a92078c20f84471c4604542298fbb02961e4478b885d2675078e07b800123321ffc3c78d931f75042e07b8021041e059c2628f17002e00cc08581e302264382107ca3301ee000401088b10a92112c7dd41ff98b600d20cfcf2d21ce067a0f0c0350006078462d80f5013203dc0008bbf0192350c0118549000210dc3258a331ace111c87590f50ffa00cc3fc8581095a49ea0fec437097e16020f0c00118b635920b8c651067d00d607a80350d2205c482d80f70002378c1218de082e3416c054800100424d7c41d81e11dca3b840b8852f1f2608ac1168e8f03ce3b220f0c3a3000236cc000831f1bc100d600180f5045e00d40f040ef8892494a057d29b08aa3ce40778235015d02ee02384790176122c00e83ef23450786124929b082a468c3e083631e824ddc06884150552039424587d10b4225fa01ac035045d00de9b287c4806b03d413180351e82115494d861722c2174c20a87c10b3a468c85c843726ee17a4068914b091611e43e883f30ad2168c2d385a1002a00dc0f08fe30f2a3e8c2fc86cf09d6489c2ae41e184c208640fe82a10792482201bc261048607fc10c822b045a0a841078e33064643ba01ac2631e82039494b80f51e82115494d861722c210548d187c1217210dc13093770bd203448a5848b08f21f441f985a7003e0a4c5ea8bd91a9a4ebc06d90f51262260c4a88037006a07843e4429384863402131c0f5049108be117905b1be508be6fa826304860a4c14e8031008e09849bb8f4103520c04117429d9e82492c71b42938486430c18f9153241e38dc3ff822d0f1e39341308fbb22d64ec2131cd7d04863d0469a42579e0e0f7a0c0c551097210dc22883df21ee239493384eb090a04ec381851b235e05840c087510d51092622884150816105421b845107be43dc1f98fed00260dd476341ff8f723f8a0fec22b045a3a120cfc22b045a3a020b9c6a505f103f62978fc08007000c07e8c9682ab3de463a40fd800603f4179412786ce403a07ec00318b603f2083cd5906ce355207ec4cd0a8a03f420a80b1020e030c28640fd882a468c23f87c10b16011c07e8dcb0892049c98f825502aa45d2093cdcb024e09545538155900a20f48b48dc8824f166c0a58aa70ffa1fe42198dc681fb049c2668545082a1f042ce859723461154023929b01ea10e41e8857b1b9611dc076846908fa300c34b815502e64c7c243834d2606044c8ed80fd0f1e1ffc7e78dcd0c9e0dc20b9c4cb250105566df91a724fa193c6e6829d102a32bc07e4127899a151420a91a302ae049c6df812d26823d7c9034127824e2aac07e4127824e34120a7c48b0aae0b6497f858c81871334061410781621334162855901ca22dc06d8d9e81fb3eec68240c38a860a4a025c3c11b99000e001804b00a3000464d404ba1e6316c0018f4101860144652853b099a4ec407e81070966012a028cca500a231da025c04b1945041e6c58243196d03f6645824318f503be22a80ef26ed030e00180c30d5632947a0844909a2098411893b5278a06a48f680fd0226090c63d832124e1) (ReplayFast.packedGroup 6 0x4a6c22a8525001603f472584b922c212145c385e681fb002c64f40378a4a000400580fd006e152465e403788b2038c028806b000609dc058800b003e4a6c5cd803702b6144424280ed022632a421b8c7322c103b60018623003d012e29d8cfb009633da05dc0ed000f1e2400180510002007c112800b04ee220423187ff100a3e2c7d8883d000e10942fa85f70d02326c08b82550176329208bc45500d64da46508441096a324205dc0030002007c1128283025645a2003c003003e0144375800700ce002c5178ca480df147c28e84c100dd014605d800b00a103f6005852f0a923302076c00b26e502fe0058ca48177105462d87c125361154005801f000609dc2f580bb055a32345c18c89252e008c02c85a1017e321c21b86170fa23fb421a847b080d02fe3e0858b003e463c29488050ffa20f43fc819f22d102ee3e0858b0016000c13b801f017632345c193690492095464391690a7602fa05dd1a308aa011c017843b1efa3c548da856521ee0d72037c4c302a9019621b848b08de202a016c94d05f62522005c02d0016316c037400b80ca00b40008d090176002c2ba40bb805a10543e08455001601940018277003e17ac07680fd017614d402c807d0b423fb43e8847b03c102ee94b83a5017503f601680ed086e10543e085970b16468c23f929b08aa019400592970006007c13b8463100a1ff47d8883d0ff202ec35982551ea2166c22080b10296062c0c18503095a12d48b084ed176211e42fe40bb882a1f042c5929b000609dc00f8bcb1b06078c30b9169002a095405d40ed805a002c03280fd005a10543e0858b0252095408b800304ee007c2f5800b01da1cd402c85ad08aa011c032929702a6145c8ec82ab02ed04a60168065025105de00f800300ca00b4005929708c6201441e87ff1f1610543e085eb04ee1cd402c85a90b5a162c22a804702ee189496e91690e1a1b3c12a81fe82ef15bc6a641538006118c3fe87f9005a1054005806504ee02c410791f903be12bc6a34117800609dc01684150f82007c2f5800b01da1cd402c85ad0b16115402380651b0635247e081df26ce083c25d8a9081db002c00f800304ee17ac32b860c805b03b45e1802c81db00b462d86e5035d00b60168001022e3d8c31a869902a500b6017802d0b0605dc076402d8016151440f8377035e0284415898f1e9e086408980030002007c23093630ffe15a47c591ad08ee191c9708ddc8017002c01684150f82162c001827726d2095462d8065003e4d9c68941298006007c9b38d4d1afa087c0ef92c3154d00b6005802d022f00bc3158128805b1514005c0650d22002c8fb802d0005002e00081e70142045c4c780330472377400180010a76002c6d941e781c603b40d7c0010c6a054e0018001035d03b621d802f0b0606a411c92d9168e07240fb81eb0d2e423c23e820308da4824021801c80df1a44032c0650006007c112802100de1e3c3ff823504ee17ac233854700b203b4324881f08c103b600091911dc50196001801f044a0084037878f0ffe08d400081e702a601942c18031046a057c07685511e26392c5d2919f26223de423482e10f5103b60a98003003e0894010806f0f1e1ffc11a80010bd6118407684671f7a149436793350a763fdc76e41538006007c112802100de1e3c3ff82350002054c0f3cfe50c69054e001801f044a0084037878f0ffe454c0a9406580ca08d400f80031f3a1e3c3ff81e7003e000c0a98a331f3a1e3c3ff825d0c5e095498f8033214909760008aa71d11054e7ce878f0ffe00042f58aa71fee03b40a98edb0cb63ba211acc5b003e000c11287891e89079e7f280f6838717948f540f381e61642032c01f0812000a011c44906ce019200fc0010046007c64d40ed80ae079a011c01f030e03b407d802281db007c0e180030046007c08f857b2712000411a8d430ada03b211ac1df0002177c2b688dd01da356c6b685711acd03b6224800104ee0f547a24023803e070c0768917004503b60018023003e000401780ed1d12077c8d2870501ed03b68a987ff101e03b208bc0a1225d03b62bd853b0c15008e08f80050006000400f8117107603b47708edb1d1e35ac2948023088903b600f80030d2200040768db2822f00140018001003e045c76d8d6b000a00043e78e8e822f000c00f8459250213143488449000200840768e0b07263a22076c449043a3d1200fc01f1946495408b801f19464a6c1b180ec829f4a448a840ed88aa4a042ef8439008e000c13b84150af60f448d180ed0f3a11a4601846f09c249d404e864f1cf608fc65382350216053a11ad04d0a1221040a385cc845f4ec40a088a4841f000c13b80b10ab24afc46641ff8a2e1dda0cfc2550d4d060635d8dba81df1154302401f803e045c0778129805e078a077c545003d012e21b8455000609dc9b483df09720e1c2a883bd030209bc27586ef0e59007e62d81170096067c68884150f82468c001801f025203bc9978f44803f10543e085970b3a468c94d8117000609dc9b48485090e095400f862f1d4a0084997920c833f177c11f819f082a0bdc2bd83d10872004412e856d0c2205cc0ff419f847e177c22884150af610e4857840b04ba0e1c30884c109f9012e62d80030096067c10780ef04ee079c85c84150eae094c6a587c11576077c2d68a60841f)) (q (ReplayFast.packedGroup 6 0xa1e0008e6084f700046f5426f80023ada136c0011d65099e0008c3e84c700046b7425d80023bb2127c0011de109260008eea848f00046b8423b80023bda11cc0011cbd08d60008cea846700045fa4229800237a2107c0011bd9080e0008dee83ff00045fb41f780022fc20f7c0011de907ae0008cee83cf000477e41e380023ad20f0c0011c8106be0008e64834f000472e419f800236520c7c0011c59061e0008e2e82ef00047064173800238aa0b5c0011c5105760008e3082b7000470f4155800238520a9c0011da5053e0008ece827b00046ed412b8002358a094c0011d99049e0008ea8822f0004625410b80023b52083c0011d2503fe0008e7681fb000474c40f7800238d2076c0011d21038e0008db481bf00046a240c380023a5a05fc001185102ee0008d50816f00045e2406f8002347464e406380023272028c0011bcd012e0008dc2807f00046d240298002342a005c6d9031d001e228840f062e1032001cdbf05fe3732000c003000e000400540238156367a003d163000d0006001800722c6000c01d82470006001c01180ab01c603dc01f800100521e642a48351110e3a2201fc03f0d22000c01180ab01ee10ec2a48003000e093c7f2404188b6059c178911a807f000c0038613004608a2014c0010046370200fd12300dd002e0038005030d001e00180230156038c005800700020f346f1400b800200a400380030846008c00f800a806f00ac90b401f807e000a005c023003e001c00180ab01ee112421b91c10ad2002c7578d690a9219aa005c003015603dc0058d431a9e087c46b401f800e000c05580e30799002e41c8db2800f00040038ddd0002002c0008029000e000c053801f089202ac07b8041006e49640ae829f1d5d01062108002807f02ac0624037800602ac07b8d4f1ab631446b4401f800211240038003014e02ac07b801f229a009409e84490006029c00180ab01ee496417982251bc1007e00380031a12003e04f883e8017378c003c003221200fc0019109001e008c003800b009601646fc81271bfd001e007800b005237cc014800f001636ac007800b005237fc0038029001e002c00f8003082e0104228840d090e3f5c07181730b3a316417586f1060e00dc2c18c5c806f112401b40078052003c00180e3000e002c688403f801e002c6d54037a29a00946dd4029a212000a011c0a70005003e00180a7007d002e00585eb0006105c0208173014e3f7c3e0858b001e037c02582c508c6016408380231d823af40318e488047000c05382c508c61ffc3c7915700ce17ac02c87350ab6201441e8f8b01c617541b3828d0c420a1c7228eb91cf236fc12a84b3243a4d5c2cd8e19043215a40d3400f8006029c005800f0892372a007c003014e002c0078dc50baa000c20b87c10b16029c7ef80410186472440287fd107a188412a8ab10592052c011865d1f92363a011cd2d0e4a346a007c003014e105c7ef80e30f7a002c02081731ab23af472482af1b7e003c11580371cf9003e00180a71fbe49646ac400b801e09dc2f58003008211547ef804b00b2002c2248447252e4a3473782250475002e00785eb04ee012c02c87350ab60e3c0018fdf08c61ffc3c78029044a22040388acf0016008c9ae8df08017002c11b82328053003c2f58277009601640018fdf005235f469a81271af1012e00184170f821ef402085ad016d00a600184170f82162c3de847f1fbe038c02081732696118c40287fd107a1fe4028821f0446012c01485d50c4209542cd86a7029637546a48725007a3492014cd831a9a358480c802880a3000c7ef934b04ee105c3e087bd0bd6010405d935d13d601642b485ad00a102ee13b8003082e3f7c9a584630ffa1fe44028fb10f821ef42f580411a76360c353825508e60a0c02c81db016f1684028c3ff0de1003e3c4800e803f05ac137859a801f000c20b845101c6001c020840d001e087c1128223003e012e20b804102e634ac697803790d200f4238401f800611440718007001e089400f8463100e4094402883d1fae162c0208d130baa188412a827b15620b240a593b102f900a601e8d28801f000c0718007001e007c31181132762059c13380b6803f14ec00f400f800611447eb858b0082118c3ff88050f1e20f400780371b4e000c02084511fae162c015841701c6118c3ff878f100a20f4007803700e22204206848702e645cc37e8df50baa27ac310856904aa3e54164842d0052383a01bd2591ffa362c1648e091b59003e00180e3000e3434001845108c6201441e87ff0f363e2c7eb858b09ee010401b8d3b0baa4d7496e861d0c424b8436883970e2e09544308ab105921f4c0a58d8b16a607bc259800f01fd00de001841708a2118c402883d0ffe203c0208fd70b16344c2ea89eb0c4215a412a91d7059211dc9588cfe803f152469a400b9a9a3a7c92c8e3c800f105c0208451081a12147eb817308763c548da85630d2643dc33c40038002002c64d8c5b000e0144035800b003e17ac0018449088e33945d48ba7009602ea001c0bf000e000c0288001003e0894005803701da14bc29d854719c2337c6738e4b0722033c983814e81db001c05f803700a2002c0018277003e17ac0238455253603f4085854700b210dc03e8657066a185c3428f5f260e4a4407640fd80a200dc076853b0226) (ReplayFast.packedGroup 6 0x30a0b4c16912862b2c2518ac082d305a44a0849d158905a624b84951291031e0fb800f02d207dc00780c70056029c05585590bae1aa40fc85bb1f9907e60fb800f08360ba417282d9275600ac8c080c7818e4b020b4c169258107de01584370c8907c6143829f053a20640c741eb876a012a0f1c03f005204540cf4127814e02ec0aa8023022a029c0aa81e30046206409341e981760eec16241dd887e345a0e4c223024a0d643ee8e5b102620c47ee4175830e11340ad41538486054a0a0c239048607ba09cc019216104c6002800e8257027c01d811d9f66003a08cc21904ba089442b826281e719bc26180f30e9a1462079c4c3267d0316152907d04b902d605581ea801f003c028402d896a07c2007c00f21e600b204ac325089a0a7a024c2f305fe090c180402d801e00b40248029014e018c053809506fe1c1a04ac02d007d0126489804901220c04226812a8093029c0244091804244e43c891350279012602481ea80d308e40f79287029d00b6016935f0052029c03180671e82083c13d8229027204f201ec11d033d00b63288094801f01440258069018a00b4007803d02624dea01ec20f00d20244062802d007e003c13d85d5005614fc01d823303ee07fc014803d02460894038832b01c61e547e28fa31f6220f436d86d1083617d42b4856b07ee11dc86f81f5083e12c411480b50592218412a81dc801f0314016800f041e0244062802d007e09ec29f85d500560464014819f044a45cc079879501c63e8c83781f8805b0314072803f06fe024413d8141047a14fc016821f01c60394062823d005a3e8401781a907de160c4ce81c90be20dec4d2402d928a251c1c9855f0ab21dc43ae876b09ee00b449f4141816205d43c5814083bb0a141c68e0281e7087c259917321be1e5423b8fa3219a15a420d91d68123031407980910ace00a2048c03f012203120ccc063027a038c885822881230dfc07285df047e024422c9281098a13040ba802f20da11f42bd91ac82eb02c41174091828215ec11f8fa1107e2d742ef82130872184437491ad18ce0db43338091158d050605883a4823f0da4417814081e7442401f812300d603941bf80b101e60e941d48140818b012c0ba811f007e00a4062831706fe09ec1da81250a7e088c12589fa82eb012c08f817509f600a20bac03f062e04941bf80fb01620f7a08fc317068a047c0258317059e01c43ca8fa3071e083a08fc31700d605241a2910901e702c407288a5010b0dfc01f406980a201a4042882b0051021604280690156018c025820f023e4c74033827b1f3a1e34079813d07224bd2079c19f07f609ec1128f9d0f2a3e8c86687931e7620f47d885d500423f4436d811f036201ac05583cd02ea057c9b4855304aa0a0c0ee80f30c4e137c30f4175823e1154023827b0baa00841128fd10daa00240ba8334823f012c10780ab023e055c13d819904aa06b62088908833308947ce87951f620a0c0aec1df01c5047e0ae811f0279057601c90a501c5047e0cf802100d626243c687f901c6077c7a1841504aa4da4114844f0a4e1a9a042c069023e0214014411f80d2186c03480ab00c6047c1cf819e823f0cac4c4879110ba038c0d68455047e4a042bd83d124ea11ac13f4069823e01a4028815d083a00a20aec20f00960c5c05582cf00c63f8c3ca8fa3071d01a60ae8051041e012c18b80ab0052409c0f4835100ae018c13d85d5027a067c01c806903310576028820f00d60dd41958e73062e01cc3ca8fa304f64b84025411f823e0574384802882bb0574071805101560c9c03143a988b21362193c31723c21e4442e81ad8096423409e415d81c6177c22a9281064e01440358375062e47843c98f3b095a10e41e883a908ee13740d686d9047641340ae432780a2115494083170bbe47843c98f3b064e080c1d4c43907a2193c1d443efa00e160c97d41f983f23f521f3c8c506fa24121efc31702920ed446187871149046608c819e848b0c5c122822301fd0a4e1f086611401002e1378287062e0ed412e800b05250d661da86dd06b1035e18b866107c2093c06b4105820a40a21ebc4830279093e36b86dd049d0f563329358879b3cdc10143c9815632821e0c7ed0f1e0efe8ab8426876712fc21a43a988d6300c2c2847c8497203c36e824b15490e962ac88b7074714cc29f82488733152c44243978a66152c11d4393928a252c2af8767128d0b3685982cd0d2e46b21c8c4b3033d0e3e970827a812f0dcc04b41f187ce07c21a5c34b093505c63fb8170807b3d9c01e4241a756222a07dc0fb048102be41480ae801309dc00440e189ee03821c5c8db0a99095e25c825687131afc38043879f3a09ea086c4c9021908b6116807286ff036c031437783be03da000c00107310d3e000834e86eb00041d9411b8002046a195c001065509ae000826a86e30004942436f8002291a1b3c0010edd0d8e000938e86bb000481b43518002488a1a6c00125450d16000929e86870004622433f80022e72192c0011df10c860008c0e863f000463443178002374218ac00117810c060008d7485ff00046b942fd8002398a17dc00117e50be60008c1a85ef000460f42f3800234ca178c0011a410b160008d76855f000463642ab80023182154c00118410a960008e94853f0004768429d80023bca149c0011df5)))) (q (q (q (ReplayFast.packedGroup 6 0x4c1c00b931f041a458205ec00f017a0cc2063c07308b2057c001800f1fb64d7c05d90ed1abe094c18b84b902c2154c80b804f26220f643ad875f0bfe2adc88684870196064c0ac829b108642d419c40bd869e0ccc0c6875109d20a6a05dc15f0006003c027807302761bdc1e98b5103423a0c2f08385070208142cd40ab912a32c2039c04f00e6057c2a9931108b200c400f90171e261c7c055862b04ad02ae23480cf1ef20b8402181aa80e7000c00784372259013e2a9815f2282007e0078003a61a1ec4021804702be116496988db009e000c2a9801e8007031c13892330f62006432c804f2006057c42f83190086011c0088017221e116405584c521960ca47d781950a3611fc11b800506ea0c5c031821911b64b4c7bc926507d606dc81082b70052008403987950f1a1f743f5835b0006093c14f8057201902ae3d880190cb2013c11b8271000a057c42f8043008e00448878459038e07cc42185a10b560fd4932842b1ef2148a027d003018e09c403180050f62006432c821902be217c2f28043008e00cc88782530f760dac1b480ef098212340668029007a008403980ab01761e4406a885d01ce02f402740ef818e09c40af85e5221e00143d880190cb2094c3dd900300c6011c0198845017602ac06a853d01cf00f401480210722366a06ac0050daa09ea066c5532241031e7258551088612e43d88043008e057c21b848d1ef21994074885909d503063438700807b00a401e8050803f1c8400f40bb82160b1407e90991b9902ae131826d214a03b2051c945128612644a44097899a116c00740938792029c11a407b86ee0782030c05b065e03ea02dc02f062e09447da8130806f11640e240278d1e0e22011c01d009a01ec072832f23c60a640f5801d009a036c197891512b604941b7833b00a202044b380ef040a0b240cc4009865e134c2f5809f01ca028c122803f00c60bec0ff804b01b6077c1da802300ee009c1f082d50e6a24ac4888355024a24e402887690fca0022013c1ff05f60cbc269891512b604941aa805112f2138c3f280c712e9008e4948299127d00760318037003a009c0fe802701560014011847700a209ec11281f525d608a2013c0ab03fe009c002802308ee01440cf827b0a7e12cc1129176804f00148b193ab0046381c0b7806b03c6009c038878d0ff2067c09e8629045100760318023001e11ec23c843700b6018400e831703fe388425f83230582101c08780930765016e03180a70096018c01b93ab02de01ac0f1800f004607fc0cf805b082e025c09e405b82de01ac0f1800f10d615a402d910904f50186030801d062e003c09a811300c6008c9d5841703fe04f40cf809790321f94114406180c600dc0899109001e21ac2b480a704f6012c02dc22500e21e547d190cd041d00de031801d062e016c00780370051016e03186130051009e03581f1044a049a00ec01d00c5009694d8116803b007413980e2803b0074031816f004a15640078005014e06c41978613073a02ec129814907462752012c00f02de009c2af872100b600943b3883680b71c843b88836804f003c01d92af02de0014015845b014e008c197802707c20f74818872106060c2c0f2806100b64b2c1b383e907da027c07991a9028a2a148af8588804f003c0028023065e48a4012c16f000a029c01181b1065e134c01281490176094c1a54025a1f6030200ec16f00c6008c053802503ba009c04f843f09d2020c04b87d9065e06c401184d302de007414740c78a6608a200ec03b003a08149d1401d819a082400e40258362029c19780252212094a012c023014e02ec0148121004a031c13d822d086e1e547d184a7219a07fc120820e818f001421e93890bbe012c012812100e61e4c18d83b5024208a42998c13254a067c0a584bf0766085422a8579027a219424184f909ca274a060c14326f502ee1978227043602ea059c93d22be24fa055c0a70095008e05380ab007600ac0fb8023018202cc04f937b235a10ec4c79095240206e400e8101028502ce060845b0046422c0fb802b014e02ac01d80e70ad20fdc20b8179257640440d48271258203fc975831703ae086400e814b06ba0cb442180b3019e0a2c063852501aa0ed413782d10175039e0608023211607dc01580e701ff098c053826d0156046401d8179257606a413892c125d6075c1ae801d029605ac18c807101663dea073c0c10046422c01580a7015600ec0bc92bb202206a413892c125d60c5c0eb835d043200740a583190166031c07380bb05fe14fc0e440e780e22c9c3ca815501ce063a06ac0c702fa1e943c7879b00e2084a063c2f3164e362a060c1f7001d008e0fb812b0446031c0fb93ab0056029c055910908360fcc1fb8429085a15a401180f701fe0a9406f8123044a01c43ca87931f460c6c06a81f88047008c007841b014e02ac9d5802b016e0eac1799109007609c49608c5b21a209d41198c5903d2124403081d90abe030427782ea8047106c88493ab0056029c01d8025045e099c0118123226e1e4c18d800f04e24b04868814b04ea08cc62c8dcd00c214f486d422fa18e08743ca87931f460c6c00780d58ad2029c055803b04e24b0496990d102960eb462c806101aa08cc11781af20a60a1a119c721079508be0919106844707dc0284213a38a0bc20fcc2a5219a) (ReplayFast.packedGroup 6 0x1efa057c007244102a60038f8c814f001c0eb4095800e02c2025c0070095024600386568117001c1f04081800e0f8a033c00704a5014e0038200807341fc4bd40358062206a016c00705ae0b8c1f14025917622dc24c88b4803f310404e400d8b1a00343a1873d0e922d02006c00d0e821d1c5c0400d967a1ce459f4007a0b600b40038003003e07bc00782ab001a05cc054827701ea032c13d80a700c609847a080af029e041c01c802504620c5c9d487950f223e8c42e828d04760f6c2aa865500a60a9a012c02d000e000c15580af020e098400f81ef001a05cc05480cb04f6009418b93a90f2a3e8c146823b07b64f0a012c27b019600b40038003055602bc083822b04c2007c00780a9079e02549cd813b26ea17042e1823b07062af43218ab2803f031c003c067000e007c31a400780ce009401680cb04f601ac01a80810282022c130800f008e029c03180db019609ec010811500da1e4c18d806b048609dc07a859b029605ec2a581e7082a001a040c067005a316c0a78081146604a2040c0cb014e0244031403584f6032c035824300ce00b40068173030e00d40ad406784ee03d413d80cb001a029c03183fb00ce0c846c5808120e6427c0b580c902ed019e1fd80c11226032c13d80c1077e09ec06580c1005a08e448c81af0f263cec79b8a33034d00b6053806300ce00e401680d9019e032c13d80bf1e360f04489402d805a019e06c813c805b031c06780cb04f6019c0538063005a175410740d99e82007e62d80cb00d6007a067c00d033d031e054838a8183029c03180cb0042045487240bf819604540538063004212d4832814d01f1014e05480a700c6032c010805281330dc412484b502d5025613080a90b9d022e04a8912810300340ba405383b607ec0f680531f4e0692034c7330d8a0a8a024c7931e7609ec10182291a620142006c27701ea003404c800f072a003606780810116194448980a700c6003403490f300920252045c0cf010202fc489808b014e018c006855d00d243cc07080c1009327cc02440bf8116031c0f34081810202f620a91a2810302fc045800d010219441488163091641fc332866f017a0b0c381408184c2020205ec08b001a15740754081801a3d7c045855d08aa033c04080bf04ee03d405e859b091641fc0b28f0d01ba167434e80e901b203ae21b937c81d302fc22a80cf010205c206cc66f0cca022c38180d91c01037620a87c081b319bc33287031f360f1a067c1fd017d033644280cd0e8e1d0c59b40cd96721d245bd40bf801a003c05f864b106e022c7b4838b052a0ec2063c44d02150306489808b0216038404a40bf811614e42ad827701ea029c007845b04d2192c49380bd017e03048b389928183022c007800504d2192c05f80c1014e156c29c827701ea249c22d80bd215a031c30a806301b6036417c82f7034e06bc14386d515c22cc412c81cd03a22a642d88b688183116c06086bd01dd031e03182ed01ba03ac4ba82ef12bd02fe13b80f5001e192c134892708b602f4002808b0a72156c0538063017e06bc06d864b014e124a05fc8850b0e0f548ad86bd09164684380868f0d51022e13b80f5001a02fc063800f0ab2116c00282690c9a249c05e80cd019e03cc07d83c518861c8c786808b05421abc074877d091e2a145b58b5b092a2d5207dc1ed008a0762079c45b0e3a03be2f1863c81d3116c42885990d5e17240da877c819f031c873800e819b0e8c0d38527047102560a98094819743cc01440c783fa02fc87984bf0ca6007a05fc0a902ae0f6c7a4800f025e15540d140bd85b20b940b1816c811731940b64081804a113415740438db21b546eb4041893e22ea019c079001a000c0b388c0801b13140b384590006029c031800d017a005c0088033008e010c9dc8113001e09a40028f6b0082026c23f848d1ef2022c32580bf0a161c841ea8ced1e7e0a542c585af010102fe31e8639085a16941fc408b801a02f40218047000613140078041091a11640b3826901363de423f8f6b000a005c9dc81130066006400880a700c6192c1f983f7085a43448e587190772162c2d183d504220a54040c081004201b43c687910fd6217404584050c69022e1cc8c850215020617983990589007e01f827b0486083a006c00d04c20b22006c0a700c6116426281671f720ad40018017002200640198047008a010c04093b90222044c09a80bf011610dc0a8800d0b02244c06d93890fca097c10583f907e6100c2da8ec7054211d41d783c5003e14940bf80490f4e008486a40bf82ce11647f740bd859209a400740bb88b6070a039c65906d642c2027c68d07f1007e1ab82bc800701cc027800308b2007c25c85511c96458421b86c50e5a0b947028011008e12347bc83f909d603a42bd835680e7000c1de800e809f013c07a9003067e01cc05f81df05660ac405d842d0876085c99b83148177000c05d8151001d02ee05d804f0cee0b842a9815f1f3e081c2cd848c8177013c07a80730176232c05f821f038102ee027807320060b4c16f80f504ee080403e833f017e077c531404f80e6057c2a9931100061164027800f09723f6c0b0935f017643b41298d5f017a0c2406384d30535031e0658307156d02f6063807308b2057c001800f1fb64d7c05d90ed1abe094c18b84b902c2154c80b80bd1086)) (q (ReplayFast.packedGroup 6 0x4089821900961cd4030807f047a47fc18b866101220edc0058003204e026402080431146228459c8197015e2db45cd852b00ae0a7497881ee80830004028400b8002018439a800a8077000401d811c806f20fc01c8037118900e600084ce806f000400180d0806723a41f3874711f900ae484803c804b000413186d505fd008e16d82e70101005600a86030e8e1d045bf40158c062cec39c8b38801317647b4885e800300cc01580150096018c0428009009a00044548029044a09ea000c033009600ac0318085001201340118037006210dc11b81a9027e000445c90b9225a41f406984e50b7e009201bc02b002a1334033832f06fa0dcc1b48379117a22bc45688ab0d061ae4177831d0faa1f5c7ba885b05721b7c0ef8745114e22e42e088ba804700cc0158009010a008c02a87850f1e00a4025802b002a0e1a011c033007e00ac019800900c6021402688a50046078c4198029045227cc85c813c804705740254009805600cc0428063009600bc90b8699059a00e401b800902ba0102004c033002a00dc7a780390d3200bc90b831700460a1c07b8009236a16f48d64041862e005421b892b12220d1c1aa833b125e24e4496808b052e082c39a815100b100e60178437010e00de1568033002a00bc90b869901ae0c5c0158063009600dc23f8085007e0ed402380cb0116123c7bc854f01520a6c03b8041116d00de34c8033086e00ac031803702a20054017921701ae0c5c025802b010a00fc1da80470072036c0454039807202443b68771004a01dc0514047927e01dc05f803e80730c5c02580590e6a0edc0458976806f00cc0158063006e00bc03b82070862026c0158085242e0c5c3d0803908f2139402380bf004a0c3c0644047983a0aa4203403980ee46d48d685b5117100de019802b002a02142f4802f242e1a6406b82cd062e10dc0318083016646d48d685b902d100ce01b90b9006500de7b180150056012c001827b005208a409b813c8067000c0198f630056012c014822901c63e740ef8f430f1a09543f59247027a011c22a80bd000602748ec908500c900ce00a827a805700ac21b803b1f8e0074052806f00060054266804b0216024c1f983f520fa017c02e84790ae603ec2db82cb1e1e1f0401b831f018a0a7c17f8101043a120c019403782161f0400e907d009601bc01b8225043e037a01bc01d000611e4787810b20fa024c052803b1f660f5c019c015003a000c02c8093016a1c44298873500de2d6c5648b61039e138c0cd8067074e0e0200ac03300c200dc0318015010a013432793890aba22dc1cb82390a6206ba01bc03300c200a400a800500fa000c025864f041e08a410181cb027a491c241825b0fda1fcc05584250f1e20f47f182791cad00ce21e802b0af6042c1fa401590f2005421e857b24f9005600a86f32712080c0708228802b1bcc10180372712138c379855d0af61bcc373843d07f2004c00a8033260e0c148828f2a806f4e2437c86f305ea0014271803307a21d8c79582d90452083c247810680674e24019843d006e15ec01583f4806f00cc01b857b0ba100de019843d215215ec1f8927d0b8e138c0ea805305b20c4401c40338066018401b80690006042c03080050af610542e481db005208a409e820f090602aa034c01d019e022c02688e8806f018401b855500d200740318085117101a6026801d803a00fa01bc6f3000a10f40c88773006e4e2403440378de610c427040338b4a1bb400280c30b6610f420a859f00660b8c39680370e6100ce18b8061000a012c3518f110b3e0b7c06382031ea6161c37386f909ce19e413e8033069a046c05c930680670c5c02583b7060200cc9538246818716942ed90930406165421e85db02a21694849866d0e5616cc33985970c120184086810f062e012c1db810b0912030c11480e109c6066c10781078e222d644d3849716c1030e025858709c62d1c1f281df01864a9c083410f8116033c11c82fd254e06ba086c16f003a022c026857d0405001e95d800681f716cc2d383f481cb0b4c16e8080817f012c1da88ae815f06140574095809a02fa019c003017e0254000c1670066000c22c8317001e02140268063013620bc9c48205000222a204ac003017e000c02582f3062e0d0c042804d027e0ed404a40a98006022c18780a9019203ea05fc01d05e502560018459114a02fc461404d809a0252031c04d01c9014e026805280bb0174031405f80be018a085c41b00c500ae0158062814b0294031409f813e018a01dc03b00c502ce19780b28017033c00540d1823e0522032c0d100c9007e217801e8203116c25540ff899a0d8a053c271014d035e06b804a81fb055c0d640db800a036a000c0010095015e02b804a81f7116480a40f988b6190207ac45b0c6d017601d805c80bf00ec02f40f388b647d2049c003012503be0ab810c81d7000c3d640dd8cb20d7c85840b380ee04cc274894b12760cf41a480b2808322d47bc91b5235a22cc2dc8040810b013404240bf836602fa06bc0dd0301002e06b800a800f001c126407b800e01ea011c007004503a6003829281bb001c12240b5800e02d206dc007079503660038f728017001c00540d7800e035a02cc00700b1033e003826a8197001c3ba40c9800e0aea063c00709a9030600384a0817f001c81840b1800e) (ReplayFast.packedGroup 5 0x12c1db800903b61f6c5ff401f8002002c0508003048e14ac131401b8002002c0258317076e02841ba800913f22cc419b834103760a042ee40098002002c39a80090036000c05280a1001e155c7d5801f001a3da4021815710bd005e0ab8003025a005a021c001001e014406a80e6802f03bc00b401f8002002c00d81930312003c028801f0002002c00d800f000a000c39a8fab0aae02841ba80431425005e7b4872b0e5e042400b8274807700040898faf0079006e00e803b003600240428063127224dc3a2892e8077000439a855f00360004005804b009a003c03181df178601ec07683bb04c9007e3d5801901b9006e000801b003a1cd4045800b008e01347d0836110be003a00ec01d0015006e005801b003b027c033401b80021cd42af873501b20c341818009003a0214005808d003e265c4a9895f132a03c439b89451332006c4c9401f8016023400f89a912ae1cf44d289ad0036252c13c804a803f002c39c8743134625544d58965003603c44a4401d8e6a03641868009010a24e44998743126d0026005873500ca00240c4803a801300040058065011a012c00480a10316060c0ab803d04fa16fc50389f50e8e2812004c00b00ca023c39a801d00ce10ec0048058803b002c032808d011200d400e804d087616042f28513003e16a407c40658e6a01640328f6910be00d2033c00b009a0172032c0590002000c00780650e5210ec2c088db06a601d4356863080cb09c4058405f80021cd40a1804301d1017600580a50039016601a8057906e16a4079402b8002028401540558e6a02445078a1f0e722882023c00b0e6a013411e808a80770c3c06c4037835208dc904400980121b02005c0010016003c32c80191f6500d6000800e8017002c7a780550016231410c803b00aa00d45ff879306361e3478f87950fba011c020804b0e6a024422d8fb304e200dc00c809b0632052c8f38fe706ca0c5c075835f06d602ec7b485a9058d00d60008055008e002c0258735016e0c540128057062e198403383b7143e06a40748a0101221a542c1803480af011c012805500161cd402b803706d6231a02bc091118901560148001007a0dd40208047007608647f1827b0f2a1b547d192dd041e0c8c01b40478002011c11f8374808f08fc020800b062e1b6446386011189002e000800b00a100ce0008130801700cc0058113009608fc18b83b7008e09540568028808f00040058033047e05240a38157012e026a019c001001600cc22d8047028e05240ab8826808f00cc1b4803782723eca019c73502260244023804306e600dc01940478e6a024408983e700021cd404881bc8017))) (q (q (ReplayFast.packedGroup 4 0x284019800d03260674004902d06ea0e6c1d080a700a9004639a800d004600b4045800906160304072801d006e014a006c00102621cd400a804b003e0eec0068009002202442d6803f01e6000400580a50042000c03587350049004639a801500d6012c00f83bb0012002c01483130b7617142d8803f0006029401c852107ee0fc40298013002210a4215842d03a6421401d91550036476402a403980120c4c39a86b0804b005c01e804900d900560048735004a17142e180150199009600480250b7616dc014c0430199009678a8028803f00240ed800b0072170c2db8f15008601040128095003e2cc2020c04104f5010e39a801480830104025822505121ecc3c780711fc6029407f40398e6a00540008b39165a00e436a805080730004025825d057e14ac14e8003050d0056000855f0006155a006c001001a012c18b83b7002a0dd40a38a010db2014200ac00100960c5c1db800b0e6a02840308367028603a402f86d704b9003600a8039001900560068001000645f2006c001001a0054005801d009a01e4007400d800200540048735001a3da403383170a720cdc017843b037e424200dc2e303a64554398400d801a002200ac0090e6a000c00d8f69001b00342e080148037000400580a106ea0c5c025801b003e088400f800b014a) (ReplayFast.packedGroup 3 0x9c400c851701fa02748ec9085007a040c02b8674800b00040038735000a0f5422d806716ba10ec08240038002000c22c800700161cd4026805b087600bc1c48027009d001e0058735001200341858011000602940c4819d032600cc009800700a601140e9809d1e2e10bc977802b00a9001e00080110016028400680130326067400380150b9a4c7401e40158002004400680130786002c0c9819d03120284001800906161cd435092ef2782005c22d8671007a05b43198a1c800f1cd40088003001602840198583001200c4009800d0b8a17042d883f5085a00549778017000d005607a80348027000439a80110016)) (q (ReplayFast.packedGroup 1 0xe0018202800f000c10180012326003a002c0db001d000e0008003000e1cd40198660800700d402e832f0006000400580050142116c003873500e6) (ReplayFast.packedGroup 0 0x400180070009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27815 : (runProg 6 (evenMask 217) (s27815,get4 s27815 0) p27815).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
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
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h56 h71 h74 h85 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27815 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1036,Z5146,Z1036,Z1036⟩,⟨(R Z1787 u36 36),(R (R Z6226 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2794,(R (R Z7292 u10 10) u74 74),Z2794,Z2794⟩⟩,⟨⟨(R Z295 u69 69),Z4269,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1223 u56 56),Z5361,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u44 Z2172 44),Z6720,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 Z2951 57),Z7516,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z645,(R Z4896 u8 8),Z645,Z645⟩,⟨(R u27 Z1404 27),(R Z5628 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2403,(R (R Z6902 u10 10) u74 74),Z2403,Z2403⟩,⟨Z3205,Z7835,Z3205,Z3205⟩⟩,⟨⟨Z804,(R Z5018 u36 36),Z804,Z804⟩,⟨Z1549,Z5872,Z1549,Z1549⟩,⟨(R u116 Z2582 116),Z7028,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1109,(R Z5189 u56 56),Z1109,Z1109⟩,⟨(R u37 Z1880 37),(R Z6320 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2829 u56 56),Z7364,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u71 Z381 71),(R Z4713 u56 56),(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1249,Z5416,Z1249,Z1249⟩,⟨(R u44 Z2236 44),(R (R Z6759 u10 10) u74 74),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7558,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z685,Z4924,Z685,Z685⟩,⟨(R u85 Z1475 85),Z5699,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2433,(R Z6924 u104 104),Z2433,Z2433⟩,Z3245⟩,⟨⟨Z826,Z5049,Z826,Z826⟩,⟨(R u91 Z1586 91),Z6006,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2674 116),(R (R Z7191 u10 10) u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1131 85),Z5245,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1941 101),Z6498,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2858,(R Z7426 u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u27 Z524 27),(R Z4756 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1346,Z5473,Z1346,Z1346⟩,⟨(R u101 Z2313 101),Z6788,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3137 121),Z7680,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4957,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1509,Z5752,Z1509,Z1509⟩,⟨Z2449,Z6948,Z2449,Z2449⟩,Z3274⟩,⟨⟨Z930,Z5077,Z930,Z930⟩,⟨Z1632,(R Z6070 u104 104),Z1632,Z1632⟩,⟨(R u116 Z2691 116),(R (R Z7229 u10 10) u74 74),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3568⟩⟩,⟨⟨⟨Z191,Z3882,Z191,Z191⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z5317 u36 36),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z6612 u104 104),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2931 121),(R Z7465 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z608,(R Z4838 u8 8),Z608,Z608⟩,⟨(R u91 Z1385 91),Z5570,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2365,Z6851,Z2365,Z2365⟩,⟨Z3186,Z7789,Z3186,Z3186⟩⟩,⟨⟨Z760,Z4985,Z760,Z760⟩,⟨Z1529,(R Z5834 u56 56),Z1529,Z1529⟩,⟨(R u57 Z2490 57),Z6990,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3301⟩,⟨⟨Z1003,(R Z5117 u36 36),Z1003,Z1003⟩,⟨Z1656,(R (R Z6174 u10 10) u74 74),Z1656,Z1656⟩,⟨(R u101 Z2738 101),(R (R Z7262 u10 10) u74 74),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3727,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1073 85),(R Z5156 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1811,Z6251,Z1811,Z1811⟩,⟨Z2800,Z7301,Z2800,Z2800⟩⟩,⟨⟨(R u71 Z331 71),Z4305,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5366,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2217 u108 108),Z6726,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2975 121),Z7533,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4901 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),(R Z5647 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2409,(R (R Z6908 u10 10) u74 74),Z2409,Z2409⟩,⟨Z3209,Z7846,Z3209,Z3209⟩⟩,⟨⟨Z811,Z5026,Z811,Z811⟩,⟨(R u27 Z1558 27),(R (R Z5964 u10 10) u74 74),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2587 98),Z7035,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1113,Z5201,Z1113,Z1113⟩,⟨(R u101 Z1889 101),(R Z6370 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2834,(R Z7371 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z387 71),(R Z4736 u8 8),(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1253,(R Z5439 u56 56),Z1253,Z1253⟩,⟨(R u44 Z2246 44),Z6764,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3074 u52 52),(R Z7652 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z694 u10 10),Z4937,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1487 85),(R Z5716 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2437,Z6930,Z2437,Z2437⟩,Z3257⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5054,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1596 91),Z6024,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2678 116),(R (R Z7197 u10 10) u74 74),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1136,Z5292,Z1136,Z1136⟩,⟨(R u37 Z1961 37),(R Z6570 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u116 Z2890 116),Z7432,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4780 u8 8) u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1356 u74 74),(R Z5484 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2322 101),Z6795,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3144 121),Z7703,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4963,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1513,(R (R Z5770 u36 36) u56 56),Z1513,Z1513⟩,⟨(R u44 Z2453 44),Z6954,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3283⟩,⟨⟨Z934,Z5085,Z934,Z934⟩,⟨Z1643,Z6080,Z1643,Z1643⟩,⟨(R u116 Z2695 116),(R (R Z7235 u10 10) u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3575⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3890,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u71 Z1184 71),Z5337,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u121 Z2093 121),(R Z6620 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),Z7476,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4855 u8 8) u56 56),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1392 91),Z5587,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,(R Z6857 u104 104),Z2374,Z2374⟩,⟨Z3193,Z7796,Z3193,Z3193⟩⟩,⟨⟨(R u71 Z768 71),Z4994,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1534,Z5845,Z1534,Z1534⟩,⟨Z2541,Z7006,Z2541,Z2541⟩,Z3305⟩,⟨⟨Z1018,(R Z5123 u56 56),Z1018,Z1018⟩,⟨(R u98 Z1749 98),(R (R Z6188 u10 10) u74 74),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5175,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1815 u97 97),Z6282,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2804,Z7317,Z2804,Z2804⟩⟩,⟨⟨(R u71 Z336 71),Z4363,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1237,(R Z5375 u36 36),Z1237,Z1237⟩,⟨Z2222,(R (R Z6748 u10 10) u74 74),Z2222,Z2222⟩,⟨(R u121 Z2979 121),(R Z7540 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4905,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),(R Z5665 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,(R (R Z6914 u10 10) u74 74),Z2421,Z2421⟩,Z3219⟩,⟨⟨Z816,Z5037,Z816,Z816⟩,⟨(R u27 Z1565 27),Z5974,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2618 u52 52),(R (R Z7177 u10 10) u74 74),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3375⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3814,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1123 85),Z5215,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1896 101),Z6382,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2840,(R Z7376 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z4741 u8 8) u36 36),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5452,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2281 37),(R Z6771 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R Z3101 u108 108),Z7658,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z705,(R Z4942 u36 36),Z705,Z705⟩,⟨Z1501,Z5736,Z1501,Z1501⟩,⟨(R u44 Z2441 44),Z6937,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3262⟩,⟨⟨Z883,Z5061,Z883,Z883⟩,⟨Z1608,Z6038,Z1608,Z1608⟩,⟨(R u116 Z2682 116),(R (R Z7204 u10 10) u74 74),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3543⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3866,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1141,Z5300,Z1141,Z1141⟩,⟨(R u101 Z1995 101),Z6590,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u116 Z2898 116),(R Z7453 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4801 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1377 27),Z5491,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2339,Z6803,Z2339,Z2339⟩,⟨Z3166,(R Z7773 u104 104),Z3166,Z3166⟩⟩,⟨⟨Z747,(R Z4969 u36 36),Z747,Z747⟩,⟨Z1517,Z5789,Z1517,Z1517⟩,⟨Z2465,(R Z6974 u104 104),Z2465,Z2465⟩,Z3291⟩,⟨⟨(R u27 Z954 27),Z5091,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1647,Z6090,Z1647,Z1647⟩,⟨(R u116 Z2699 116),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4035 u8 8) u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z5345,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u121 Z2106 121),(R Z6626 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),Z7482,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z621,(R (R Z4860 u8 8) u36 36),Z621,Z621⟩,⟨(R u27 Z1396 27),Z5595,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2379,(R Z6862 u104 104),Z2379,Z2379⟩,⟨Z3197,(R Z7807 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z778,Z4999,Z778,Z778⟩,⟨Z1539,Z5850,Z1539,Z1539⟩,⟨(R u116 Z2568 116),(R Z7011 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3310⟩,⟨⟨Z1026,(R Z5134 u56 56),Z1026,Z1026⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2771,(R (R Z7278 u10 10) u74 74),Z2771,Z2771⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,Z5184,Z1095,Z1095⟩,⟨(R u116 Z1854 116),Z6314,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2821,Z7338,Z2821,Z2821⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4621,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1244,Z5401,Z1244,Z1244⟩,⟨(R u44 Z2229 44),(R (R Z6753 u10 10) u74 74),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7545 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z675,Z4916,Z675,Z675⟩,⟨Z1447,Z5688,Z1447,Z1447⟩,⟨Z2429,Z6918,Z2429,Z2429⟩,Z3235⟩,⟨⟨Z820,Z5041,Z820,Z820⟩,⟨(R u27 Z1572 27),Z5994,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2626 116),(R (R Z7183 u10 10) u74 74),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3820,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1127 85),Z5235,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 (R u98 Z1937 98) 101),Z6458,(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,⟨Z2854,Z7406,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4747 u8 8) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1329,Z5462,Z1329,Z1329⟩,⟨(R u101 Z2304 101),Z6779,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3112 57),Z7673,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z712,Z4950,Z712,Z712⟩,⟨Z1505,(R Z5748 u56 56),Z1505,Z1505⟩,⟨Z2445,Z6943,Z2445,Z2445⟩,Z3267⟩,⟨⟨Z916,Z5070,Z916,Z916⟩,⟨Z1622,Z6048,Z1622,Z1622⟩,⟨(R u116 Z2687 116),(R (R Z7210 u10 10) u74 74),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3550⟩⟩,⟨⟨⟨Z175,Z3875,Z175,Z175⟩,⟨(R Z1173 u7 7),Z5310,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6605 u104 104),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨(R u57 Z2914 57),Z7459,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4826 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1381 91),Z5525,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2351 u38 38),Z6826,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3174,Z7784,Z3174,Z3174⟩⟩,⟨⟨Z754,Z4979,Z754,Z754⟩,⟨Z1524,(R Z5813 u56 56),Z1524,Z1524⟩,⟨(R (R Z2483 u104 104) u108 108),Z6980,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3295⟩,⟨⟨Z985,Z5100,Z985,Z985⟩,⟨Z1651,Z6095,Z1651,Z1651⟩,⟨(R u101 Z2729 101),(R (R Z7247 u10 10) u74 74),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3598⟩⟩,⟨⟨⟨Z288,Z4183,Z288,Z288⟩,⟨Z1202,Z5351,Z1202,Z1202⟩,⟨(R u98 Z2148 98),Z6715,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2945 121),Z7507,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z640,(R (R Z4879 u8 8) u56 56),Z640,Z640⟩,⟨(R u27 Z1400 27),Z5606,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,Z6875,Z2388,Z2388⟩,⟨Z3201,(R Z7815 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z798 u8 8),Z5010,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1543,Z5866,Z1543,Z1543⟩,⟨(R u116 Z2578 116),Z7022,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3314⟩,⟨⟨(R u116 Z1031 116),Z5141,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u98 (R Z1763 u97 97) 98),(R (R Z6210 u10 10) u74 74),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R Z2778 u38 38),(R (R Z7284 u10 10) u74 74),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 Z1069 85),Z5147,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1788 u36 36),(R (R Z6228 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2795,Z7296,Z2795,Z2795⟩⟩,⟨⟨(R Z296 u69 69),Z4271,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5362,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2175 44),Z6722,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2953 57),Z7519,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z648,(R (R Z4898 u8 8) u56 56),Z648,Z648⟩,⟨(R u91 Z1421 91),(R Z5634 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2404,(R (R Z6903 u10 10) u74 74),Z2404,Z2404⟩,⟨Z3206,Z7836,Z3206,Z3206⟩⟩,⟨⟨Z805,(R Z5020 u36 36),Z805,Z805⟩,⟨Z1550,Z5954,Z1550,Z1550⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7029,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,Z5190,Z1110,Z1110⟩,⟨(R u37 Z1881 37),Z6330,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2830 u56 56),Z7365,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u71 Z382 71),(R Z4715 u56 56),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1250,Z5417,Z1250,Z1250⟩,⟨(R u44 Z2239 44),(R (R Z6761 u10 10) u74 74),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7559,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z686,Z4931,Z686,Z686⟩,⟨(R u85 Z1481 85),(R Z5709 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2434,Z6926,Z2434,Z2434⟩,Z3246⟩,⟨⟨Z827,(R Z5051 u56 56),Z827,Z827⟩,⟨(R u91 Z1590 91),Z6012,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2675 116),(R (R Z7193 u10 10) u74 74),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3465⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1132,Z5252,Z1132,Z1132⟩,⟨Z1958,Z6510,Z1958,Z1958⟩,⟨(R u116 Z2886 116),Z7428,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4757 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1348,Z5474,Z1348,Z1348⟩,⟨(R u101 Z2316 101),Z6790,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3138 121),Z7699,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4958,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1510,(R Z5761 u36 36),Z1510,Z1510⟩,⟨Z2450,Z6950,Z2450,Z2450⟩,Z3276⟩,⟨⟨Z931,Z5081,Z931,Z931⟩,⟨Z1635,(R Z6071 u104 104),Z1635,Z1635⟩,⟨(R u116 Z2692 116),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3569⟩⟩,⟨⟨⟨Z192,Z3883,Z192,Z192⟩,⟨(R u85 Z1178 85),(R Z5323 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6617 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2932 121),(R Z7466 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4845 u8 8) u56 56),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1387 91),Z5572,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,Z6853,Z2367,Z2367⟩,⟨Z3187,Z7790,Z3187,Z3187⟩⟩,⟨⟨(R u71 Z761 71),Z4986,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1530,(R Z5839 u56 56),Z1530,Z1530⟩,⟨(R u121 Z2516 121),(R Z7001 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3302⟩,⟨⟨Z1006,Z5119,Z1006,Z1006⟩,⟨Z1657,(R (R Z6178 u10 10) u74 74),Z1657,Z1657⟩,⟨(R u101 Z2740 101),(R (R Z7263 u10 10) u74 74),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1077 85),Z5170,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1812 u97 97),Z6258,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2801,Z7311,Z2801,Z2801⟩⟩,⟨⟨(R u71 Z332 71),Z4307,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1230,Z5370,Z1230,Z1230⟩,⟨(R Z2219 u108 108),Z6728,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2976 121),Z7534,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4902 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),(R Z5649 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2414,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2414,Z2414⟩,⟨Z3210,Z7848,Z3210,Z3210⟩⟩,⟨⟨Z812,Z5029,Z812,Z812⟩,⟨(R u27 Z1559 27),Z5966,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,(R (R Z7173 u10 10) u74 74),Z2594,Z2594⟩,Z3359⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3792,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1114,Z5205,Z1114,Z1114⟩,⟨(R u101 Z1891 101),Z6377,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2836,(R Z7372 u104 104),Z2836,Z2836⟩⟩,⟨⟨Z390,(R Z4738 u8 8),Z390,Z390⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5441,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6765,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u116 Z3089 116),Z7654,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z699,Z4939,Z699,Z699⟩,⟨(R u85 Z1493 85),Z5730,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2438,Z6932,Z2438,Z2438⟩,Z3258⟩,⟨⟨(R u65 Z866 65),Z5055,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),Z6026,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2679 116),(R (R Z7199 u10 10) u74 74),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,Z5293,Z1138,Z1138⟩,⟨(R u37 Z1969 37),(R Z6572 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u116 Z2892 116),Z7435,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4788 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1357 u74 74),Z5485,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2325,Z6797,Z2325,Z2325⟩,⟨(R u121 Z3149 121),Z7721,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z724,Z4964,Z724,Z724⟩,⟨Z1514,(R Z5771 u36 36),Z1514,Z1514⟩,⟨(R u44 Z2454 44),Z6956,(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R Z3285 u56 56)⟩,⟨⟨Z935,Z5086,Z935,Z935⟩,⟨Z1644,Z6082,Z1644,Z1644⟩,⟨(R u116 Z2696 116),(R (R Z7236 u10 10) u74 74),(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3577⟩⟩,⟨⟨⟨Z247,Z3891,Z247,Z247⟩,⟨(R u85 (R u71 Z1186 71) 85),Z5340,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u121 Z2096 121),(R Z6622 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2937 121),Z7477,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4856 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1393 91),(R Z5588 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2376,(R Z6858 u104 104),Z2376,Z2376⟩,⟨Z3194,(R Z7803 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u71 Z770 71),Z4995,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1535,(R Z5847 u56 56),Z1535,Z1535⟩,⟨Z2548,Z7007,Z2548,Z2548⟩,Z3307⟩,⟨⟨(R u116 Z1019 116),Z5125,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u98 Z1750 98),(R (R Z6190 u10 10) u74 74),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2753,(R (R (R Z7269 u10 10) u74 74) u104 104),Z2753,Z2753⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5176,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1817 u97 97),Z6286,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2805,Z7334,Z2805,Z2805⟩⟩,⟨⟨(R u71 Z346 71),(R Z4537 u56 56),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1238,Z5398,Z1238,Z1238⟩,⟨(R u44 Z2224 44),(R (R Z6749 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2980 121),(R Z7541 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,Z4909,Z671,Z671⟩,⟨(R u91 Z1429 91),(R Z5669 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2424,(R (R Z6915 u10 10) u74 74),Z2424,Z2424⟩,Z3231⟩,⟨⟨Z817,(R Z5038 u56 56),Z817,Z817⟩,⟨(R u27 Z1566 27),Z5976,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2619 u52 52),(R (R Z7179 u10 10) u74 74),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3376⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,⟨(R u85 Z1124 85),Z5221,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1901 101),Z6384,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2841,Z7400,Z2841,Z2841⟩⟩,⟨⟨Z406,(R Z4742 u8 8),Z406,Z406⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5454 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2285 37),Z6773,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3105,(R Z7661 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z706,Z4945,Z706,Z706⟩,⟨Z1502,Z5737,Z1502,Z1502⟩,⟨(R u44 Z2442 44),(R Z6938 u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3263⟩,⟨⟨Z894,Z5062,Z894,Z894⟩,⟨Z1617,Z6040,Z1617,Z1617⟩,⟨(R u116 Z2683 116),(R (R Z7206 u10 10) u74 74),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3546⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3868,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1147,Z5304,Z1147,Z1147⟩,⟨(R u101 Z1996 101),Z6594,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2900,Z7455,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z558 91),(R Z4802 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1378 91),Z5492,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z6804,Z2342,Z2342⟩,⟨Z3167,(R Z7774 u104 104),Z3167,Z3167⟩⟩,⟨⟨(R Z749 u7 7),Z4972,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1518,Z5793,Z1518,Z1518⟩,⟨Z2471,Z6976,Z2471,Z2471⟩,Z3292⟩,⟨⟨(R u91 Z967 91),Z5094,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,Z6092,Z1648,Z1648⟩,⟨Z2700,(R (R Z7242 u10 10) u74 74),Z2700,Z2700⟩,Z3591⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4093,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u71 Z1193 71),Z5347,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u121 Z2109 121),(R Z6627 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2942 121),Z7501,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z628,(R (R Z4861 u8 8) u36 36),Z628,Z628⟩,⟨(R u27 Z1397 27),Z5596,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2380,Z6869,Z2380,Z2380⟩,⟨Z3198,(R Z7809 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z781,Z5000,Z781,Z781⟩,⟨Z1540,Z5851,Z1540,Z1540⟩,⟨(R u116 (R u98 Z2570 98) 116),(R Z7013 u104 104),(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3311⟩,⟨⟨(R u116 Z1028 116),Z5136,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7280 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,Z5185,Z1106,Z1106⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6317 u104 104),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2824,Z7340,Z2824,Z2824⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z4633 u56 56),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1245,Z5406,Z1245,Z1245⟩,⟨(R u44 Z2230 44),(R (R Z6755 u10 10) u74 74),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7552,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z679,(R Z4917 u56 56),Z679,Z679⟩,⟨Z1450,(R Z5689 u56 56),Z1450,Z1450⟩,⟨Z2430,Z6920,Z2430,Z2430⟩,Z3236⟩,⟨⟨Z822,Z5042,Z822,Z822⟩,⟨(R u91 Z1580 91),Z5996,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2627 116),(R (R Z7186 u10 10) u74 74),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 Z1128 85),Z5240,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6460,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,⟨Z2855,Z7408,Z2855,Z2855⟩⟩,⟨⟨(R Z455 u74 74),(R Z4748 u8 8),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1330 u10 10),(R (R Z5469 u36 36) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2307 101),Z6781,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3118 57),Z7675,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z713,Z4953,Z713,Z713⟩,⟨Z1506,(R Z5749 u56 56),Z1506,Z1506⟩,⟨(R u44 Z2446 44),Z6944,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3268⟩,⟨⟨Z920,Z5071,Z920,Z920⟩,⟨Z1626,Z6054,Z1626,Z1626⟩,⟨(R u116 Z2688 116),(R (R Z7212 u10 10) u74 74),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3563⟩⟩,⟨⟨⟨Z188,Z3879,Z188,Z188⟩,⟨(R (R Z1174 u7 7) u21 21),Z5314,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z6606 u104 104),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨(R u57 Z2923 57),Z7460,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4827 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1382 91),Z5529,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2353 u38 38),Z6830,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3175,Z7785,Z3175,Z3175⟩⟩,⟨⟨(R u71 Z755 71),Z4980,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1525,(R Z5819 u56 56),Z1525,Z1525⟩,⟨(R Z2485 u104 104),Z6983,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3297⟩,⟨⟨Z989,(R Z5111 u56 56),Z989,Z989⟩,⟨Z1652,Z6098,Z1652,Z1652⟩,⟨(R u101 Z2732 101),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3602⟩⟩,⟨⟨⟨Z289,(R Z4237 u56 56),Z289,Z289⟩,⟨Z1203,Z5352,Z1203,Z1203⟩,⟨(R u98 Z2160 98),Z6716,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2947 57),Z7509,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z642,(R Z4881 u8 8),Z642,Z642⟩,⟨(R u27 Z1401 27),(R (R Z5613 u36 36) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2389,Z6876,Z2389,Z2389⟩,⟨Z3202,(R Z7816 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R Z799 u8 8),(R Z5013 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1545,(R Z5869 u56 56),Z1545,Z1545⟩,⟨(R u116 (R u98 Z2579 98) 116),Z7024,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,Z3315⟩,⟨⟨(R u116 Z1033 116),Z5143,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1765,(R (R Z6214 u10 10) u74 74),Z1765,Z1765⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7285 u10 10) u74 74),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1070 85),(R Z5150 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1789 u36 36),Z6238,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2797,Z7298,Z2797,Z2797⟩⟩,⟨⟨(R Z297 u69 69),Z4301,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5364,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2207,(R Z6723 u104 104),Z2207,Z2207⟩,⟨(R u57 Z2955 57),Z7520,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z656,(R (R Z4899 u8 8) u56 56),Z656,Z656⟩,⟨(R u91 Z1422 91),Z5636,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2406,(R (R Z6905 u10 10) u74 74),Z2406,Z2406⟩,⟨Z3207,Z7840,Z3207,Z3207⟩⟩,⟨⟨Z806,Z5021,Z806,Z806⟩,⟨Z1552,Z5956,Z1552,Z1552⟩,⟨(R u98 Z2584 98),Z7030,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,Z5191,Z1111,Z1111⟩,⟨(R u37 Z1885 37),Z6358,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2831 u56 56),Z7367,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u71 Z384 71),(R Z4733 u8 8),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1251,Z5431,Z1251,Z1251⟩,⟨(R u44 Z2242 44),(R (R Z6762 u10 10) u74 74),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7564,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z687,Z4932,Z687,Z687⟩,⟨(R u85 Z1482 85),(R Z5710 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2435,Z6927,Z2435,Z2435⟩,Z3247⟩,⟨⟨Z828,(R Z5052 u56 56),Z828,Z828⟩,⟨(R u91 Z1591 91),Z6018,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2676 116),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1133,Z5255,Z1133,Z1133⟩,⟨(R u37 Z1959 37),Z6512,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2887,Z7429,Z2887,Z2887⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4764 u8 8) u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1354 u74 74),Z5478,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2317 101),Z6791,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3142 121),Z7700,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z721,Z4959,Z721,Z721⟩,⟨Z1511,(R (R Z5764 u36 36) u56 56),Z1511,Z1511⟩,⟨Z2451,(R Z6951 u104 104),Z2451,Z2451⟩,Z3277⟩,⟨⟨Z932,Z5082,Z932,Z932⟩,⟨Z1641,(R Z6072 u104 104),Z1641,Z1641⟩,⟨(R u116 Z2693 116),(R (R Z7232 u10 10) u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3570⟩⟩,⟨⟨⟨Z193,Z3886,Z193,Z193⟩,⟨(R u71 Z1182 71),Z5327,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z6618 u104 104),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2933 121),(R Z7467 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4847 u8 8),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1388 91),Z5578,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,Z6854,Z2368,Z2368⟩,⟨Z3188,Z7794,Z3188,Z3188⟩⟩,⟨⟨(R u71 Z764 71),Z4988,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1531,(R Z5843 u56 56),Z1531,Z1531⟩,⟨(R u121 Z2523 121),Z7003,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3303⟩,⟨⟨(R Z1011 u52 52),Z5120,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1658,(R (R Z6180 u10 10) u74 74),Z1658,Z1658⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7264 u10 10) u74 74),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3742,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1083 85),Z5173,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R Z1813 u97 97),(R Z6262 u104 104),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2802,(R Z7312 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u71 Z334 71),(R Z4353 u56 56),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1233,Z5371,Z1233,Z1233⟩,⟨(R Z2220 u108 108),Z6729,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2977 121),Z7536,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4903 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1426 91),Z5656,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2415,(R (R Z6911 u10 10) u74 74),Z2415,Z2415⟩,Z3211⟩,⟨⟨Z814,Z5030,Z814,Z814⟩,⟨(R u27 Z1560 27),Z5970,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2606,(R (R Z7174 u10 10) u74 74),Z2606,Z2606⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,Z5206,Z1115,Z1115⟩,⟨(R u101 Z1892 101),Z6378,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2837,(R Z7374 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z393,(R Z4739 u8 8),Z393,Z393⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5443,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2276,Z6767,Z2276,Z2276⟩,⟨(R u116 Z3093 116),Z7655,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z700,Z4940,Z700,Z700⟩,⟨Z1496,(R Z5734 u56 56),Z1496,Z1496⟩,⟨Z2439,Z6934,Z2439,Z2439⟩,Z3259⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5056,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1598 91),(R (R Z6034 u10 10) u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2680 116),(R (R Z7200 u10 10) u74 74),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3512⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1139,(R Z5294 u56 56),Z1139,Z1139⟩,⟨(R u37 Z1970 37),Z6582,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2894,Z7438,Z2894,Z2894⟩⟩,⟨⟨(R u91 Z550 91),(R Z4792 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1358 u74 74),Z5487,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2329,Z6800,Z2329,Z2329⟩,⟨(R u121 Z3150 121),(R Z7770 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z728,Z4965,Z728,Z728⟩,⟨Z1515,(R (R Z5783 u36 36) u56 56),Z1515,Z1515⟩,⟨Z2455,Z6957,Z2455,Z2455⟩,(R Z3286 u56 56)⟩,⟨⟨(R u27 Z941 27),Z5089,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1645,Z6084,Z1645,Z1645⟩,⟨(R u116 Z2697 116),(R (R Z7237 u10 10) u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3578⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4021 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1187 85),Z5341,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2100 121),(R Z6624 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2939 121),Z7478,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4857 u8 8),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1394,Z5591,Z1394,Z1394⟩,⟨Z2377,(R Z6860 u104 104),Z2377,Z2377⟩,⟨Z3195,(R Z7805 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z773,Z4996,Z773,Z773⟩,⟨Z1536,(R Z5848 u56 56),Z1536,Z1536⟩,⟨Z2559,Z7008,Z2559,Z2559⟩,Z3308⟩,⟨⟨(R u116 Z1022 116),Z5127,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u98 Z1752 98),(R (R Z6198 u10 10) u74 74),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2758,(R (R (R Z7270 u10 10) u74 74) u104 104),Z2758,Z2758⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5177,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6288,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2806,(R Z7335 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4561 u36 36),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1241,(R Z5399 u56 56),Z1241,Z1241⟩,⟨(R u44 Z2226 44),(R (R Z6750 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2981 121),(R Z7543 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z673,Z4910,Z673,Z673⟩,⟨(R u91 Z1430 91),(R Z5670 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,(R (R Z6916 u10 10) u74 74),Z2427,Z2427⟩,Z3233⟩,⟨⟨Z818,Z5039,Z818,Z818⟩,⟨(R u27 Z1570 27),Z5982,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2621 116),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1125 85),Z5228,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z6390,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2850,(R Z7403 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z417 1),(R Z4743 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5457,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2291 37),Z6774,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3106 57),(R Z7662 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z707,Z4947,Z707,Z707⟩,⟨Z1503,Z5745,Z1503,Z1503⟩,⟨Z2443,Z6940,Z2443,Z2443⟩,Z3264⟩,⟨⟨Z898,Z5066,Z898,Z898⟩,⟨Z1620,Z6044,Z1620,Z1620⟩,⟨(R u116 Z2685 116),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3873,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1148,Z5305,Z1148,Z1148⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6596,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨(R u116 Z2903 116),Z7456,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z565,(R (R Z4809 u8 8) u56 56),Z565,Z565⟩,⟨(R u91 Z1379 91),Z5493,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z6820,Z2345,Z2345⟩,⟨Z3172,(R Z7775 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z751,Z4976,Z751,Z751⟩,⟨Z1519,(R Z5798 u56 56),Z1519,Z1519⟩,⟨Z2477,Z6977,Z2477,Z2477⟩,Z3293⟩,⟨⟨(R u91 Z971 91),Z5095,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1649,Z6093,Z1649,Z1649⟩,⟨(R u37 Z2703 37),(R (R Z7243 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3593⟩⟩,⟨⟨⟨Z285,Z4095,Z285,Z285⟩,⟨(R u71 Z1194 71),Z5349,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2112 u97 97),Z6666,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2943 121),Z7503,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z634,(R (R (R Z4864 u8 8) u36 36) u56 56),Z634,Z634⟩,⟨(R u27 Z1398 27),Z5600,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2381,Z6871,Z2381,Z2381⟩,⟨Z3199,(R Z7810 u104 104),Z3199,Z3199⟩⟩,⟨⟨Z793,Z5005,Z793,Z793⟩,⟨Z1541,Z5852,Z1541,Z1541⟩,⟨(R u116 Z2571 116),(R Z7014 u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3312⟩,⟨⟨Z1029,(R Z5138 u36 36),Z1029,Z1029⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7281 u10 10) u74 74),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3756,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1107,(R Z5187 u56 56),Z1107,Z1107⟩,⟨(R u37 Z1878 37),(R Z6318 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2827 u56 56),Z7347,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),(R Z4657 u56 56),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1247,Z5409,Z1247,Z1247⟩,⟨(R u44 Z2233 44),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7554,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z680,Z4919,Z680,Z680⟩,⟨(R Z1469 u21 21),Z5691,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2431,Z6921,Z2431,Z2431⟩,Z3239⟩,⟨⟨Z823,(R Z5043 u56 56),Z823,Z823⟩,⟨(R u91 Z1584 91),(R Z5998 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2630 116),(R (R Z7188 u10 10) u74 74),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3824,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1129 85),Z5241,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1939 101),(R Z6462 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2856,Z7409,Z2856,Z2856⟩⟩,⟨⟨(R u27 Z518 27),(R Z4749 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1331 u10 10),(R Z5470 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2310 101),Z6784,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3132 121),Z7676,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z717,Z4954,Z717,Z717⟩,⟨Z1507,Z5750,Z1507,Z1507⟩,⟨(R u44 Z2447 44),Z6945,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3270⟩,⟨⟨Z921,Z5075,Z921,Z921⟩,⟨Z1629,Z6066,Z1629,Z1629⟩,⟨(R u116 Z2689 116),(R (R Z7213 u10 10) u74 74),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3564⟩⟩,⟨⟨⟨Z189,Z3880,Z189,Z189⟩,⟨(R u85 Z1175 85),Z5315,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6607 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),(R Z7462 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4834 u8 8) u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1383 91),Z5535,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2354 u38 38),(R Z6848 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3178,Z7786,Z3178,Z3178⟩⟩,⟨⟨(R u71 Z758 71),Z4983,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1526,Z5820,Z1526,Z1526⟩,⟨(R (R Z2486 u104 104) u108 108),Z6986,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3298⟩,⟨⟨Z995,Z5115,Z995,Z995⟩,⟨Z1653,(R (R Z6170 u10 10) u74 74),Z1653,Z1653⟩,⟨(R u101 Z2734 101),(R (R Z7259 u10 10) u74 74),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3603⟩⟩,⟨⟨⟨Z290,Z4265,Z290,Z290⟩,⟨Z1206,Z5356,Z1206,Z1206⟩,⟨(R (R Z2166 u74 74) u108 108),Z6717,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2949 57),Z7510,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z643,(R (R Z4885 u8 8) u56 56),Z643,Z643⟩,⟨(R u27 Z1402 27),(R Z5615 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2392,Z6881,Z2392,Z2392⟩,⟨Z3203,(R Z7817 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R Z801 u8 8),(R Z5014 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1546,(R Z5870 u56 56),Z1546,Z1546⟩,⟨(R u116 Z2580 116),Z7025,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3316⟩,⟨⟨(R u116 Z1034 116),(R Z5144 u56 56),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1782,(R (R Z6222 u10 10) u74 74),Z1782,Z1782⟩,⟨Z2790,(R (R Z7286 u10 10) u74 74),Z2790,Z2790⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1072 85),(R Z5155 u36 36),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1799,Z6250,Z1799,Z1799⟩,⟨Z2799,(R Z7299 u104 104),Z2799,Z2799⟩⟩,⟨⟨(R Z298 u69 69),Z4303,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5365,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2214,Z6725,Z2214,Z2214⟩,⟨(R u121 Z2973 121),(R Z7531 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z660,(R (R Z4900 u8 8) u56 56),Z660,Z660⟩,⟨(R u91 Z1423 91),Z5644,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2407,(R (R Z6906 u10 10) u74 74),Z2407,Z2407⟩,⟨Z3208,Z7842,Z3208,Z3208⟩⟩,⟨⟨Z807,Z5022,Z807,Z807⟩,⟨(R u27 Z1554 27),(R (R Z5962 u10 10) u74 74),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u98 Z2586 98),Z7034,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,Z5192,Z1112,Z1112⟩,⟨(R (R u37 Z1888 37) u38 38),Z6366,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2833,Z7368,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z385 71),(R Z4735 u8 8),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1252,Z5432,Z1252,Z1252⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6763 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3052,Z7640,Z3052,Z3052⟩⟩,⟨⟨Z691,Z4935,Z691,Z691⟩,⟨Z1483,(R Z5714 u36 36),Z1483,Z1483⟩,⟨(R u44 Z2436 44),Z6929,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3251⟩,⟨⟨(R u65 Z859 65),(R Z5053 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1592 91),Z6022,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2677 116),(R (R Z7196 u10 10) u74 74),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1134,(R Z5264 u56 56),Z1134,Z1134⟩,⟨(R u37 Z1960 37),Z6526,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2889,Z7431,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z544 91),(R Z4766 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1355,Z5481,Z1355,Z1355⟩,⟨(R u101 Z2320 101),Z6794,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3143 121),Z7702,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4962 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1512,(R Z5765 u36 36),Z1512,Z1512⟩,⟨(R u44 Z2452 44),Z6953,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3280⟩,⟨⟨Z933,(R Z5084 u56 56),Z933,Z933⟩,⟨Z1642,Z6078,Z1642,Z1642⟩,⟨(R u116 Z2694 116),(R (R Z7233 u10 10) u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3888,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1183,Z5333,Z1183,Z1183⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6619 u104 104),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),Z7474,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4854 u8 8),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1389 91),Z5579,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z6855,Z2371,Z2371⟩,⟨Z3192,Z7795,Z3192,Z3192⟩⟩,⟨⟨(R u71 Z765 71),Z4991,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1533,Z5844,Z1533,Z1533⟩,⟨(R Z2537 u97 97),Z7004,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3304⟩,⟨⟨Z1016,Z5122,Z1016,Z1016⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6186 u10 10) u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3743,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5174 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1814 u97 97),(R Z6264 u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2803,Z7314,Z2803,Z2803⟩⟩,⟨⟨(R u71 Z335 71),(R Z4355 u56 56),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1235,Z5372,Z1235,Z1235⟩,⟨(R Z2221 u108 108),Z6730,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2978 121),Z7537,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4904,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1427 91),Z5661,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,(R (R Z6912 u10 10) u74 74),Z2420,Z2420⟩,Z3214⟩,⟨⟨Z815,Z5033,Z815,Z815⟩,⟨(R u27 Z1564 27),Z5973,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2616 u52 52),(R (R Z7176 u10 10) u74 74),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3373⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3811,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1122 85),Z5214,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1895 101),Z6380,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2839,(R Z7375 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z396,(R Z4740 u8 8),Z396,Z396⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5450 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2278 37),Z6770,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u116 Z3096 116),Z7657,(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z701,Z4941,Z701,Z701⟩,⟨Z1500,Z5735,Z1500,Z1500⟩,⟨(R u44 Z2440 44),Z6935,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3260⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5060,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1606,Z6037,Z1606,Z1606⟩,⟨(R u116 Z2681 116),(R (R Z7203 u10 10) u74 74),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3862,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1140,Z5296,Z1140,Z1140⟩,⟨(R u37 Z1972 37),Z6584,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u116 Z2896 116),Z7442,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4800 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1363 27),(R Z5490 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2333,Z6801,Z2333,Z2333⟩,⟨Z3158,(R Z7771 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z745 u7 7),Z4967,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨Z1516,(R (R Z5784 u36 36) u56 56),Z1516,Z1516⟩,⟨Z2464,Z6973,Z2464,Z2464⟩,(R Z3288 u56 56)⟩,⟨⟨(R u27 Z945 27),Z5090,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1646,Z6089,Z1646,Z1646⟩,⟨(R u116 Z2698 116),(R (R Z7239 u10 10) u74 74),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4023 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 (R u71 Z1188 71) 85),(R Z5342 u36 36),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u121 Z2102 121),(R Z6625 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2940 121),Z7481,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,(R Z4858 u8 8),Z618,Z618⟩,⟨(R u27 Z1395 27),(R Z5594 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2378,(R Z6861 u104 104),Z2378,Z2378⟩,⟨Z3196,(R Z7806 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z777,Z4997,Z777,Z777⟩,⟨Z1537,(R Z5849 u56 56),Z1537,Z1537⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z7010 u104 104),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3309⟩,⟨⟨(R u116 Z1025 116),(R Z5128 u36 36),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u98 Z1753 98),(R (R Z6200 u10 10) u74 74),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2762,(R (R (R Z7271 u10 10) u74 74) u104 104),Z2762,Z2762⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5178,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u98 Z1848 98),Z6293,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2817,Z7337,Z2817,Z2817⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),(R (R Z4575 u36 36) u56 56),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1242,Z5400,Z1242,Z1242⟩,⟨(R u44 Z2227 44),(R (R Z6752 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2982 121),(R Z7544 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z674,Z4913,Z674,Z674⟩,⟨Z1446,Z5687,Z1446,Z1446⟩,⟨Z2428,Z6917,Z2428,Z2428⟩,Z3234⟩,⟨⟨Z819,Z5040,Z819,Z819⟩,⟨(R u27 Z1571 27),Z5986,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2623 116),(R (R Z7182 u10 10) u74 74),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1126 85),Z5232,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 (R u98 Z1936 98) 101),Z6394,(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,⟨Z2853,Z7405,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z443 65),(R Z4744 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,(R Z5460 u56 56),Z1307,Z1307⟩,⟨Z2299,Z6776,Z2299,Z2299⟩,⟨(R u57 Z3111 57),(R Z7664 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z711,Z4949,Z711,Z711⟩,⟨Z1504,(R Z5747 u56 56),Z1504,Z1504⟩,⟨Z2444,Z6941,Z2444,Z2444⟩,Z3265⟩,⟨⟨Z910,Z5067,Z910,Z910⟩,⟨Z1621,Z6046,Z1621,Z1621⟩,⟨(R u116 Z2686 116),(R (R Z7209 u10 10) u74 74),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3548⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3874,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1169 u7 7) u21 21),(R Z5309 u56 56),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u101 Z1998 101),Z6599,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2909 u104 104),Z7458,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z570,(R Z4815 u8 8),Z570,Z570⟩,⟨(R u91 Z1380 91),Z5516,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2350 u38 38),Z6823,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3173,Z7782,Z3173,Z3173⟩⟩,⟨⟨(R u71 Z752 71),Z4977,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1520,Z5799,Z1520,Z1520⟩,⟨(R (R Z2482 u104 104) u108 108),Z6979,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3294⟩,⟨⟨(R u91 Z980 91),(R Z5098 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1650,Z6094,Z1650,Z1650⟩,⟨(R u37 Z2708 37),(R (R Z7245 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3596⟩⟩,⟨⟨⟨Z287,Z4181,Z287,Z287⟩,⟨Z1201,Z5350,Z1201,Z1201⟩,⟨Z2117,(R (R Z6714 u10 10) u74 74),Z2117,Z2117⟩,⟨(R u121 Z2944 121),(R Z7504 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z639,(R Z4876 u8 8),Z639,Z639⟩,⟨(R u27 Z1399 27),Z5601,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2382,Z6872,Z2382,Z2382⟩,⟨Z3200,(R Z7811 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z796,(R Z5008 u56 56),Z796,Z796⟩,⟨Z1542,Z5854,Z1542,Z1542⟩,⟨(R u98 Z2577 98),(R Z7015 u104 104),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3313⟩,⟨⟨(R u116 Z1030 116),Z5140,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7282 u10 10) u74 74),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z1108,(R Z5188 u56 56),Z1108,Z1108⟩,⟨(R u37 Z1879 37),(R Z6319 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2828 u56 56),(R Z7362 u104 104),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u71 Z380 71),(R Z4659 u56 56),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1248,Z5415,Z1248,Z1248⟩,⟨(R u44 Z2235 44),(R (R Z6758 u10 10) u74 74),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7555,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z681,Z4921,Z681,Z681⟩,⟨Z1470,Z5695,Z1470,Z1470⟩,⟨Z2432,Z6923,Z2432,Z2432⟩,Z3240⟩,⟨⟨Z824,Z5048,Z824,Z824⟩,⟨(R u91 Z1585 91),(R Z5999 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2646,(R (R Z7190 u10 10) u74 74),Z2646,Z2646⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1130 85),Z5244,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1940 101),(R Z6464 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2857,Z7425,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z522 27),(R Z4755 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1344,(R Z5472 u36 36),Z1344,Z1344⟩,⟨(R u101 Z2311 101),Z6787,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3136 121),Z7679,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4955,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1508,Z5751,Z1508,Z1508⟩,⟨(R u44 Z2448 44),Z6947,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3271⟩,⟨⟨Z924,Z5076,Z924,Z924⟩,⟨Z1630,Z6068,Z1630,Z1630⟩,⟨(R u116 Z2690 116),(R (R Z7227 u10 10) u74 74),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3566⟩⟩,⟨⟨⟨Z190,Z3881,Z190,Z190⟩,⟨(R u85 Z1176 85),Z5316,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6610 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2930 121),(R Z7463 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z596,(R Z4836 u8 8),Z596,Z596⟩,⟨(R u91 Z1384 91),Z5567,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2355 u38 38),Z6850,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3181,Z7788,Z3181,Z3181⟩⟩,⟨⟨(R u71 Z759 71),Z4984,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1528,(R Z5833 u56 56),Z1528,Z1528⟩,⟨(R (R Z2487 u104 104) u108 108),Z6989,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3299⟩,⟨⟨Z1001,Z5116,Z1001,Z1001⟩,⟨Z1654,(R (R Z6173 u10 10) u74 74),Z1654,Z1654⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7260 u10 10) u74 74),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3604⟩⟩,⟨⟨⟨Z293,Z4267,Z293,Z293⟩,⟨Z1212,Z5360,Z1212,Z1212⟩,⟨Z2170,Z6719,Z2170,Z2170⟩,⟨(R u57 Z2950 57),Z7513,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z644,(R (R Z4894 u8 8) u56 56),Z644,Z644⟩,⟨(R u27 Z1403 27),Z5625,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2401,(R (R Z6901 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3204,Z7834,Z3204,Z3204⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z5017 u36 36) u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1547,(R Z5871 u56 56),Z1547,Z1547⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7026,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3339⟩,⟨⟨(R u116 Z1035 116),Z5145,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1786 u36 36),(R (R Z6224 u10 10) u74 74),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2792,(R (R Z7290 u10 10) u74 74),Z2792,Z2792⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27815 ok27815)
