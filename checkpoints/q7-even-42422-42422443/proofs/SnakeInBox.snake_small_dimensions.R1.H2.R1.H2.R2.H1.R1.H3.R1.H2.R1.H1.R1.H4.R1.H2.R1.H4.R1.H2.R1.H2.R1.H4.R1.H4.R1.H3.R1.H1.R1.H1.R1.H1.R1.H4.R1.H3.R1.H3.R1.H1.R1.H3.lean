import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s37966 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967590363188) (lf 9445723872015111913552) (lf 57349)) (node (lf 26941189349391) (lf 9297996781644673400884) (lf 26941189349391) (lf 26941189349391)) (node (lf 1108007568553951430) (lf 120958292426844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70927023841393) (lf 8781650059574266019860) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10805715085) (lf 1144001176435408926) (lf 10805715085) (lf 10805715085)) (node (lf 2023615) (lf 1112511163147206668) (lf 2023615) (lf 2023615)) (node (lf 1843297) (lf 936825693676011532) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 87963749089312) (lf 3227925) (lf 3227925))) (node (node (lf 10404368998033136959498) (lf 1116987275789402136) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9298010295745849426076) (lf 1071941381091909658) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 200119438671981) (lf 936833390257324046) (lf 200119438671981) (lf 200119438671981)) (node (lf 3424585) (lf 1153018270220419108) (lf 3424585) (lf 3424585))) (node (node (lf 1297089473536073758) (lf 8855220868584682405918) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 22012362822) (lf 999895882286219312) (lf 22012362822) (lf 22012362822)) (node (lf 2040055) (lf 1153043558988234766) (lf 2040055) (lf 2040055)) (node (lf 83572212391960) (lf 8191201142220318539824) (lf 83572212391960) (lf 83572212391960)))) (node (node (node (lf 1335435) (lf 1008911878976176192) (lf 1153052355081388140) (lf 1335435)) (node (lf 130854635823270) (lf 9150593972437638709312) (lf 130854635823270) (lf 130854635823270)) (node (lf 1794139) (lf 693631310173945868) (lf 1794139) (lf 1794139)) (node (lf 116061638501487749844697152) (lf 936833390257405978) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 10403094675) (lf 1008901983707070510) (lf 10403094675) (lf 10403094675)) (node (lf 12416622745) (lf 135801497583630) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313249) (lf 7674638245168773726220) (lf 70925010313249) (lf 70925010313249)) (node (lf 3293473) (lf 1071944679626719264) (lf 3293473) (lf 3293473))) (node (node (lf 121506572230797) (lf 837756402578964510) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 1112510064977739808) (lf 12819325087) (lf 12819325087)) (node (lf 140203907735783) (lf 96760244764686) (lf 140203907735783) (lf 140203907735783)) (node (lf 3195229) (lf 114356457701412) (lf 3195229) (lf 3195229))) (node (node (lf 123705863938193) (lf 864786797510000686) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695823) (lf 1112497972228702268) (lf 1695823) (lf 1695823)) (node (lf 16980599003) (lf 8117288049742616723476) (lf 16980599003) (lf 16980599003)) (node (lf 136349106659448) (lf 990888682293264432) (lf 136349106659448) (lf 136349106659448)))) (node (node (node (lf 11342651527) (lf 1117024657037197379) (lf 11342651527) (lf 11342651527)) (node (lf 8855234388183685070992) (lf 9150666047623862812768) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 68725987057755) (lf 6493920523659648335884) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956250849) (lf 8117360110635189665818) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 12147957909) (lf 1116998270368809024) (lf 12147957909) (lf 12147957909)) (node (lf 138001394393243) (lf 130853897093134) (lf 138001394393243) (lf 138001394393243)) (node (lf 1013431976714698912) (lf 891789699281633292) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309867) (lf 9445579730438756728864) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615890572) (lf 864786796436258862) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96718788228421268019740704) (lf 120958292295716) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129856946225) (lf 846773490995822606) (lf 62129856946225) (lf 62129856946225)) (node (lf 3309933) (lf 96764271394858) (lf 3309933) (lf 3309933))) (node (node (lf 1315079681179164706) (lf 1008911881190768704) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 16040845519) (lf 1153057306910392380) (lf 16040845519) (lf 16040845519)) (node (lf 141304224768221) (lf 1071938082556952596) (lf 141304224768221) (lf 141304224768221)) (node (lf 1143997877564981272) (lf 8191291220809935880252) (lf 1143997877564981272) (lf 1143997877564981272)))) (node (node (node (lf 147335430619140) (lf 95667981778990) (lf 147335430619140) (lf 147335430619140)) (node (lf 103916265447573) (lf 135799081566220) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364451359) (lf 693631315676971020) (lf 69825364451359) (lf 69825364451359)) (node (lf 3383707) (lf 9445624763136495632410) (lf 3383707) (lf 3383707))) (node (node (lf 1253401) (lf 783712107270357016) (lf 1253401) (lf 1253401)) (node (lf 106115557187757) (lf 1071955127537877012) (lf 106115557187757) (lf 106115557187757)) (node (lf 2039977) (lf 1152998479011610636) (lf 2039977) (lf 2039977)) (node (lf 3440955) (lf 8781650066171335786528) (lf 3440955) (lf 3440955))) (node (node (lf 122608365609119) (lf 1117015863360159840) (lf 122608365609119) (lf 122608365609119)) (node (lf 9445602264933595545760) (lf 130853897093162) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16174948529) (lf 990900775847247886) (lf 16174948529) (lf 16174948529)) (node (lf 3449251) (lf 999913472794427434) (lf 3449251) (lf 3449251))) (node (node (lf 1384615) (lf 1144050656337707128) (lf 1384615) (lf 1384615)) (node (lf 1761491) (lf 1153057307581481030) (lf 1761491) (lf 1761491)) (node (lf 141304358985951) (lf 7674737328758622568468) (lf 141304358985951) (lf 141304358985951)) (node (lf 139648446849150) (lf 936857581392625734) (lf 139648446849150) (lf 139648446849150))))) (node (node (node (node (lf 90119) (lf 131952939196528) (lf 1071971067906326608) (lf 90119)) (node (lf 25841409253391) (lf 8855401024664405458996) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 122057804054622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70927023808609) (lf 720660605190799386) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 114909770817677) (lf 95669055520814) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361316282518) (lf 1071955127001006092) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690051105) (lf 1152998479011020812) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424537) (lf 936836688792289312) (lf 3424537) (lf 3424537))) (node (node (lf 8043492070650799079562) (lf 8265006119719660945432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592303) (lf 135800423743520) (lf 4362592303) (lf 4362592303)) (node (lf 69826572574823) (lf 1153006175592333326) (lf 69826572574823) (lf 69826572574823)) (node (lf 3260747) (lf 999902477677985828) (lf 3260747) (lf 3260747))) (node (node (lf 88521357631633) (lf 8855301933377975222302) (lf 88521357631633) (lf 88521357631633)) (node (lf 647179) (lf 96765010083888) (lf 647179) (lf 647179)) (node (lf 2039929) (lf 5903651739295679725588) (lf 2039929) (lf 2039929)) (node (lf 10470162571) (lf 7674737344151785357360) (lf 10470162571) (lf 10470162571)))) (node (node (node (lf 2483200005) (lf 1144019867797536832) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446959) (lf 9298239982621621616704) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869851) (lf 792710503452491788) (lf 6241869851) (lf 6241869851)) (node (lf 141304359002305) (lf 1153006175592415258) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7748434236364146507923) (lf 1135002773273673774) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 135802974158862) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 8781442889593360089100) (lf 70925010214945) (lf 70925010214945)) (node (lf 3227941) (lf 7674638256163890004000) (lf 3227941) (lf 3227941))) (node (node (lf 121506840682645) (lf 94569275555880) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114325151) (lf 98417028988960) (lf 17114325151) (lf 17114325151)) (node (lf 131407411994799) (lf 122052099211278) (lf 131407411994799) (lf 131407411994799)) (node (lf 3342685) (lf 120953527566372) (lf 3342685) (lf 3342685))) (node (node (lf 123708011454617) (lf 1116988376643207214) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436465167) (lf 1112503469786923068) (lf 5436465167) (lf 5436465167)) (node (lf 17114816699) (lf 792714901499183124) (lf 17114816699) (lf 17114816699)) (node (lf 85772108652568) (lf 8781650074967428808752) (lf 85772108652568) (lf 85772108652568)))) (node (node (node (lf 11275468934) (lf 1144052853146370172) (lf 11275468934) (lf 11275468934)) (node (lf 483379) (lf 9372063005305799114848) (lf 483379) (lf 483379)) (node (lf 191323345494106) (lf 8191020978444014092300) (lf 191323345494106) (lf 191323345494106)) (node (lf 9482770506747171700960) (lf 9445525683944693301274) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 5838675991) (lf 1080981567977685078) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 806229005626982420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214430625952) (lf 8191291194421656813580) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3260721) (lf 891800694397911072) (lf 3260721) (lf 3260721))) (node (node (lf 18144022421519) (lf 864790094971142196) (lf 18144022421519) (lf 18144022421519)) (node (lf 141300197744817) (lf 130849266098212) (lf 141300197744817) (lf 141300197744817)) (node (lf 70926084186193) (lf 999895880608120846) (lf 70926084186193) (lf 70926084186193)) (node (lf 3285391) (lf 936852081955274794) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 1144019870012129344) (lf 1368103) (lf 1368103)) (node (lf 1513271053890756686) (lf 1112510067527876678) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140754468946140) (lf 7674638249566820237332) (lf 140754468946140) (lf 140754468946140)) (node (lf 95667981738030) (lf 8191345264005464424508) (lf 95667981738030) (lf 95667981738030)))) (node (node (node (lf 774704907479523466) (lf 117658214334550) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103366241173652) (lf 1112485874379390988) (lf 103366241173652) (lf 103366241173652)) (node (lf 105785658228184424664121374) (lf 720652909012058124) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260685) (lf 8781587012478017601562) (lf 3260685) (lf 3260685))) (node (node (lf 10330428900450345598996) (lf 1008892088639291416) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399599773) (lf 98416625795098) (lf 103916399599773) (lf 103916399599773)) (node (lf 7449976939) (lf 792714901499052046) (lf 7449976939) (lf 7449976939)) (node (lf 3195197) (lf 108856349114404) (lf 3195197) (lf 3195197))) (node (node (lf 999887088878043286) (lf 1135039057962696816) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 581699) (lf 846775148047990832) (lf 581699) (lf 581699)) (node (lf 2056439) (lf 1153030364848504846) (lf 2056439) (lf 2056439)) (node (lf 3375485) (lf 999920069864292394) (lf 3375485) (lf 3375485))) (node (node (lf 58827831894059) (lf 9297996778346138517550) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810643) (lf 1112510068198965328) (lf 1810643) (lf 1810643)) (node (lf 141304358756543) (lf 8781541973183208931348) (lf 141304358756543) (lf 141304358756543)) (node (lf 783713201077731358) (lf 990900776921169990) (lf 783713201077731358) (lf 783713201077731358))))) (node (node (node (node (lf 286739) (lf 837765197531136046) (lf 8781650099156684619868) (lf 286739)) (node (lf 61026049810447) (lf 9298167918430513791028) (lf 61026049810447) (lf 61026049810447)) (node (lf 991319) (lf 1112519964743286878) (lf 991319) (lf 991319)) (node (lf 70926889590897) (lf 7305631313796454940698) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 14027202705) (lf 123156846215264) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 98416222961678) (lf 8120639541) (lf 8120639541)) (node (lf 70925010329681) (lf 936825693676060684) (lf 70925010329681) (lf 70925010329681)) (node (lf 3277083) (lf 1071944679626670112) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397525) (lf 9150548914451132366872) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341791) (lf 1112485875721568288) (lf 4228341791) (lf 4228341791)) (node (lf 69826438291503) (lf 846764694902669326) (lf 69826438291503) (lf 69826438291503)) (node (lf 3211601) (lf 936857579513495588) (lf 3211601) (lf 3211601))) (node (node (lf 106113677910169) (lf 9371909846634584522782) (lf 106113677910169) (lf 106113677910169)) (node (lf 12175328519692063621130) (lf 1071953476324278320) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140754200477880) (lf 8117261028144852451348) (lf 140754200477880) (lf 140754200477880)) (node (lf 11543904395) (lf 8781541988576371720240) (lf 11543904395) (lf 11543904395)))) (node (node (node (lf 4764852231) (lf 1117010364661170262) (lf 4764852231) (lf 4764852231)) (node (lf 1369155863667154990) (lf 9372081002112122585152) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16846135515) (lf 990868890009583628) (lf 16846135515) (lf 16846135515)) (node (lf 141304358904033) (lf 990876586591207450) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1243006692703223812) (lf 963869285968166964) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1531963) (lf 135803645329422) (lf 1531963) (lf 1531963)) (node (lf 141302345490641) (lf 8117414146134136815628) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375401) (lf 8781442900588476366880) (lf 3375401) (lf 3375401))) (node (node (lf 103914386137229) (lf 1080956280015552552) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222010401) (lf 1071944680231256096) (lf 35738222010401) (lf 35738222010401)) (node (lf 9372026984762366017710) (lf 103358119886862) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3293535) (lf 130849266565156) (lf 3293535) (lf 3293535))) (node (node (lf 8265006124671624773776) (lf 963869287847215156) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449862223) (lf 1112511166368432188) (lf 7449862223) (lf 7449862223)) (node (lf 68727732019293) (lf 990873288056274964) (lf 68727732019293) (lf 68727732019293)) (node (lf 837753102903230488) (lf 9445804919216218685488) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 106507) (lf 963853892805378072) (lf 106507) (lf 106507)) (node (lf 1532083) (lf 9372081028500401651824) (lf 1532083) (lf 1532083)) (node (lf 15101304989) (lf 5903651734897633214476) (lf 15101304989) (lf 15101304989)) (node (lf 9482770504547611443392) (lf 846761399589240858) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 10268893319) (lf 1117015862554853472) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 806241100255068180) (lf 35738222026805) (lf 35738222026805)) (node (lf 15503777959) (lf 8191345237617185357836) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 8191291205416773091360) (lf 3391797) (lf 3391797))) (node (node (lf 17044242358287) (lf 1008911880117026880) (lf 17044242358287) (lf 17044242358287)) (node (lf 141300197728433) (lf 103366105989162) (lf 141300197728433) (lf 141300197728433)) (node (lf 17248952559) (lf 891816085010481166) (lf 17248952559) (lf 17248952559)) (node (lf 3359091) (lf 1153024867290284074) (lf 3359091) (lf 3359091))) (node (node (lf 11745435815) (lf 1144031964640034902) (lf 11745435815) (lf 11745435815)) (node (lf 132506252353681) (lf 108858899480627) (lf 132506252353681) (lf 132506252353681)) (node (lf 2089087) (lf 8781442893991406600212) (lf 2089087) (lf 2089087)) (node (lf 123155772432480) (lf 999902478617788476) (lf 123155772432480) (lf 123155772432480)))) (node (node (node (lf 25840603750407) (lf 783713206245113886) (lf 25840603750407) (lf 25840603750407)) (node (lf 1515687) (lf 891789700019830796) (lf 1515687) (lf 1515687)) (node (lf 140202833862815) (lf 8117288045344570212364) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211535) (lf 8781641055673546145818) (lf 3211535) (lf 3211535))) (node (node (lf 12416393365) (lf 8264852997332330070040) (lf 12416393365) (lf 12416393365)) (node (lf 139101174472877) (lf 891811142845382682) (lf 139101174472877) (lf 139101174472877)) (node (lf 7449960491) (lf 999880487445102606) (lf 7449960491) (lf 7449960491)) (node (lf 3326269) (lf 130849266024484) (lf 3326269) (lf 3326269))) (node (node (lf 1318945) (lf 8855193846986918133790) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 936845484885434416) (lf 6912925767) (lf 6912925767)) (node (lf 1728691) (lf 1071971067906097166) (lf 1728691) (lf 1728691)) (node (lf 3359103) (lf 122053039210538) (lf 3359103) (lf 3359103))) (node (node (lf 10994736881380117200906) (lf 8855401021365870575662) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14765670548) (lf 135803645558864) (lf 14765670548) (lf 14765670548)) (node (lf 140203773386943) (lf 936830093601931284) (lf 140203773386943) (lf 140203773386943)) (node (lf 1008893187278503966) (lf 8781650087062056714310) (lf 1008893187278503966) (lf 1008893187278503966))))) (node (node (node (node (lf 1138823) (lf 1008905281906409524) (lf 9445804943405474496604) (lf 1138823)) (node (lf 104465417232550) (lf 8265105220901695832128) (lf 104465417232550) (lf 104465417232550)) (node (lf 794649) (lf 140749501890668) (lf 794649) (lf 794649)) (node (lf 70926889394241) (lf 720660610022637594) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1543675923) (lf 139649520631934) (lf 1543675923) (lf 1543675923)) (node (lf 3825541145) (lf 12012781582) (lf 3825541145) (lf 3825541145)) (node (lf 8657838173) (lf 1071933684510441484) (lf 8657838173) (lf 8657838173)) (node (lf 3178785) (lf 936836688792338464) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 9150666008041444212760) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575599) (lf 936847139521822752) (lf 12953575599) (lf 12953575599)) (node (lf 110621361578709332299202606) (lf 999887084514967566) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3162451) (lf 1071965570347876388) (lf 3162451) (lf 3162451))) (node (node (lf 88521223381137) (lf 1008900885806055464) (lf 88521223381137) (lf 88521223381137)) (node (lf 1925339) (lf 1153018270221000752) (lf 1925339) (lf 1925339)) (node (lf 8523833435) (lf 720657307058569236) (lf 8523833435) (lf 8523833435)) (node (lf 105562781081664) (lf 936845486764720176) (lf 105562781081664) (lf 105562781081664)))) (node (node (node (lf 13355901063) (lf 1117015862219309152) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607917) (lf 9371954913417183887446) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070875) (lf 1152998479010840588) (lf 14967070875) (lf 14967070875)) (node (lf 141304224751809) (lf 1153006175592464410) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10268876947) (lf 864793392700719162) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550665770) (lf 135804584968206) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890896033) (lf 9445579719443640451084) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162411) (lf 8117414157129253093408) (lf 3162411) (lf 3162411))) (node (node (lf 6936696433977169445004) (lf 105564660269120) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 70922862534689) (lf 108863664209956) (lf 70922862534689) (lf 70922862534689)) (node (lf 9372022478413690945710) (lf 122052099260430) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3178861) (lf 891809487940616234) (lf 3178861) (lf 3178861))) (node (node (lf 2885984291) (lf 864793394579767354) (lf 2885984291) (lf 2885984291)) (node (lf 14966989007) (lf 1071960077420576828) (lf 14966989007) (lf 14966989007)) (node (lf 68727329366109) (lf 936830091722571796) (lf 68727329366109) (lf 68727329366109)) (node (lf 1080947482781679640) (lf 891816087560699964) (lf 1080947482781679640) (lf 1080947482781679640)))) (node (node (node (lf 1155211) (lf 1143997877900525592) (lf 1155211) (lf 1155211)) (node (lf 31339638464533) (lf 806225706555179020) (lf 31339638464533) (lf 31339638464533)) (node (lf 1826911) (lf 7305604284502109274124) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 8117459189826991996954) (lf 3227907) (lf 3227907))) (node (node (lf 10671546503) (lf 1135039057157390448) (lf 10671546503) (lf 10671546503)) (node (lf 1423172670715281460) (lf 990890334245060628) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1892521) (lf 999876090338721804) (lf 1892521) (lf 1892521)) (node (lf 3408183) (lf 8191345248612301635616) (lf 3408183) (lf 3408183))) (node (node (lf 88521357615255) (lf 1008923974744932438) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197695649) (lf 135803645329450) (lf 141300197695649) (lf 141300197695649)) (node (lf 141303419363505) (lf 103361341259790) (lf 141303419363505) (lf 141303419363505)) (node (lf 3252619) (lf 108858899480618) (lf 3252619) (lf 3252619))) (node (node (lf 15503581351) (lf 1144037462198173792) (lf 15503581351) (lf 15503581351)) (node (lf 1080987069898670224) (lf 1071965574978715718) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 115457138711704186634616894) (lf 8191201126827155750932) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (node (lf 136349911965816) (lf 1153024867290677308) (lf 136349911965816) (lf 136349911965816)))) (node (node (node (lf 9961593097067773902854) (lf 963857191340261406) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1466535) (lf 990890333708189708) (lf 1466535) (lf 1466535)) (node (lf 9371954918371161194654) (lf 9445453618654073847820) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326223) (lf 9445732849527552720922) (lf 3326223) (lf 3326223))) (node (node (lf 32437673615379) (lf 864785696656195608) (lf 32437673615379) (lf 32437673615379)) (node (lf 7084401006900703232156) (lf 1112503467505221658) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68727060930667) (lf 720660604922314766) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 990888681219162148) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293657) (lf 1116987276192055326) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457663250566) (lf 990890336124108848) (lf 126457663250566) (lf 126457663250566)) (node (lf 8389566517) (lf 1071977664975962126) (lf 8389566517) (lf 8389566517)) (node (lf 3539327) (lf 1153052355081388074) (lf 3539327) (lf 3539327))) (node (node (lf 103365905588364) (lf 9371954891426951331886) (lf 103365905588364) (lf 103365905588364)) (node (lf 6376054807) (lf 1153035865829670992) (lf 6376054807) (lf 6376054807)) (node (lf 9445881518900173848766) (lf 990873289130475540) (lf 9445881518900173848766) (lf 9445881518900173848766)) (node (lf 1144001176099864606) (lf 9445804931310846591046) (lf 1144001176099864606) (lf 1144001176099864606)))))) (node (node (node (node (node (lf 155653) (lf 105564660129856) (lf 999913473734066256) (lf 155653)) (node (lf 61026184060971) (lf 8265006135112823734324) (lf 61026184060971) (lf 61026184060971)) (node (lf 1108007568553951382) (lf 1071977664975962163) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70927023841377) (lf 1071938082557493268) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 11879456909) (lf 783718703803252776) (lf 11879456909) (lf 11879456909)) (node (lf 1368215) (lf 98415686811660) (lf 1368215) (lf 1368215)) (node (lf 6510338141) (lf 999876089398722572) (lf 6510338141) (lf 6510338141)) (node (lf 3277077) (lf 792721498568949792) (lf 3277077) (lf 3277077))) (node (node (lf 10404369013426501148682) (lf 1135001674298916888) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 9298023808193998979228) (lf 1071955127940530202) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1957999) (lf 999883785980035086) (lf 1957999) (lf 1957999)) (node (lf 3490121) (lf 891816085010481188) (lf 3490121) (lf 3490121))) (node (node (lf 10625756967207516225560) (lf 6862999530218191224862) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 647235) (lf 1112511165563125808) (lf 647235) (lf 647235)) (node (lf 2089207) (lf 130849266565134) (lf 2089207) (lf 2089207)) (node (lf 10470121539) (lf 846773494217146416) (lf 10470121539) (lf 10470121539)))) (node (node (node (lf 89070240874630) (lf 1080969473014235200) (lf 89070240874630) (lf 89070240874630)) (node (lf 1450033) (lf 9298167925027583557696) (lf 1450033) (lf 1450033)) (node (lf 6376104027) (lf 720652908340822028) (lf 6376104027) (lf 6376104027)) (node (lf 141304359002361) (lf 990876586591158298) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 10403111059) (lf 1035923581471342638) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 108856349188110) (lf 16711622837) (lf 16711622837)) (node (lf 8657838161) (lf 8117360102938608271372) (lf 8657838161) (lf 8657838161)) (node (lf 3326241) (lf 1153009474127347744) (lf 3326241) (lf 3326241))) (node (node (lf 121508719730843) (lf 864778000343236638) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 999887084515123232) (lf 17114325179) (lf 17114325179)) (node (lf 132507192058031) (lf 108856349065230) (lf 132507192058031) (lf 132507192058031)) (node (lf 3244381) (lf 1071971067906097188) (lf 3244381) (lf 3244381))) (node (node (lf 123708011454621) (lf 963865989312331822) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465223) (lf 936852081955274803) (lf 5436465223) (lf 5436465223)) (node (lf 16980598971) (lf 720657311487754260) (lf 16980598971) (lf 16980598971)) (node (lf 138548129915004) (lf 8781641067768174051376) (lf 138548129915004) (lf 138548129915004)))) (node (node (node (lf 11342651537) (lf 1144046256076603504) (lf 11342651537) (lf 11342651537)) (node (lf 8855301943827497287824) (lf 9298240000213807661152) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1567320846489067610) (lf 7305577262904345001996) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141303956250817) (lf 8191147086930162090010) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 810733705035423890) (lf 1135012668878323776) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 138001528610971) (lf 130849870561294) (lf 138001528610971) (lf 138001528610971)) (node (lf 1153045214564941984) (lf 8781541968785162420236) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326251) (lf 7674737335355692335136) (lf 3326251) (lf 3326251))) (node (node (lf 1302559) (lf 1008901984512376878) (lf 1302559) (lf 1302559)) (node (lf 106115691421873) (lf 122057803939876) (lf 106115691421873) (lf 106115691421873)) (node (lf 70926084202577) (lf 891809487940616206) (lf 70926084202577) (lf 70926084202577)) (node (lf 3342701) (lf 1071953475719790634) (lf 3342701) (lf 3342701))) (node (node (lf 1315073083908046852) (lf 1080969475228827712) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1071978771065200838) (lf 936857586157355078) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 141304224768189) (lf 1153002877057581076) (lf 141304224768189) (lf 141304224768189)) (node (lf 86871888715806) (lf 936852083834486844) (lf 86871888715806) (lf 86871888715806)))) (node (node (node (lf 17985282058) (lf 98966516662324) (lf 17985282058) (lf 17985282058)) (node (lf 846777897163571348) (lf 98415686270988) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 69825364418591) (lf 8781343810401557757964) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178765) (lf 8117504225823265783834) (lf 3178765) (lf 3178765))) (node (node (lf 2214797335) (lf 810733705034629144) (lf 2214797335) (lf 2214797335)) (node (lf 106115557187741) (lf 806232304564568090) (lf 106115557187741) (lf 106115557187741)) (node (lf 16712081577) (lf 9445804899425009385484) (lf 16712081577) (lf 16712081577)) (node (lf 3506491) (lf 9445732852826087604256) (lf 3506491) (lf 3506491))) (node (node (lf 122606218076311) (lf 1135030261869674592) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445602264933595480224) (lf 130849870561322) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141303419117745) (lf 999907975236206606) (lf 141303419117745) (lf 141303419117745)) (node (lf 3506553) (lf 114356457701418) (lf 3506553) (lf 3506553))) (node (node (lf 12416589993) (lf 1144052855360962684) (lf 12416589993) (lf 12416589993)) (node (lf 1794259) (lf 990906273405468723) (lf 1794259) (lf 1794259)) (node (lf 141304358985919) (lf 8117459186528457113620) (lf 141304358985919) (lf 141304358985919)) (node (lf 756691608145297438) (lf 8781587036667273412678) (lf 756691608145297438) (lf 756691608145297438))))) (node (node (node (node (lf 155655) (lf 131952938975299) (lf 1153035862406955088) (lf 155655)) (node (lf 61026049810471) (lf 9150548929844295155764) (lf 61026049810471) (lf 61026049810471)) (node (lf 794711) (lf 135804585082974) (lf 794711) (lf 794711)) (node (lf 70927023808577) (lf 720660605593452570) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 114910844559501) (lf 98967590404148) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362543157) (lf 1071933685114978316) (lf 4362543157) (lf 4362543157)) (node (lf 6510338129) (lf 792710503452721164) (lf 6510338129) (lf 6510338129)) (node (lf 3162395) (lf 990879885126041632) (lf 3162395) (lf 3162395))) (node (node (lf 8043618172539944263818) (lf 9371810764144247308312) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592287) (lf 87964353118240) (lf 4362592287) (lf 4362592287)) (node (lf 69826572574767) (lf 87963346403342) (lf 69826572574767) (lf 69826572574767)) (node (lf 3293515) (lf 103361341259812) (lf 3293515) (lf 3293515))) (node (node (lf 106113677910173) (lf 8265105202209998159902) (lf 106113677910173) (lf 106113677910173)) (node (lf 745539) (lf 135801498075184) (lf 745539) (lf 745539)) (node (lf 8658034805) (lf 693635709294297108) (lf 8658034805) (lf 8658034805)) (node (lf 86871083409438) (lf 8117459201921619902512) (lf 86871083409438) (lf 86871083409438)))) (node (node (node (lf 1105927) (lf 1008923973604081750) (lf 1105927) (lf 1105927)) (node (lf 62126769446953) (lf 9372026958916594040896) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376087579) (lf 846753699786244108) (lf 6376087579) (lf 6376087579)) (node (lf 141304358969585) (lf 792718200034115610) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1220629) (lf 1144009972528431150) (lf 1220629) (lf 1220629)) (node (lf 12416524441) (lf 114354578415630) (lf 12416524441) (lf 12416524441)) (node (lf 123710025212113) (lf 9445525676248111906828) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260709) (lf 8117360113933724549152) (lf 3260709) (lf 3260709))) (node (node (lf 103914654638221) (lf 783718704608559144) (lf 103914654638221) (lf 103914654638221)) (node (lf 9371810785588751483038) (lf 135800424333344) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140203773452463) (lf 7248052238) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162463) (lf 1071977664975962148) (lf 3162463) (lf 3162463))) (node (node (lf 123708011454609) (lf 1144009974407479342) (lf 123708011454609) (lf 123708011454609)) (node (lf 6375989319) (lf 990895284127760444) (lf 6375989319) (lf 6375989319)) (node (lf 16846250171) (lf 846758097832935444) (lf 16846250171) (lf 16846250171)) (node (lf 711652313336627224) (lf 9445732861622180626480) (lf 711652313336627224) (lf 711652313336627224)))) (node (node (node (lf 11275534470) (lf 85772108693528) (lf 11275534470) (lf 11275534470)) (node (lf 417827) (lf 9372081019704308629600) (lf 417827) (lf 417827)) (node (lf 191323345518685) (lf 666609717912698892) (lf 191323345518685) (lf 191323345518685)) (node (lf 9482770506747171700928) (lf 7305757414586021543962) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 2080563219) (lf 1117010364996714582) (lf 2080563219) (lf 2080563219)) (node (lf 1126003273486450842) (lf 806232304161914900) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1892455) (lf 936825695555420172) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 8781541979780278698016) (lf 3309873) (lf 3309873))) (node (node (lf 52229017165847) (lf 1135006072613863476) (lf 52229017165847) (lf 52229017165847)) (node (lf 141300197744801) (lf 130853897093156) (lf 141300197744801) (lf 141300197744801)) (node (lf 70926084186161) (lf 96764271394830) (lf 70926084186161) (lf 70926084186161)) (node (lf 3309935) (lf 999902477677985834) (lf 3309935) (lf 3309935))) (node (node (lf 3154452519) (lf 1008923975818674262) (lf 3154452519) (lf 3154452519)) (node (lf 132506252353743) (lf 999907980940656710) (lf 132506252353743) (lf 132506252353743)) (node (lf 140754468946108) (lf 8117360107336654782484) (lf 140754468946108) (lf 140754468946108)) (node (lf 102265051504698) (lf 990895279363031100) (lf 102265051504698) (lf 102265051504698)))) (node (node (node (lf 85771571798154) (lf 123155772473440) (lf 85771571798154) (lf 85771571798154)) (node (lf 93696104730989123072213014) (lf 846775145632071692) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862871) (lf 6493974566855176880140) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293453) (lf 9445669799132769419290) (lf 3293453) (lf 3293453))) (node (node (lf 10268893333) (lf 1080949682677350424) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021037) (lf 806241100657721370) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315742819) (lf 891794094777597966) (lf 7315742819) (lf 7315742819)) (node (lf 3244349) (lf 114354578341924) (lf 3244349) (lf 3244349))) (node (node (lf 999903581619609754) (lf 1144050655263965304) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 680003) (lf 1112492473865175088) (lf 680003) (lf 680003)) (node (lf 2023635) (lf 990906273405468686) (lf 2023635) (lf 2023635)) (node (lf 3391869) (lf 120953527566378) (lf 3391869) (lf 3391869))) (node (node (lf 10994520702000933650442) (lf 8855301942174068244526) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832787605) (lf 999913478498795600) (lf 14832787605) (lf 14832787605)) (node (lf 140204578824415) (lf 9445624759837960749076) (lf 140204578824415) (lf 140204578824415)) (node (lf 837756401438113822) (lf 8781641079862801956934) (lf 837756401438113822) (lf 837756401438113822))))) (node (node (node (node (lf 548883) (lf 1008901983371526190) (lf 9445732885811436437596) (lf 548883)) (node (lf 61026049777679) (lf 9150666023434607001652) (lf 61026049777679) (lf 61026049777679)) (node (lf 712729) (lf 130849266565171) (lf 712729) (lf 712729)) (node (lf 70926889590881) (lf 7674566195271317061658) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 114910844690577) (lf 131952939237488) (lf 114910844690577) (lf 114910844690577)) (node (lf 4362543145) (lf 135799618306062) (lf 4362543145) (lf 4362543145)) (node (lf 53332689952801) (lf 990868890009813004) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293467) (lf 1153009474127298592) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397517) (lf 9371909843336049639448) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523341883) (lf 891800691847618592) (lf 8523341883) (lf 8523341883)) (node (lf 110621361578709332567834702) (lf 891800691847462926) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3260753) (lf 990900775847247908) (lf 3260753) (lf 3260753))) (node (node (lf 123705863954585) (lf 8855446048566051340318) (lf 123705863954585) (lf 123705863954585)) (node (lf 1794255) (lf 1112519961656279088) (lf 1794255) (lf 1794255)) (node (lf 2056315) (lf 693635713723482132) (lf 2056315) (lf 2056315)) (node (lf 95667176431662) (lf 9445624775231123537968) (lf 95667176431662) (lf 95667176431662)))) (node (node (node (lf 1237127) (lf 1035951068926492768) (lf 1237127) (lf 1237127)) (node (lf 132503030849709) (lf 8855446079352376918102) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853147) (lf 999876089398542348) (lf 14832853147) (lf 14832853147)) (node (lf 141304358904001) (lf 999883785980166170) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1243022086067363858) (lf 1008905282241953844) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 33539064422427) (lf 120958292295694) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025113761) (lf 8191201122429109239820) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408169) (lf 9445525687243228184608) (lf 3408169) (lf 3408169))) (node (node (lf 121506572181645) (lf 95669055619118) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221944865) (lf 12012830756) (lf 35738221944865) (lf 35738221944865)) (node (lf 8855513644349823500462) (lf 108856349114382) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3318163) (lf 140746079174692) (lf 3318163) (lf 3318163))) (node (node (lf 8265006124671624741008) (lf 1008905284121002036) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6375989263) (lf 103366106382396) (lf 6375989263) (lf 6375989263)) (node (lf 70926889492573) (lf 81371108507668) (lf 70926889492573) (lf 70926889492573)) (node (lf 864774700667502616) (lf 7674737350748855124028) (lf 864774700667502616) (lf 864774700667502616)))) (node (node (node (lf 122891) (lf 1008889889079164952) (lf 122891) (lf 122891)) (node (lf 1466531) (lf 9372081032898448162936) (lf 1466531) (lf 1466531)) (node (lf 139103322218653) (lf 693631310845132812) (lf 139103322218653) (lf 139103322218653)) (node (lf 9482761497348356702400) (lf 8781496940485470027802) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 14429659287) (lf 1135030261064368224) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311931) (lf 846775146168942612) (lf 68723839311931) (lf 68723839311931)) (node (lf 1108016365720617126) (lf 990868891083964428) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424565) (lf 936836690671697952) (lf 3424565) (lf 3424565))) (node (node (lf 34636696870927) (lf 1080969474155085888) (lf 34636696870927) (lf 34636696870927)) (node (lf 141300197728417) (lf 108863664209962) (lf 141300197728417) (lf 141300197728417)) (node (lf 16175194321) (lf 936852081955274766) (lf 16175194321) (lf 16175194321)) (node (lf 3391859) (lf 936857579513495594) (lf 3391859) (lf 3391859))) (node (node (lf 11342766215) (lf 1035951071141085280) (lf 11342766215) (lf 11342766215)) (node (lf 131956429430990) (lf 108863664521286) (lf 131956429430990) (lf 131956429430990)) (node (lf 70927023726687) (lf 9445525680646158417940) (lf 70927023726687) (lf 70927023726687)) (node (lf 123155772080195) (lf 8781650081564498575420) (lf 123155772080195) (lf 123155772080195)))) (node (node (node (lf 43432789794823) (lf 810734804009386014) (lf 43432789794823) (lf 43432789794823)) (node (lf 1515671) (lf 1112497969007476748) (lf 1515671) (lf 1515671)) (node (lf 140202699579551) (lf 8191075021639542636556) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244303) (lf 9445723842328297963546) (lf 3244303) (lf 3244303))) (node (node (lf 12416458905) (lf 774711505085333528) (lf 12416458905) (lf 12416458905)) (node (lf 139101174472861) (lf 936833390257528858) (lf 139101174472861) (lf 139101174472861)) (node (lf 8255266859) (lf 81371108376590) (lf 8255266859) (lf 8255266859)) (node (lf 3350935) (lf 846773490995822628) (lf 3350935) (lf 3350935))) (node (node (lf 35736342749209) (lf 783720903766032414) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217821735768159698950) (lf 936847140595564592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 137455463973042) (lf 1153035862406725646) (lf 137455463973042) (lf 137455463973042)) (node (lf 3383707) (lf 1071978764487606314) (lf 3383707) (lf 3383707))) (node (node (lf 103915728511117) (lf 8855446057362144362542) (lf 103915728511117) (lf 103915728511117)) (node (lf 1761367) (lf 1071971067906097203) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106334) (lf 8781587009179482718228) (lf 9445881521099734106334) (lf 9445881521099734106334)) (node (lf 1080950781316562974) (lf 9445732873716808532038) (lf 1080950781316562974) (lf 1080950781316562974))))) (node (node (node (node (lf 1204359) (lf 864793392365174842) (lf 1071978764487721054) (lf 1204359)) (node (lf 130853696299174) (lf 9150548936441364922432) (lf 130853696299174) (lf 130853696299174)) (node (lf 8120967193) (lf 140754065293420) (lf 8120967193) (lf 8120967193)) (node (lf 70926621089857) (lf 8781370839695903424538) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 1812111379) (lf 837765197866680366) (lf 1812111379) (lf 1812111379)) (node (lf 8120639513) (lf 12012830734) (lf 8120639513) (lf 8120639513)) (node (lf 6510321697) (lf 1152998479011069964) (lf 6510321697) (lf 6510321697)) (node (lf 3211553) (lf 990879885126090784) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186389) (lf 756691609286148126) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575583) (lf 1112503467907874848) (lf 12953575583) (lf 12953575583)) (node (lf 110621361574202983892762670) (lf 87968178241550) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3178841) (lf 1153030364848504868) (lf 3178841) (lf 3178841))) (node (node (lf 106113677893785) (lf 7896071247040891846696) (lf 106113677893785) (lf 106113677893785)) (node (lf 1794187) (lf 1153057306105086000) (lf 1794187) (lf 1794187)) (node (lf 8523833403) (lf 6493974571253223391252) (lf 8523833403) (lf 8523833403)) (node (lf 117657408987222) (lf 8781587024572645507120) (lf 117657408987222) (lf 117657408987222)))) (node (node (node (lf 13356032135) (lf 1135030260728823904) (lf 13356032135) (lf 13356032135)) (node (lf 132503030833297) (lf 9150666042126304673878) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569883) (lf 5682263784414951669772) (lf 14698569883) (lf 14698569883)) (node (lf 141304224686305) (lf 6936768489915630878746) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12147925139) (lf 1008908580776837178) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550665754) (lf 12013371406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474209) (lf 7674737324360576057356) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195179) (lf 8191201133424225517600) (lf 3195179) (lf 3195179))) (node (node (lf 8117288054694580748428) (lf 123156846313568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 70922862469153) (lf 135802974158884) (lf 70922862469153) (lf 70922862469153)) (node (lf 1974385) (lf 7248101390) (lf 1974385) (lf 1974385)) (node (lf 3195245) (lf 936845484885409834) (lf 3195245) (lf 3195245))) (node (node (lf 2886000675) (lf 1080966176693944378) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 1153024867290284083) (lf 16040730831) (lf 16040730831)) (node (lf 68726792364093) (lf 990873288056324116) (lf 68726792364093) (lf 68726792364093)) (node (lf 1080947480969371672) (lf 8781541995173441486908) (lf 1080947480969371672) (lf 1080947480969371672)))) (node (node (node (lf 1269899) (lf 86871888756766) (lf 1269899) (lf 1269899)) (node (lf 33538661720085) (lf 806229005090111500) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701911) (lf 7674539165976971395084) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293443) (lf 8191246166121964421146) (lf 3293443) (lf 3293443))) (node (node (lf 14429708439) (lf 1144046256412147824) (lf 14429708439) (lf 14429708439)) (node (lf 1423205656265465914) (lf 98416223682580) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16175128745) (lf 8781650055176219508748) (lf 16175128745) (lf 16175128745)) (node (lf 3424567) (lf 990879886200242208) (lf 3424567) (lf 3424567))) (node (node (lf 105014166282395) (lf 1080981568782991446) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197630113) (lf 120958292295722) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507191877809) (lf 1071960072789655566) (lf 132507191877809) (lf 132507191877809)) (node (lf 3375481) (lf 1071965570347876394) (lf 3375481) (lf 3375481))) (node (node (lf 1384489) (lf 1117024660526923888) (lf 1384489) (lf 1384489)) (node (lf 131956429430928) (lf 1112519963132674118) (lf 131956429430928) (lf 131956429430928)) (node (lf 115457138711701987074490430) (lf 846758101054357524) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (node (lf 138548935098379) (lf 9445804925813288452156) (lf 138548935098379) (lf 138548935098379)))) (node (node (node (lf 9961593105863866925062) (lf 1008893187614048286) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466519) (lf 1112510063635562508) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161129118) (lf 792710503452672012) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3391763) (lf 1071941381092376602) (lf 3391763) (lf 3391763))) (node (node (lf 50029859659795) (lf 963864888458526744) (lf 50029859659795) (lf 50029859659795)) (node (lf 9298023808194401697964) (lf 990890334647713818) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 200118633341034) (lf 84665214124046) (lf 200118633341034) (lf 200118633341034)) (node (lf 3162439) (lf 999895880608120868) (lf 3162439) (lf 3162439))) (node (node (lf 1297071879269629976) (lf 1144008873956327454) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 126458200121478) (lf 1112510066051481648) (lf 126458200121478) (lf 126458200121478)) (node (lf 991351) (lf 1153042459476590606) (lf 991351) (lf 991351)) (node (lf 3211649) (lf 7305757426680649449520) (lf 3211649) (lf 3211649))) (node (node (lf 12617883788) (lf 9150666020136072118318) (lf 12617883788) (lf 12617883788)) (node (lf 122609976631495) (lf 1153057308252569680) (lf 122609976631495) (lf 122609976631495)) (node (lf 9408965512754617893054) (lf 8781641052375011262484) (lf 9408965512754617893054) (lf 9408965512754617893054)) (node (lf 94569275416616) (lf 8191345275000580702288) (lf 94569275416616) (lf 94569275416616)))))) (node (node (node (node (node (lf 286725) (lf 123156846174304) (lf 8781650092559614853200) (lf 286725)) (node (lf 34637904994319) (lf 9298023803242437673012) (lf 34637904994319) (lf 34637904994319)) (node (lf 1108003719927611542) (lf 1071977669606621276) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70927023841345) (lf 1153002877058121748) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 14026940557) (lf 864783497096069160) (lf 14026940557) (lf 14026940557)) (node (lf 2023591) (lf 135799082156044) (lf 2023591) (lf 2023591)) (node (lf 53332690051153) (lf 76973061996556) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293461) (lf 846764694902702112) (lf 3293461) (lf 3293461))) (node (node (lf 10404369013426299748362) (lf 1144008873553674264) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1564735) (lf 1153019921233346586) (lf 1564735) (lf 1564735)) (node (lf 69826572574827) (lf 84669643309070) (lf 69826572574827) (lf 69826572574827)) (node (lf 3162443) (lf 936852081955274788) (lf 3162443) (lf 3162443))) (node (node (lf 1297089473536073752) (lf 7896017198347805163550) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 745551) (lf 96764271419440) (lf 745551) (lf 745551)) (node (lf 2023655) (lf 140746079174670) (lf 2023655) (lf 2023655)) (node (lf 105562444947520) (lf 8781496952580097933360) (lf 105562444947520) (lf 105562444947520)))) (node (node (node (lf 1409392645) (lf 1116998270033264704) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622121) (lf 9371954901322555981888) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869907) (lf 76968229978124) (lf 6241869907) (lf 6241869907)) (node (lf 141304359002353) (lf 84669643391002) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14161207443) (lf 1080959577745129518) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 108863664209934) (lf 12953526441) (lf 12953526441)) (node (lf 6510223393) (lf 8191147079233580695564) (lf 6510223393) (lf 6510223393)) (node (lf 3178789) (lf 6936768493214165762080) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 1008893188419354654) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819226783) (lf 999897534305124384) (lf 12819226783) (lf 12819226783)) (node (lf 140203907735759) (lf 114354578292750) (lf 140203907735759) (lf 140203907735759)) (node (lf 3277149) (lf 1153035862406725668) (lf 3277149) (lf 3277149))) (node (node (lf 106113677861009) (lf 1008901985586118702) (lf 106113677861009) (lf 106113677861009)) (node (lf 6376005711) (lf 936852088599216188) (lf 6376005711) (lf 6376005711)) (node (lf 17114816747) (lf 8781370836397368541204) (lf 17114816747) (lf 17114816747)) (node (lf 138548129792067) (lf 9445723854422925869104) (lf 138548129792067) (lf 138548129792067)))) (node (node (node (lf 92369178460294) (lf 1135043454868357240) (lf 92369178460294) (lf 92369178460294)) (node (lf 8855301943827363070096) (lf 9372026976508780085344) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 191321466445914) (lf 7674512144379207122956) (lf 191321466445914) (lf 191321466445914)) (node (lf 141303956119745) (lf 792718204060696602) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1237015) (lf 1144019868133081152) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 135805658841102) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9445746397716005126304) (lf 9445624755439914237964) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178801) (lf 8117459193125526880288) (lf 3178801) (lf 3178801))) (node (node (lf 18144022454287) (lf 1080959578550435886) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115691421857) (lf 12013371428) (lf 106115691421857) (lf 106115691421857)) (node (lf 70926084202545) (lf 936845484885409806) (lf 70926084202545) (lf 70926084202545)) (node (lf 3162479) (lf 1153018270220419114) (lf 3162479) (lf 3162479))) (node (node (lf 1315079680977813508) (lf 1116998272247857216) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1712209) (lf 1112503470458011718) (lf 1712209) (lf 1712209)) (node (lf 139105067049149) (lf 6936768486617095995412) (lf 139105067049149) (lf 139105067049149)) (node (lf 11544002699) (lf 8781587031169715273788) (lf 11544002699) (lf 11544002699)))) (node (node (node (lf 147335430619140) (lf 102265051545658) (lf 147335430619140) (lf 147335430619140)) (node (lf 103366442524850) (lf 135799081615372) (lf 103366442524850) (lf 103366442524850)) (node (lf 105785658228184424664186958) (lf 9445426597056309575692) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3195149) (lf 8191291202118238208026) (lf 3195149) (lf 3195149))) (node (node (lf 2214797333) (lf 864776900563173400) (lf 2214797333) (lf 2214797333)) (node (lf 139101174472891) (lf 1112477079225761818) (lf 139101174472891) (lf 139101174472891)) (node (lf 136355549855912) (lf 720657306387382286) (lf 136355549855912) (lf 136355549855912)) (node (lf 3522875) (lf 1071944679627259936) (lf 3522875) (lf 3522875))) (node (node (lf 122608365592731) (lf 1144037461124431968) (lf 122608365592731) (lf 122608365592731)) (node (lf 9445602264933327044768) (lf 135805658841130) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153054011731607728) (lf 108858899480590) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3187075) (lf 1071971067906097194) (lf 3187075) (lf 3187075))) (node (node (lf 1450153) (lf 8855247898978539700270) (lf 1450153) (lf 1450153)) (node (lf 1728659) (lf 990906279244038224) (lf 1728659) (lf 1728659)) (node (lf 141304358887647) (lf 8191246162823429537812) (lf 141304358887647) (lf 141304358887647)) (node (lf 94568604327966) (lf 9445669823322025230406) (lf 94568604327966) (lf 94568604327966))))) (node (node (node (node (lf 286727) (lf 138550008963196) (lf 9445804936808404729936) (lf 286727)) (node (lf 34637770743823) (lf 9298122882434240004148) (lf 34637770743823) (lf 34637770743823)) (node (lf 8120967255) (lf 1071978769118249054) (lf 8120967255) (lf 8120967255)) (node (lf 70927023743041) (lf 6493974574551758274586) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11879587985) (lf 105564660170816) (lf 11879587985) (lf 11879587985)) (node (lf 3825639465) (lf 1112519959240359948) (lf 3825639465) (lf 3825639465)) (node (lf 8657838175) (lf 846753699786473484) (lf 8657838175) (lf 8657838175)) (node (lf 3195163) (lf 999887084515000352) (lf 3195163) (lf 3195163))) (node (node (lf 8043618171440365453450) (lf 8265105198911463276568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523358271) (lf 98417028448288) (lf 8523358271) (lf 8523358271)) (node (lf 69826438324327) (lf 87963749056526) (lf 69826438324327) (lf 69826438324327)) (node (lf 3342667) (lf 1071960072789655588) (lf 3342667) (lf 3342667))) (node (node (lf 123705863954589) (lf 8486466131094915432478) (lf 123705863954589) (lf 123705863954589)) (node (lf 876611) (lf 1071953475719815216) (lf 876611) (lf 876611)) (node (lf 13872528070710259515448) (lf 6493947549655459119124) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 86871082819614) (lf 8191246178216592326704) (lf 86871082819614) (lf 86871082819614)))) (node (node (node (lf 1543626759) (lf 1080981565829988363) (lf 1543626759) (lf 1543626759)) (node (lf 1369129474381430824) (lf 9298276011418640646208) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967087323) (lf 891789696731037708) (lf 14967087323) (lf 14967087323)) (node (lf 141304358969569) (lf 891797393312661530) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 29138736029715) (lf 837768496401563700) (lf 29138736029715) (lf 29138736029715)) (node (lf 16711622825) (lf 114361222430734) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490653) (lf 7305757406889440149516) (lf 141302345490653) (lf 141302345490653)) (node (lf 3309861) (lf 8191147090228696973344) (lf 3309861) (lf 3309861))) (node (node (lf 121506840682637) (lf 864783497901375528) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 1071944679626792992) (lf 1581121) (lf 1581121)) (node (lf 131407143362735) (lf 130849265975310) (lf 131407143362735) (lf 131407143362735)) (node (lf 3211615) (lf 122053039210532) (lf 3211615) (lf 3211615))) (node (node (lf 8264866511433774596240) (lf 837768498280611892) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7449731143) (lf 1112510066856788028) (lf 7449731143) (lf 7449731143)) (node (lf 9372081034554964132026) (lf 891794094777729044) (lf 9372081034554964132026) (lf 9372081034554964132026)) (node (lf 94568201674776) (lf 1071953475720282160) (lf 94568201674776) (lf 94568201674776)))) (node (node (node (lf 11275534480) (lf 94568201715736) (lf 11275534480) (lf 11275534480)) (node (lf 417811) (lf 9298276037806919712880) (lf 417811) (lf 417811)) (node (lf 15101305051) (lf 8781316788803793485836) (lf 15101305051) (lf 15101305051)) (node (lf 9482770506747171569856) (lf 7674692296060883664922) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10268893331) (lf 1135024763506229334) (lf 10268893331) (lf 10268893331)) (node (lf 1126004372998078618) (lf 98416223092756) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911047) (lf 8781587004781436207116) (lf 16040911047) (lf 16040911047)) (node (lf 3326257) (lf 9445624766435030515744) (lf 3326257) (lf 3326257))) (node (node (lf 34636831121423) (lf 864793393506025530) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557171361) (lf 140749501890596) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129722499121) (lf 1071953475719790606) (lf 62129722499121) (lf 62129722499121)) (node (lf 3342703) (lf 103361341259818) (lf 3342703) (lf 3342703))) (node (node (lf 6912548903) (lf 1080981569856733270) (lf 6912548903) (lf 6912548903)) (node (lf 123709085573265) (lf 999907976914124870) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104999932092) (lf 8191147083631627206676) (lf 139104999932092) (lf 139104999932092)) (node (lf 105563586388032) (lf 8781641074365243818044) (lf 105563586388032) (lf 105563586388032)))) (node (node (node (lf 94567664820362) (lf 138548935262332) (lf 94567664820362) (lf 94567664820362)) (node (lf 1515699) (lf 891789696731340812) (lf 1515699) (lf 1515699)) (node (lf 123710025162911) (lf 7305631306099873546252) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326221) (lf 8191345245313766752282) (lf 3326221) (lf 3326221))) (node (node (lf 10805780631) (lf 1116978479696379928) (lf 10805780631) (lf 10805780631)) (node (lf 106115557138605) (lf 1112485875318915098) (lf 106115557138605) (lf 106115557138605)) (node (lf 8255283307) (lf 936830091722391566) (lf 8255283307) (lf 8255283307)) (node (lf 3277117) (lf 120952453414948) (lf 3277117) (lf 3277117))) (node (node (lf 999903581619609750) (lf 6420223629252828135454) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 811075) (lf 891811144321777712) (lf 811075) (lf 811075)) (node (lf 2056403) (lf 999913472794427406) (lf 2056403) (lf 2056403)) (node (lf 3416479) (lf 1071977664975962154) (lf 3416479) (lf 3416479))) (node (node (lf 10994736874783047434250) (lf 9298023799943902789678) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728661) (lf 1112511167710609488) (lf 1728661) (lf 1728661)) (node (lf 140204578824383) (lf 8117504222524730900500) (lf 140204578824383) (lf 140204578824383)) (node (lf 864777999202385950) (lf 9445723866517553774662) (lf 864777999202385950) (lf 864777999202385950))))) (node (node (node (node (lf 548899) (lf 1080959577409585198) (lf 1071977664976093276) (lf 548899)) (node (lf 131403519221927) (lf 8265006138411358617658) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120885273) (lf 130853897093228) (lf 8120885273) (lf 8120885273)) (node (lf 70926889590849) (lf 8117288053041151606810) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 936845490254913676) (lf 136350985748600) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4362543129) (lf 98416625664014) (lf 4362543129) (lf 4362543129)) (node (lf 70925010329633) (lf 999876089398771724) (lf 70925010329633) (lf 70925010329633)) (node (lf 3326235) (lf 792721498568998944) (lf 3326235) (lf 3326235))) (node (node (lf 103914654638235) (lf 8855446045267516456984) (lf 103914654638235) (lf 103914654638235)) (node (lf 8523341871) (lf 891811143248035872) (lf 8523341871) (lf 8523341871)) (node (lf 110620845065368920025317422) (lf 936836688792256526) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3293521) (lf 999907975236206628) (lf 3293521) (lf 3293521))) (node (node (lf 106113677910161) (lf 9150593953745941037086) (lf 106113677910161) (lf 106113677910161)) (node (lf 1925327) (lf 1153018270220443696) (lf 1925327) (lf 1925327)) (node (lf 8523849851) (lf 8781343814799604269076) (lf 8523849851) (lf 8523849851)) (node (lf 98965711314996) (lf 8117504237917893689392) (lf 98965711314996) (lf 98965711314996)))) (node (node (node (lf 1368199) (lf 1080987063388209163) (lf 1368199) (lf 1368199)) (node (lf 97318390276241) (lf 9150593984532266614870) (lf 97318390276241) (lf 97318390276241)) (node (lf 14967070931) (lf 76973061816332) (lf 14967070931) (lf 14967070931)) (node (lf 141304224751857) (lf 84669643440154) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1243022085866012676) (lf 1080962876280012852) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 34638576050203) (lf 135804450734094) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345490593) (lf 846753703007846412) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424553) (lf 7305757417884556427296) (lf 3424553) (lf 3424553))) (node (node (lf 121508719730837) (lf 98967590502452) (lf 121508719730837) (lf 121508719730837)) (node (lf 70922862567473) (lf 98418102239268) (lf 70922862567473) (lf 70922862567473)) (node (lf 9372026984762365821102) (lf 114354578341902) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3342687) (lf 1153052355081388068) (lf 3342687) (lf 3342687))) (node (node (lf 8265006124671490523280) (lf 1116991675178090548) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7449731087) (lf 135802303381564) (lf 7449731087) (lf 7449731087)) (node (lf 70926889492541) (lf 1071938082556903444) (lf 70926889492541) (lf 70926889492541)) (node (lf 963853892469833752) (lf 8117459208518689669180) (lf 963853892469833752) (lf 963853892469833752)))) (node (node (node (lf 221195) (lf 1080947483117223960) (lf 221195) (lf 221195)) (node (lf 1466515) (lf 98415686041612) (lf 1466515) (lf 1466515)) (node (lf 16980353181) (lf 693631311247785996) (lf 16980353181) (lf 16980353181)) (node (lf 3162371) (lf 9445579727140221845530) (lf 3162371) (lf 3162371))) (node (node (lf 10671546515) (lf 1144037460319125600) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860085) (lf 936847138716516372) (lf 68723570860085) (lf 68723570860085)) (node (lf 1974503) (lf 8781641047976964751372) (lf 1974503) (lf 1974503)) (node (lf 3473717) (lf 8781587015776552484896) (lf 3473717) (lf 3473717))) (node (node (lf 52228882915343) (lf 1116998271174115392) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115288670369) (lf 135802974158890) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175194289) (lf 990895278289027086) (lf 16175194289) (lf 16175194289)) (node (lf 3424627) (lf 990900775847247914) (lf 3424627) (lf 3424627))) (node (node (lf 15503532199) (lf 1080987067414872160) (lf 15503532199) (lf 15503532199)) (node (lf 123159329751184) (lf 108859637989446) (lf 123159329751184) (lf 123159329751184)) (node (lf 115457138711704186634747998) (lf 7305757411287486660628) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (node (lf 131951865454704) (lf 9445732868219250393148) (lf 131951865454704) (lf 131951865454704)))) (node (node (node (lf 43433863667727) (lf 837756401773658142) (lf 43433863667727) (lf 43433863667727)) (node (lf 2023609) (lf 936847138179645452) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161194702) (lf 720652913441243148) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260687) (lf 999883786920116250) (lf 3260687) (lf 3260687))) (node (node (lf 828750302635278484) (lf 8264898033328603856920) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103915996946589) (lf 936847139119169562) (lf 103915996946589) (lf 103915996946589)) (node (lf 16846282987) (lf 1071938082556772366) (lf 16846282987) (lf 16846282987)) (node (lf 3375425) (lf 891809487940616228) (lf 3375425) (lf 3375425))) (node (node (lf 53328528793625) (lf 963864888861179934) (lf 53328528793625) (lf 53328528793625)) (node (lf 126458200178887) (lf 936845487502917680) (lf 126458200178887) (lf 126458200178887)) (node (lf 8389599349) (lf 999920069864292366) (lf 8389599349) (lf 8389599349)) (node (lf 3408255) (lf 130849266565162) (lf 3408255) (lf 3408255))) (node (node (lf 12617908397) (lf 9150593962542034059310) (lf 12617908397) (lf 12617908397)) (node (lf 6376054867) (lf 1071971072536854608) (lf 6376054867) (lf 6376054867)) (node (lf 9445881521099734106302) (lf 9445669795834234535956) (lf 9445881521099734106302) (lf 9445881521099734106302)) (node (lf 1116979578335592478) (lf 1071965570348187718) (lf 1116979578335592478) (lf 1116979578335592478))))) (node (node (node (node (lf 1335431) (lf 1008908580441292858) (lf 1153043558988349534) (lf 1335431)) (node (lf 130854635831471) (lf 9371909865326282195008) (lf 130854635831471) (lf 130854635831471)) (node (lf 991257) (lf 1153057310265835630) (lf 991257) (lf 991257)) (node (lf 70926620958785) (lf 792718200034066458) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 82814444134824463330082835) (lf 864786795630952494) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526453) (lf 16576233486) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313297) (lf 6936768482219049484300) (lf 70925010313297) (lf 70925010313297)) (node (lf 3244321) (lf 999887084515049504) (lf 3244321) (lf 3244321))) (node (node (lf 121506572230805) (lf 94568604467230) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114341567) (lf 990879885126164512) (lf 17114341567) (lf 17114341567)) (node (lf 140203907735787) (lf 1071944679626637326) (lf 140203907735787) (lf 140203907735787)) (node (lf 3227993) (lf 990906273405468708) (lf 3227993) (lf 3227993))) (node (node (lf 123705863938201) (lf 8265105207707556298792) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925259) (lf 891816085010481203) (lf 1925259) (lf 1925259)) (node (lf 17114833147) (lf 7305631310497920057364) (lf 17114833147) (lf 17114833147)) (node (lf 123154967126112) (lf 9445669811227397324848) (lf 123154967126112) (lf 123154967126112)))) (node (node (node (lf 10268844167) (lf 1144037459983581280) (lf 10268844167) (lf 10268844167)) (node (lf 7084346957107568115856) (lf 9372026971011221946454) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16846119067) (lf 666609713080860684) (lf 16846119067) (lf 16846119067)) (node (lf 141304224686273) (lf 7305703371390492999706) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 99516339658901) (lf 1135009370343440442) (lf 99516339658901) (lf 99516339658901)) (node (lf 105016045559963) (lf 16576774158) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345375905) (lf 8117459182130410602508) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244331) (lf 846764698124124192) (lf 3244331) (lf 3244331))) (node (node (lf 8117414157133615939732) (lf 131952939335792) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268288241712) (lf 114361222430756) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70926084202605) (lf 130849266024462) (lf 70926084202605) (lf 70926084202605)) (node (lf 3244397) (lf 990888681219162154) (lf 3244397) (lf 3244397))) (node (node (lf 11946737827) (lf 1135009372222488634) (lf 11946737827) (lf 11946737827)) (node (lf 14966972615) (lf 1153024870713393212) (lf 14966972615) (lf 14966972615)) (node (lf 114852675792889672658419772) (lf 999880487445282836) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (node (lf 1116976279800709144) (lf 9445624781828193304636) (lf 1116976279800709144) (lf 1116976279800709144)))) (node (node (node (lf 1155085) (lf 92369446895656) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 806232303625043980) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332690001951) (lf 8117261023746805940236) (lf 53332690001951) (lf 53332690001951)) (node (lf 3318163) (lf 891797395863027738) (lf 3318163) (lf 3318163))) (node (node (lf 14429642887) (lf 711654513232298008) (lf 14429642887) (lf 14429642887)) (node (lf 1423205656064114740) (lf 135799619026964) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 2040049) (lf 9445732841830971326476) (lf 2040049) (lf 2040049)) (node (lf 3359035) (lf 8781641058972081029152) (lf 3359035) (lf 3359035))) (node (node (lf 122606352326811) (lf 1144031963566293078) (lf 122606352326811) (lf 122606352326811)) (node (lf 7121298999747529801888) (lf 12013371434) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17248952529) (lf 1153024867290284046) (lf 17248952529) (lf 17248952529)) (node (lf 3408249) (lf 1153030364848504874) (lf 3408249) (lf 3408249))) (node (node (lf 1333096279248805926) (lf 1135039059036438640) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 6107586579) (lf 1153030368271532102) (lf 6107586579) (lf 6107586579)) (node (lf 115457101795695841518534718) (lf 8781496937186935144468) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (node (lf 138548935221372) (lf 8117504250012521594950) (lf 138548935221372) (lf 138548935221372)))) (node (node (node (lf 9961593105864873598986) (lf 1116979578671136798) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1564839) (lf 999876089398845452) (lf 1564839) (lf 1564839)) (node (lf 9371954918370892693662) (lf 846753699786424332) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3178773) (lf 1153006175593005082) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 1008900884732313624) (lf 50031738740763) (lf 50031738740763)) (node (lf 9298023808194401697948) (lf 999897533902471194) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1639378441600868458) (lf 792718200033984526) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211591) (lf 96764271394852) (lf 3211591) (lf 3211591))) (node (node (lf 1297089471455674392) (lf 7084333437505344225310) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1035945575865442438) (lf 999895880608145456) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1040503) (lf 122053039210510) (lf 1040503) (lf 1040503)) (node (lf 3309953) (lf 7674692308155511570480) (lf 3309953) (lf 3309953))) (node (node (lf 103365905588364) (lf 9298239972726016966702) (lf 103365905588364) (lf 103365905588364)) (node (lf 118211661586583) (lf 999920069864292403) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105473) (lf 9445723839029763080212) (lf 2105473) (lf 2105473)) (node (lf 1008898684836642856) (lf 990906274479308880) (lf 1008898684836642856) (lf 1008898684836642856)))))) (node (node (node (node (node (lf 548869) (lf 131952938975243) (lf 9445732879214366670928) (lf 548869)) (node (lf 61026184060943) (lf 8265105214304626065460) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553853078) (lf 1071977665580089436) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70927023808625) (lf 9445804903823055896596) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 97317584773261) (lf 1080956279210246184) (lf 97317584773261) (lf 97317584773261)) (node (lf 2023575) (lf 1071933684510515212) (lf 2023575) (lf 2023575)) (node (lf 70925010329693) (lf 1071933684510392332) (lf 70925010329693) (lf 70925010329693)) (node (lf 3326229) (lf 891800691847495712) (lf 3326229) (lf 3326229))) (node (node (lf 6862900449933387776138) (lf 7896017195049270280216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592315) (lf 98417028399136) (lf 4362592315) (lf 4362592315)) (node (lf 62129856929839) (lf 1071941381091704846) (lf 62129856929839) (lf 62129856929839)) (node (lf 3195211) (lf 990895278289027108) (lf 3195211) (lf 3195211))) (node (node (lf 88521357631641) (lf 8265006123018195828766) (lf 88521357631641) (lf 88521357631641)) (node (lf 876623) (lf 98418102730800) (lf 876623) (lf 876623)) (node (lf 2023639) (lf 1153052355081388046) (lf 2023639) (lf 2023639)) (node (lf 83572548526104) (lf 9445579739234849751088) (lf 83572548526104) (lf 83572548526104)))) (node (node (node (lf 2483134469) (lf 1135012668542779456) (lf 2483134469) (lf 2483134469)) (node (lf 62125695688745) (lf 9150666030031676768320) (lf 62125695688745) (lf 62125695688745)) (node (lf 8255152219) (lf 76968632631308) (lf 8255152219) (lf 8255152219)) (node (lf 141304359002337) (lf 1071941381091786778) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14161240211) (lf 1116988374764159022) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 108859637678094) (lf 12953526425) (lf 12953526425)) (node (lf 8657838113) (lf 792710507479302156) (lf 8657838113) (lf 8657838113)) (node (lf 3195173) (lf 7305703374689027883040) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638229) (lf 1080950782457413662) (lf 103914654638229) (lf 103914654638229)) (node (lf 17114325167) (lf 1112511164489383968) (lf 17114325167) (lf 17114325167)) (node (lf 140203907735727) (lf 120952453365774) (lf 140203907735727) (lf 140203907735727)) (node (lf 3293533) (lf 999920069864292388) (lf 3293533) (lf 3293533))) (node (node (lf 123705863905425) (lf 1080959579624177710) (lf 123705863905425) (lf 123705863905425)) (node (lf 7449747535) (lf 936852084572684348) (lf 7449747535) (lf 7449747535)) (node (lf 17114816731) (lf 9445453623052120358932) (lf 17114816731) (lf 17114816731)) (node (lf 139647641542782) (lf 999895881548021808) (lf 139647641542782) (lf 139647641542782)))) (node (node (node (lf 10201727110) (lf 1144050654123114616) (lf 10201727110) (lf 10201727110)) (node (lf 434227) (lf 9298276029010826690656) (lf 434227) (lf 434227)) (node (lf 1567320846489067610) (lf 8117234002149041668108) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141303419248833) (lf 8781442897289941483546) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 2080579607) (lf 1008923973939626070) (lf 2080579607) (lf 2080579607)) (node (lf 1126004373065261234) (lf 140749501890574) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1153045214564843680) (lf 8117504218126684389388) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211569) (lf 8191246169420499304480) (lf 3211569) (lf 3211569))) (node (node (lf 52229017165851) (lf 1116988375569465390) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115691323553) (lf 16576774180) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856716849) (lf 990888681219162126) (lf 62129856716849) (lf 62129856716849)) (node (lf 3211631) (lf 891816085010481194) (lf 3211631) (lf 3211631))) (node (node (lf 1315079681179164676) (lf 1135012670757371968) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 7584096337) (lf 990900781685899334) (lf 7584096337) (lf 7584096337)) (node (lf 141304224522429) (lf 7305703368091958116372) (lf 141304224522429) (lf 141304224522429)) (node (lf 11544002627) (lf 9445669817824467091516) (lf 11544002627) (lf 11544002627)))) (node (node (node (lf 95118293082253) (lf 105563586428992) (lf 95118293082253) (lf 95118293082253)) (node (lf 101167217918100) (lf 806241099718197260) (lf 101167217918100) (lf 101167217918100)) (node (lf 105784551419033653416149022) (lf 720652908609404940) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244301) (lf 936833392136814618) (lf 3244301) (lf 3244301))) (node (node (lf 3825475609) (lf 963856092365504536) (lf 3825475609) (lf 3825475609)) (node (lf 103916399665325) (lf 98416625745946) (lf 103916399665325) (lf 103916399665325)) (node (lf 1925227) (lf 81366276538382) (lf 1925227) (lf 1925227)) (node (lf 3178813) (lf 9445804910420125663264) (lf 3178813) (lf 3178813))) (node (node (lf 855771900802187414) (lf 1117024659453182064) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9445602263833815416992) (lf 140749501890602) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 111830139851395718072385586) (lf 1071965570347876366) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3219847) (lf 1153035862406725674) (lf 3219847) (lf 3219847))) (node (node (lf 1515689) (lf 9297969756748374245422) (lf 1515689) (lf 1515689)) (node (lf 14430134419) (lf 990906275217506384) (lf 14430134419) (lf 14430134419)) (node (lf 141304358887615) (lf 891794097328144404) (lf 141304358887615) (lf 141304358887615)) (node (lf 783713205909569566) (lf 8191345269503022563398) (lf 783713205909569566) (lf 783713205909569566))))) (node (node (node (node (lf 548871) (lf 138550008840259) (lf 999920070803832924) (lf 548871)) (node (lf 61027123585067) (lf 8855446060660679245876) (lf 61027123585067) (lf 61027123585067)) (node (lf 6510272537) (lf 1071978765091717214) (lf 6510272537) (lf 6510272537)) (node (lf 70927023611969) (lf 6936696432321592819738) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14027071633) (lf 117659288076374) (lf 14027071633) (lf 14027071633)) (node (lf 3825639449) (lf 1153057303689166860) (lf 3825639449) (lf 3825639449)) (node (lf 6510338081) (lf 891789696731267084) (lf 6510338081) (lf 6510338081)) (node (lf 3244315) (lf 87968178274336) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539877081226) (lf 8855401009271242670104) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 806241101060374560) (lf 4228341807) (lf 4228341807)) (node (lf 69826438324271) (lf 792721498568917006) (lf 69826438324271) (lf 69826438324271)) (node (lf 3178833) (lf 1153024867290284068) (lf 3178833) (lf 3178833))) (node (node (lf 88521357598865) (lf 8855401012569777553438) (lf 88521357598865) (lf 88521357598865)) (node (lf 876635) (lf 1071955129416925232) (lf 876635) (lf 876635)) (node (lf 17249018041) (lf 7674539170375017906196) (lf 17249018041) (lf 17249018041)) (node (lf 92368641548328) (lf 891809490490933296) (lf 92368641548328) (lf 92368641548328)))) (node (node (node (lf 2617368583) (lf 1080981567642140758) (lf 2617368583) (lf 2617368583)) (node (lf 1369155862660497448) (lf 9372062987713613070400) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14832853203) (lf 936825693675831308) (lf 14832853203) (lf 14832853203)) (node (lf 141304358969537) (lf 936833390257455130) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 10182836929063844724740) (lf 864790094165835828) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16711622809) (lf 114357195898894) (lf 16711622809) (lf 16711622809)) (node (lf 123710025212065) (lf 7674692288364302270476) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326245) (lf 792721502595579936) (lf 3326245) (lf 3326245))) (node (node (lf 121508719763613) (lf 1008898685977493544) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738356162593) (lf 1071955128343183392) (lf 35738356162593) (lf 35738356162593)) (node (lf 9372026984762366017742) (lf 140746078584846) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3277151) (lf 1071978764487606308) (lf 3277151) (lf 3277151))) (node (node (lf 8265006124671624773784) (lf 864790096044884020) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5302181903) (lf 999902483382517820) (lf 5302181903) (lf 5302181903)) (node (lf 2072701) (lf 936830091722522644) (lf 2072701) (lf 2072701)) (node (lf 783709907374686232) (lf 1153018270220910640) (lf 783709907374686232) (lf 783709907374686232)))) (node (node (node (lf 1138699) (lf 837753103238774808) (lf 1138699) (lf 1138699)) (node (lf 1482931) (lf 9372063014101892137072) (lf 1482931) (lf 1482931)) (node (lf 16980386013) (lf 9445399575458545303564) (lf 16980386013) (lf 16980386013)) (node (lf 9482770506746634698944) (lf 8191201130125690634266) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 10671562903) (lf 1035951069262037088) (lf 10671562903) (lf 10671562903)) (node (lf 1548349) (lf 98416223141908) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 9445669791436188024844) (lf 16040911015) (lf 16040911015)) (node (lf 3375413) (lf 8117504229121800667168) (lf 3375413) (lf 3375413))) (node (node (lf 52229017165839) (lf 963875883843240000) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557105825) (lf 98418102239274) (lf 106115557105825) (lf 106115557105825)) (node (lf 70926083956785) (lf 1153018270220419086) (lf 70926083956785) (lf 70926083956785)) (node (lf 3482023) (lf 1071960072789655594) (lf 3482023) (lf 3482023))) (node (node (lf 11342766243) (lf 1117010366875762774) (lf 11342766243) (lf 11342766243)) (node (lf 132505178595473) (lf 1112511167039520838) (lf 132505178595473) (lf 132505178595473)) (node (lf 140754468700348) (lf 792714905525813268) (lf 140754468700348) (lf 140754468700348)) (node (lf 117658214293590) (lf 9445723861019995635772) (lf 117658214293590) (lf 117658214293590)))) (node (node (node (lf 94568470126730) (lf 139648446890110) (lf 94568470126730) (lf 94568470126730)) (node (lf 1564857) (lf 891811141905858572) (lf 1564857) (lf 1564857)) (node (lf 123710025097375) (lf 7674566187574735667212) (lf 123710025097375) (lf 123710025097375)) (node (lf 3162383) (lf 990876587665358874) (lf 3162383) (lf 3162383))) (node (node (lf 10805780629) (lf 774706007527112728) (lf 10805780629) (lf 10805780629)) (node (lf 106115557073053) (lf 846775146571595802) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315742763) (lf 990873288056143886) (lf 7315742763) (lf 7315742763)) (node (lf 3309885) (lf 7248101412) (lf 3309885) (lf 3309885))) (node (node (lf 999903581552459926) (lf 7084306415907579953182) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 1112497971423395888) (lf 1630279) (lf 1630279)) (node (lf 2056371) (lf 114356457701390) (lf 2056371) (lf 2056371)) (node (lf 3441021) (lf 1153042459476590634) (lf 3441021) (lf 3441021))) (node (node (lf 10994736881380318601226) (lf 8265105211006091182126) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1810581) (lf 114361222660176) (lf 1810581) (lf 1810581)) (node (lf 140204578693311) (lf 8191291198819703324692) (lf 140204578693311) (lf 140204578693311)) (node (lf 963857191004717086) (lf 999907976175927366) (lf 963857191004717086) (lf 963857191004717086))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080959575597277230) (lf 1153042459476721756) (lf 77978150488493595035746308)) (node (lf 131404458762415) (lf 9298167921729048674362) (lf 131404458762415) (lf 131404458762415)) (node (lf 991329) (lf 135805658841196) (lf 991329) (lf 991329)) (node (lf 70926889525313) (lf 8191075029336124031002) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1204243) (lf 138550009004156) (lf 1204243) (lf 1204243)) (node (lf 8120705081) (lf 98417028366350) (lf 8120705081) (lf 8120705081)) (node (lf 6510321745) (lf 76973062045708) (lf 6510321745) (lf 6510321745)) (node (lf 3490079) (lf 891800691847544864) (lf 3490079) (lf 3490079))) (node (node (lf 121506840682651) (lf 9150593950447406153752) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575611) (lf 1112497970349654048) (lf 12953575611) (lf 12953575611)) (node (lf 110621361578709332567638062) (lf 990879885126008846) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3342673) (lf 108858899480612) (lf 3342673) (lf 3342673))) (node (node (lf 123705863954577) (lf 963864889532268584) (lf 123705863954577) (lf 123705863954577)) (node (lf 1695883) (lf 1153019922709741616) (lf 1695883) (lf 1695883)) (node (lf 8389615675) (lf 720657306655916052) (lf 8389615675) (lf 8389615675)) (node (lf 102264246198330) (lf 8191291214212866113584) (lf 102264246198330) (lf 102264246198330)))) (node (node (node (lf 1630343) (lf 1080987063388209219) (lf 1630343) (lf 1630343)) (node (lf 106114751766673) (lf 9298167937122211463254) (lf 106114751766673) (lf 106114751766673)) (node (lf 16846151899) (lf 1071933684510212108) (lf 16846151899) (lf 16846151899)) (node (lf 141304224751841) (lf 1071941381091835930) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1243022086067363844) (lf 1135006071808557108) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 67623924883483) (lf 122057803939854) (lf 67623924883483) (lf 67623924883483)) (node (lf 141302345474257) (lf 8781496932788888633356) (lf 141302345474257) (lf 141302345474257)) (node (lf 3457321) (lf 7674692299359418548256) (lf 3457321) (lf 3457321))) (node (node (lf 121508719730829) (lf 102266125385786) (lf 121508719730829) (lf 121508719730829)) (node (lf 70922862567457) (lf 103366105989156) (lf 70922862567457) (lf 70922862567457)) (node (lf 9372026984762097385646) (lf 120952453414926) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3514795) (lf 846773490995822634) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 1135006073687605300) (lf 1335331) (lf 1335331)) (node (lf 14027448519) (lf 1071960072789655603) (lf 14027448519) (lf 14027448519)) (node (lf 70926889361469) (lf 891794094777778196) (lf 70926889361469) (lf 70926889361469)) (node (lf 1008889888743620632) (lf 8191246184813662093372) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 352267) (lf 1116976280136253464) (lf 352267) (lf 352267)) (node (lf 1482805) (lf 135799081385996) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520860) (lf 6493947545257412608012) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 7674737332057157451802) (lf 3195139) (lf 3195139))) (node (node (lf 14429642899) (lf 1117024658647875696) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 1112503467102568468) (lf 68723839311925) (lf 68723839311925)) (node (lf 2040039) (lf 9445723834631716569100) (lf 2040039) (lf 2040039)) (node (lf 3359031) (lf 9445669802431304302624) (lf 3359031) (lf 3359031))) (node (node (lf 86441664369572614550798358) (lf 1135012669683630144) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197695665) (lf 114361222430762) (lf 141300197695665) (lf 141300197695665)) (node (lf 141303419363537) (lf 999902477677985806) (lf 141303419363537) (lf 141303419363537)) (node (lf 3539315) (lf 999907975236206634) (lf 3539315) (lf 3539315))) (node (node (lf 15503515811) (lf 1135030262943416416) (lf 15503515811) (lf 15503515811)) (node (lf 131955422773392) (lf 135802974470214) (lf 131955422773392) (lf 131955422773392)) (node (lf 115457138711704186634747966) (lf 7674692292762348781588) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (node (lf 131951865233475) (lf 1071960072790048828) (lf 131951865233475) (lf 131951865233475)))) (node (node (node (lf 9961448981879698046982) (lf 864777999537930270) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1564851) (lf 1112503466565697548) (lf 1564851) (lf 1564851)) (node (lf 8265145767599913156766) (lf 8781370831999322030092) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293455) (lf 8781650062872800903194) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 783720903363379224) (lf 1269787) (lf 1269787)) (node (lf 139100905906333) (lf 936833392875012122) (lf 139100905906333) (lf 139100905906333)) (node (lf 16779165931) (lf 1153002877057400846) (lf 16779165931) (lf 16779165931)) (node (lf 3440961) (lf 936845484885409828) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293663) (lf 1008900885134966814) (lf 53330676293663) (lf 53330676293663)) (node (lf 117661570228358) (lf 1112503468981616688) (lf 117661570228358) (lf 117661570228358)) (node (lf 8121131061) (lf 120953527566350) (lf 8121131061) (lf 8121131061)) (node (lf 3441023) (lf 140746079174698) (lf 3441023) (lf 3441023))) (node (node (lf 11812577420) (lf 9298167915131978907694) (lf 11812577420) (lf 11812577420)) (node (lf 6376054855) (lf 1112519963803762768) (lf 6376054855) (lf 6376054855)) (node (lf 9445881521099733975230) (lf 8191345242015231868948) (lf 9445881521099733975230) (lf 9445881521099733975230)) (node (lf 1134993976845107230) (lf 1153030364848816198) (lf 1134993976845107230) (lf 1134993976845107230))))) (node (node (node (node (lf 1204363) (lf 963875882702389312) (lf 9445804944504986124382) (lf 1204363)) (node (lf 1071961176731410598) (lf 8855446067257749012544) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549304248956272664) (lf 666609712007069708) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 116061638510497148122693696) (lf 891797393312612378) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 10134659219) (lf 963865987433283630) (lf 10134659219) (lf 10134659219)) (node (lf 12416622761) (lf 98418102239246) (lf 12416622761) (lf 12416622761)) (node (lf 53332555735073) (lf 7305703363693911605260) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277089) (lf 87968178323488) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186381) (lf 783713207050420254) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 990890335050367008) (lf 12819325103) (lf 12819325103)) (node (lf 132507192090799) (lf 1153009474127265806) (lf 132507192090799) (lf 132507192090799)) (node (lf 3178845) (lf 999913472794427428) (lf 3178845) (lf 3178845))) (node (node (lf 106113677893777) (lf 810743601981456430) (lf 106113677893777) (lf 106113677893777)) (node (lf 128657491869834) (lf 891816092325429308) (lf 128657491869834) (lf 128657491869834)) (node (lf 16980599019) (lf 7674566191972782178324) (lf 16980599019) (lf 16980599019)) (node (lf 131951060148336) (lf 8191345257408394657840) (lf 131951060148336) (lf 131951060148336)))) (node (node (node (lf 11342585991) (lf 1117024658312331376) (lf 11342585991) (lf 11342585991)) (node (lf 8855301943827497320616) (lf 9372081014206750490710) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1810525) (lf 666609713483513868) (lf 1810525) (lf 1810525)) (node (lf 141304224555201) (lf 7674638252865355120666) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10537345173) (lf 1080969473349779520) (lf 10537345173) (lf 10537345173)) (node (lf 138001528627387) (lf 130849266098190) (lf 138001528627387) (lf 138001528627387)) (node (lf 1153045214564942032) (lf 8191246158425383026700) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260715) (lf 8781496943784004911136) (lf 3260715) (lf 3260715))) (node (node (lf 8117414157133615939724) (lf 138550009102460) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 135803645329444) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129856946257) (lf 140746078633998) (lf 62129856946257) (lf 62129856946257)) (node (lf 3260781) (lf 999895880608120874) (lf 3260781) (lf 3260781))) (node (node (lf 10773132748219717271556) (lf 963875884916981824) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16040714439) (lf 1153024867290767420) (lf 16040714439) (lf 16040714439)) (node (lf 114852675792889672658288700) (lf 81371108556820) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (node (lf 1134990678310223896) (lf 8117504244514963456060) (lf 1134990678310223896) (lf 1134990678310223896)))) (node (node (node (lf 147335430619140) (lf 11544002704) (lf 147335430619140) (lf 147335430619140)) (node (lf 93091568025198314593337364) (lf 98415686221836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825498701855) (lf 8191048000041778364428) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326211) (lf 8781541976481743814682) (lf 3326211) (lf 3326211))) (node (node (lf 7895918115861830975622) (lf 756690509506084888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1423205656265465908) (lf 1071938082557026324) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1974441) (lf 1071933684510982156) (lf 1974441) (lf 1974441)) (node (lf 3391803) (lf 999887085454999584) (lf 3391803) (lf 3391803))) (node (node (lf 122606352326807) (lf 1080987066341130336) (lf 122606352326807) (lf 122606352326807)) (node (lf 9445602264933595545776) (lf 130849266098218) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248952497) (lf 936857579513495566) (lf 17248952497) (lf 17248952497)) (node (lf 3424633) (lf 990906273405468714) (lf 3424633) (lf 3424633))) (node (node (lf 11879653543) (lf 1135043457082949752) (lf 11879653543) (lf 11879653543)) (node (lf 12470404365078690807826) (lf 1153030364848906310) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 141304358985967) (lf 9445579723841686962196) (lf 141304358985967) (lf 141304358985967)) (node (lf 138548935098435) (lf 8191291226307494019142) (lf 138548935098435) (lf 138548935098435)))) (node (node (node (lf 81605370723245044522893318) (lf 1134993977180651550) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1564823) (lf 999897532962947084) (lf 1564823) (lf 1564823)) (node (lf 9371950412022486253726) (lf 891789696731217932) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195157) (lf 9445804907121590779930) (lf 3195157) (lf 3195157))) (node (node (lf 10404224882845061103626) (lf 1080958478770372632) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9298023808194401632412) (lf 98416626335770) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 200119438647402) (lf 891797393312530446) (lf 200119438647402) (lf 200119438647402)) (node (lf 3408201) (lf 1071953475719790628) (lf 3408201) (lf 3408201))) (node (node (lf 10625756967207516225560) (lf 8264925058224903012382) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 663623) (lf 999897535378866224) (lf 663623) (lf 663623)) (node (lf 974951) (lf 1071978764487606286) (lf 974951) (lf 974951)) (node (lf 9664815171) (lf 8117414165925346115632) (lf 9664815171) (lf 9664815171))) (node (node (lf 1433647) (lf 8264979113515059462196) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 999920075568562268) (lf 122609976533143) (lf 122609976533143)) (node (lf 70927023841401) (lf 999880488385232916) (lf 70927023841401) (lf 70927023841401)) (node (lf 95669055479854) (lf 8781641085360360095824) (lf 95669055479854) (lf 95669055479854)))))))
set_option maxRecDepth 524288 in
private def p37966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2c0ca805b064a08641418167031a1e220e4c05b1c92353c0aa81451d6605440a98b991e8a2e540f48789033a068c3c38799052a0d0437b86f50ec21dcc36d877104d6072410487930436086428183270bb61e9a0f4c77f00b639246a781551f56051475981431e8a0164655839b009e0e5c3c4847b0f3a42cc3cb82b31f0e04bc0938fa51ba6009402f866d0de61c340f487930a4e0f6487041e980ea434a0e8c1951a9e3d1402d8e4900b232ac1cd804f072e07443c5877f0f3a0f540aa8f9d1f560f1c1d4847b0f3e42cc293879703d21e4a0e8c521032a353c02d8e49073600641cb87810436074486687d102aa06647d5847b0be2438a3c0c521032a353c7a2805b1c920164655839b072e43340aa8fab08f642cc3c081990f951e060ca83970736016c7248d4f219a05547d5847b216605442908b991e8a01646558b9510261f2c0cf878108321eba3c0cd4f00b639240a8817117323d1402c8cab172a013c10480750f620acc7c381271ba600943c0805f149a434a3c0c78520961e023d8c7b12096206a869c0fd21a51f2e02787830f921f2c03a81e983d203f41c88a4d00c5074629081951a9e016c724839b00320e5c10d90cd02aa3eac23d85f10a4e08641e981d11f3a0f1c02581990fa9204e0b887d10f6e204c0cf82091042412e14a904aa1c3125c7ce50cd832a1fc45cd841708321fd43d58523855e1642290c1951a9e3d1402d8e4900b20e5c75981450f1602541e985230a421f9c1088fb08a47016c7248d4f028a086c29190cc85eb0bbc3f2419580b6065487082f50f32175618d836504e6059a17ac1951a9e4384759878900b605a422c8b991e8a39241cd839708e61e9c23a830d01b6059c19083250f2e1e4c15b82b3042217547c387910ee20bd43b9879521d71bd481150e1832a1e240c390e0a1d3017c873c10121cb40e433150e1832a1e7420c8786a1af036c868c3e1080906560a18d4f17323d145ca804f21a205c40ca8189031e1ea43e6829521c21d9c33890e7076a3ec487290d70f921d4410487cf0192412a873c07900fa00bc016904aa1c3016c72480591956013c332868d00be000c01281011ba610a487050e5831e006419290e38432074402550e187de3e92868c14300b6016404a90d11f62148486fc3250432437614181668a43435c86d85212199436e1cb83d2a1a3353c7a2804f076a084486850d79e8a0164655839d009e0e5c29a853b1f5e13bc86b50d99a9e0164655839d009e0e5c1c383b51f6214d429d8faf21af018c86ac66b0e661d0427d50d1a1a240fc03e50d383d20e42868c0591956013c03150cf8e561d9438750cd80b232ac6a7804f00320e5c1bc8f93075e00c4031903f00f111ce0b8805b004200641cb90cb02d211cc194816720ee1e740bc8786a1971e2c0bb879ca1931e2c0b987868da71d8436946dd8ee61b72863c05902e202541e88043107205e43de50c582ee1eaa861c17302f21fc2860c83b02f21efa408c30706122042858c325043142b62298788a1431e643d0860b0f4d1f863ec86070fc141ee85090be9067153c2a58545201114ce19385328e9f42b483d41cd839207340e588330e9e204a856d0ad216142ce19190b2a17f091c12f50bd87a2025285dc4510275427622981a300b6016484e50b98fda186c3f9475b8ee61d6a85bc17102e642d43fb474f8a420c9c11046b78e9e1ada85ac05b08e205a2859c05b04a216a416650b19052187441e50af82ea1fb2134c24f04d142b6304860b1041149e293821aa15716742e550a1a1421d72854d0a91076185441050a98c26187441350a7819e0ca40b3416b819e0c6c0b3416982d209fc0b550a582fa428e33290958ece1a6a3a8c32900b6036c84a46618cc21d442b350a18eda1b4284fc6610dae09aa35ac7610d694276179813ea137160c19385f70bf215bc10a8288a133426430b860110514266413860d1091425e06f8288a12b11cc0b75093849e0992133c24f04cd42462cb82b984920ae2847c4ef09f908762ce85f48437086c13e821ca11b04a40da46838e921a0a845c4330211098e1278262a113161c06983e108050b1612882c4a0970c241a08a4f84d6412c37a43678ada0fc21b1c36704de0d8a526d0450e09289e5138a4d0c0a293a843c12d00d542160929080a10702fc840c05900d541fe1ab8349051141f6099806aa0f7211c41c860f104941e683c827f0bf141e62c184030ada17ca83bc0cf019a11dc1cd8022a0eb009c0309073845e19943b386c680db0164036507180ae07b2837c7650d7141b633486c18e921c9232ec65d0d8141ae07780c28d5b1ccc3565069886a15ca833c7670d7541960189063840e01ea830c07b206b40d435d505f88720e7a82ec3b9098540c6013903100c1416e1dd855307ad01860288060a0b313c410181eca0af0ab42c8407b80a601ea82ac01d20a707940245051854e0d923a9c76d0ea51bee3b286faa09f150427d504d89de13ea825c7730dad41262668378a08f1ae4822c7650cc5410e018807aa0830eec1eb503f8cc640f63b2866ea07703b414450398eca1a2a81bc68d206b1d9c33850338e821ccc3355031838640be33386a98eb21aa2816c39507a940ae1e08536a0530c8c2d482c8a04f0ef4812c03706f1078e153819b01e9077e0f181df0511408e14582d10679) (ReplayFast.packedGroup 6 0x16404a90ad099103261e884110f35031602784a7009e149c8598583004205c441d8821103a1674239881106720cdc12480430ffa073429188390af6077435887730dae09ac062858b0192104407a882b04da05ae1f08572819302ac0ee86b30eda1b4412f80c1103100862d782950042032420790db02d6208417a90b308e6149c02188110ffa18ac0f4804e8c570a4c859881d05a617f4315833d10721bdc2bd85750ebd0bd6207829502d6208401090db107a18142ae804e82d705c414a80210192436c02d82f50c6605ac207829507360e5c3f8847b06810bd606482a702e20d9418e82f4881f29340648021052a16bc0b8805b081e05a406781670bd20c6c3c0440f881e008414a839b072e1fac23d83d30aae086c3f3848f1f523cfc1088d488fd7103c0108295072e0f4c31584170fe9103e010829507360e5c0bb834108f6204c20b88250c560f4a064c021052a0e5c064840f0ea21a243f5881b149b129c027481b81920a5420787510d1200840b887d110260d8c177880490270e5c3f5c63307a5103e14a840f0fc720ac20987b6881f103c20587b48f9710343de440f819205e4253841b081e013c418862f103d032614a81710736016c1cb80c908ea05a41a087ef0fe2103c3d540c981920bd4010829502e20e6c1cb878308f60d043f887ab07a6190c20d87f48f07016c18d80db02cd032601082950b5e05c41cd805b072e1a240b485d508ea03243c0c55d0c9d03262c380c9009d1a26344882121861eda344c689218a1eca344c179215d176e239879885eb0a540b8839b072e013c14c847b06821fc430187f882eb0c74319836480430a540b88059012a1e7417a802102ea1e1a010c29b0bb60bd414a817100410a6e0b8805b02d20d0414d417580b205c404a805b02ea0a6c18d816701b6103c3cd4021854e008405f80f48bb701640b887ca8043008400c839701a641da17ac29500b205c404a879d0f32186423990cb02f217543c38789019e1a2407a429582e2016414a87830bb61e0c3c0834105ea013c14a85af02e2016c02c84ab0f9a04ec3cc83d110464264235881f082602fc3d947838f020d0417a804f02e21ebc1b28281063a1e0c26487e307a2204c2c887ea902717fc30888428fd7211c300883e8fc71e9c2ff85910f411e0e1b18059095602543c147cb812a1e223d8c4150f351ebe15282a70f2b0064025478185ea013c3c0829502e21fb414d878b07a21fcc30086110ff21fd418e82a906c90bd63c0829502e2016417a878f8f321fb43c2c09509620d0217ac78102e2016c02c8785096212dc1a087c305ea04fa3c2c78102e2016c02c809505360d042568783027e1e223c1c79105de1e2215dc24905751e0614a817100b601640b4846d0f0212c404a879b0f320c6c32281670f42033c20a87868f0305c485a82950b5e013c14c8829213217fc41184dd1049176e04a87988bab016c156c27304de059a14cc05b0ba90a560b88059052a013c30b8605053242d442182ad012a1e9a156c171216a0f443d34299852a013c30b82ad05361fcc1e8878a852b0ab414c817100b601642fe8781096205a43c187850ff2176c14a833d059e04fc3e1429580b612c40b4839705260a5c14a87e30fea1eac320804307ad176e2ca857d00b605c425881690f0617f402c86f50ee61dc42eb850304361f9c28587f307a2176a3c2c7830bfa42cc31687eb0fea0b4c2bd82970aea0cf437b875f8ec21d7c2c64783860e0c343f590b30ff11e062fe82ad053205c402d8059012a0a6c85a816908b21e9c2be85950f020c342ec87870ee20a543b987890dea04fc167833c8f03016c0b880cf02ce09bc07a87890d13016c0678167060a05a422c87a7017a15f42ca85d90dea1dcc3b842ad853205c402d805902860d0415684b1012a176a156c1730532013c30b8615055a1a241e887b9107e1dfe2c085228d13050c0b8805b00b2176e86487890a4302fc09d42ad82e2132214cc17100b20a6415684ab095a025402790c90c0a18543d387a10b06148a156c29906820a6c25b82ac853705c402c829a8683016c1a08e43028a35221a0c05b028e053c67e42ad82e2013c30b86050c2a1fcc3fc87f50b06131c1e8852321910a6e04a878a853305c402d8059216a05a425584ad012a013c30287a683d30cb485488390b0207462c882af039300642c882ad009506ee21581550201063613f8364819316443a7404f809e0742063c09b0201013e02d8e491a9e013c7d280c7019201640748095095605a422887c281d3065c0d087c2818f05140aa8eb3095e3eaa027c0c91a9e2e647a2805b1c9201646558b95009e06340b88197034e06ac0d087a90f9a1f0c3c180c7052a0c2c1a086f70ec21b6c344826b01d200bc0dd809b004a065600b805f208a19520c6c05b1c9210a402c8cab1a9e013c7598145031a1d9c33881950002002c87441959a9e013c00c839700f201dc1d783b303fe3e4c7d590d908d60dda0c6c4290cca1a3402f8003020103266a78b991e8a2e541ce805b00b20e5c0e4878b032a07a43c9820d041208447d88789031a42d40b487a70a6a116423685db0f361dc43bb87730ec21bd436d8521027602f43c380c904d60a6c14c87a109c61e3a05ec05b019e02f40b3879506420c6c3cb90230f3114860e4878b032a11443c441e98392)) (q (ReplayFast.packedGroup 6 0x1c361c383a90e1a35946a884fd0e721d9434583a90f0a344c1d483a51ac6057467f814307120e1408182b31a651e16199873b0ece1a6c0a187848f2f0e240314795867606023c3c5e5085a12b43c384748f2715442ef85348d3f1d2434f478f8d721d9436247898ece1c823c3c3eb08091e1625281808e1b0ea41d383a507420e1c1c2870d1ace35946b18d690ea213f46b0873f0e921c943c1c497088d1e062c384048ee70acc0f74751885a17943a84771885a1d46256847a8e1b0e1c38684fd0e7e1d2439285fd074a0e9c1d483a1070a1d446b38d631aa20cd43b88d130eb6358424e84428eb712bc3ad47718e761d9c3bd869b0952188420e81848ebf0fbc675475b825a10b423d84570bd6172a3a8c3870e1a13f43a087330cd60ea41c4806318591d3e02d80a121151c361d48d648daf271c03388c28da30e1c27e8fee8d670e1c27e8ec88d230e1c2ed46898b0e160c23f463d8b0e160c23a452b8a560de231ac0bd0136439a315c7490d21189e2ac85348c4b179423d46238b8615ca2fbc2190a71176e29080608bab16ec2c5c4fd0a4f40cc031452586821c9a1acc34b06b20a22291c25504a6008a290d03309f9147624b84a51db111f624b8cd088f3125c6ba44738e661b2a20dc41b08e6122c24b901288e7106c8008483200d106e24684a309323fea207c1e701e2012a1b2c049008e0aac07a4065804a435403243418e661d0219cc47d072611e217ac5250a3a0e7a179c0d708050a962c185f685370bac2d185ca84cb094417382648533028401142958aae0f6212fc3ed0ae507a60dc903083a315741e94175895e115a064c70d0721031633686f30e2d02f601280608043008406287a3019202f40b882f306c6074406280bd02e20e5c314863d02ea0f6414d41d1818a00843d181d1018a02f40b8863f05321e2a0e8c0c90682031405e802103a205c40ba87a305e618a41b141d1818a02f4010909d0f4503263c480c5817a05c406280c9213a07a431f804f0f5e0d940e687d5063a1f82064c0c5017a05c402d80c902d20d043f881d10c7a29320e8c17103a1032602c8095072e03241e9417587360e5c23d878308e903261cd8019072e18f414c817508f50316064805902e2025405e8021018a12c41b187dd05de20320bac175054e0a9402540c9804205c402d816904bd0316010883b00b205c404a80bd094e013c86d8643082e211205ec02102e2016406280bd0192209c41d88490c1e1e8c0278781012907263ad877082f319c40bbc7670e75032606281710192175405e81c900b60e6c0b4839708ea036c0b38321060a11640bb829502f2105c412417981920e6c02d817102d203141cb80bd08ea036c2ea817905ea105c3de42f581ea105c05f87d8852b208440e8839107a166c2bd841d0bb21edc3b880f501821dcc875881882ef03140b880c90baa02f40e4804f072e05dc1ce86350a6a0a540e883d90f3a1e9c3c9850b094a3e6a0e8c05903a10a560b880590f3e074686d8094839317f40e6874e817b05c406485d500b605a40628059039202f404a81e90962013c0e681d11086182c41f41d18c1a0bd205ec0210f4602f4064805b02e205a423685d5018a074402786370f421ec43c341d18bfa42840e6c5810b2102f606287a7019205c402d80cf02ce0c843cb859b0afa0c14140816908b2175407a81cd0bb21dc43b987890dea02f20e6c5fd0a4642820e4c1710192016c0b480c5105207243d980cf02ce0a043cc8059012a12c40e8804e839305c4064805b02d211b40e6417780b6437a064c0c502e20e6c1cb80c9009e05dc0e487ed10520d0423f85870f3207460f488230c0e074441241c9809e05c41cd8397039205cc1a0847f0b0e0a543e087a703d2148c42182f58c36211a14ac58702e2182c306829503d21ee4291883e852b161c86485230f4107260b887f90c1618343fa87f30b02148c0f490c882ef032402780c507360e5c23d83410fe21fb430787f8819303141cd8397019211ec14d855d21b503260b880590f1e00840bb80c902e61fdc31b841d0fe905de0b8805b00b205dc04a829b0f1212b4290417782e2016c02c84b1096e0d0429087c2819305c402c90c90f0a1eaa062c021019203140bb86890c4e0bd44134177818a03240108171216a1d440bb8623052a0724410841b10490a563db87cb0f6907260bc829482ef430441340c582ee03140b88397039242d41e942f5a16e1efa0e4c0c905ea1e5402780c50b06072485c90570fe9072602781730f72186c0e487bc85eb032434487b30fda0d0423581cd8826207a0bbc0c902e2016404a85db0f3242d486440c9804205c402c80c902ee02543d18627039905de0b880c9216a00840bb86270962097e1a087f682ef013c0b880c9216a03142c1852302ee42e43fa417782ee0324062834108d612ac12f88310c3620ba12fc17100b6016420885210fb105de0b880c9216a008402d8059104e1fb43138341039a12ac29087cc819303140b8805921b602542ed40c5804205c402d80c50c4a18c4413883b02ee430485387f6818b006402780c501921a242ed87510096097c27190c70c3a1f8a14ac4131055097e2538820819305c485a81e921921e62062c171018a07a485a858300421e2c3d1834108d603220f4c0592179032629181cd07a203243d041cd82e2) (q (ReplayFast.packedGroup 6 0x32b409681751f6e0ecc6a846cb87120e1c6a883b31f6e05d409480651ba91aee3db82c71f7201ac2d7822307421b2c7da85b31f7a35441da83b31f763edc2ab85e50962193c32482a90d751ebe24d84448d970b1c3db8b9f17420e846a883b507663eec7db842d0d96016440946cb9aa23ad41c48cad00c619ac39986cb0f963ef419d87af04611f2e6a883b31f6e12ac1da88271f751ede1638fb3075235423d1c4450f121c42319c73b0ece1c42163c06b0b5e088c1d087cb058e1fd43f583b50766204431987b70b763fdc3d18ff48f6f3fb47f587a3896217942ab864f0c920f6415480890d770d7418d831908f60e6435d46338fd60ecc40883b50fea16bc1c487e70f6e1e8c25885e50aae193c19688310b76018c33587330d9618ca418c389106208c436387670cca018a418c2011ea919fe3b3867e905709fc1ae42c7858e1f2c03588310b6a20ac25b8d6907663fca418cd6507663fba415c5b5105620c41d983b11acd20c66b183b51fe120ae1d0882b0766206c6b4482b8742206c7f9482987d21fda413c3a11035209633488238d3e061240dc55707a5204e1f487fc858f1f2c16384ab07421efe04283d48e03161c86b46e981ca02c21afc7610e010b1e03585af0f9612ac216845707120b1c6b28cc100c619ac39986cb06be3b2419986338f7e08c21afccc10712018c33187650d1619ac39986cb0252045c6f38e5d004a026c063881b0dd10b1e2d784ab085a115c1d085b506be05c41f7813900b60fa41cf83d3058e35a45ee8be1076a1fdc7fc42c78aae016c19983a1102618cc3cb802501ca19ac33286670e661d9c3ac86cb0d361a04118817b0162050c03a809708f62a9408785e10bd20b1a410c55307a5101623a858701b610123f6c41902f518ce61683b519850d7e2d784ab085a115c1d087ed07d22084255842d04460e843448477080a09cc13f80d30c660d7c04781b2904306243ce481b85a60b5c40d881f816a20763ac868090370e241c286670d1e018c62c809b020918ce1d084ab085a11dc34483e1080a034c23d808f0c65204e67583b51bd118ce1ec863303651fb61f783a11a262c5458b8139076a0fa402d87fd1d951f7612882c68f9701ac3e58fe10fda16d440987dc90331a2c3b2869890273f94256842d178a0e846af83b50f723f8a3e5c06b07521f2c3f548119fce16ec7f74175885a05d23e5c3a9074a1f2c6b1480d8e2e1a8e37986a28ffb1fdc1cf47f98b0e43423fbc4f50ae51fd62da87f38b6e3fa23f6cfe10b763f723f5cd650b7635823f3ccc10b7632f23f1c33303011f863ea87dd9fbe0ecc6af47d587520e946b147cb875235941d483a7085a01ac1d085b51552359c6b484ad0f731d442f290d708e91c960fc888c8e1b07e449c46d1852a3f8c1d88fde852b0e9c1d28ff083db154429a406b870e0e1438681ed1f723ecc3688cad00d63ad4044879b0f823ed2035c1ed1f7201ac7da8387070a13f439f87490e4a0a52035c70d03da3ecc6a88fb90da232b41c3806b0eca1b9e39c84fc80d7016434586e700d51ebe1008f468f2310b43a890ab08f51b9e09981211baa392c0a280c68da30e241c3858a83db07b41c286e70f221ee41d987bd0f961b443d78fe68f9707b43c886e701120e8425983d903da1b9c3c880890f721ef41da87cb0aae173c44b822303e91f2e1c383851fea3fac3e0c7af09f91ef6044879a8f730e1c1c28d6509fa1cfc3a487250f7211246b047b981120e843ce47918dce07b43868387070a3f8427e873f0e921c943c8879b08923f723cdc059210d1e46373808103d91ba603a82308c4b12d431246e783da1c341d0879b0dce1ba41da83b30f2117c62f8847a8f23088c0fc8791112e17f43ce85ce8f6f0e241c38cc51fee17547f6479d89720f523c8c22303f21e4444988970f3a155c7ae8ff30b9e080421687b911111e76111821b1eb61d7e10088888dd30e241c38d65185a1a442ea80250ebe3582373c1ed0e1a023c3cd46bb8aae179429a46b383f224f2293c5a3058d01ae042806a83db149c3db86b306661c341d0838703da1efc3e584fd0e761cfc3b387490d361bb439282db0d760ed410080751eb6060424083d90aae129c7ae46bb80b20e1469982b319fe01ac0908d61052b126c22341ed8666016438683a107120e1c1c282310dce1b1c36287670eca1cec35d86e90e4219bc27e82db1aca3f847ac8e5d05620ed41d981ed1fea1b44006843900ee050c08581211fd2111c250848105291ace3db870d1d86344c35983b50e761cfc76587670e921b1c392879d1d9a0cd43de47b78a4e1c343e087b7010a1f2e6af82011ea51ede199838704621b1c3b3873b09fa02147f046e7870e08c437387b70d8d1f06293870d010a3b0a3dec23104023a5a293c52706661ef43b386c704620e241c387bf09fa1d04399866b00c630b41008c8e8f7f35941008f588f7b0e241c3873b0cca13f40318cc08f73147c1cf47b78ece3d6439d84fc8f6b0a9c1ae46e785661dcc16d86b90eca1b9a3d9c487088d1dce1c483870ee51ec683787388f5f1cfc3d3c7490e4a1122063c389070a031a3d1c389070e3fd466185d51fd51e8625983d48f3b0e841c2855707b2120425b84471d890a5614a8ff68f370e241c38fe10b1632ea3ccc7490dd9149e1c486b30a4e31b23c2c6f30cd9) (ReplayFast.packedGroup 6 0x12bc046853b174a2ea42f881df0486066c026477d8ed611da3b6c08d0a7600c41b984cb03ca139402680f3106207323b5cfc307823f1429e88311f8d1d9e7e282111e911d9627782010ec301ec00690708eb340f44ab875784023d223aac38700c91d461e0879080cb01440324745804a24f239bc4f50f2518961e086248be30f042f841bb80aa06ea399c58320f107ae02b81ea83e3015c0f841ef80ae07ba2c6c05720b115ee2bd858c8bb315f42ec45dd8afa17722ebc57d0bad0dce1b4837281ff015407f410580aa0412081c0550205040602a810080fb014c03e407780a601da03fc05300fd01e602980788e570c1c811406380a2018a293c2510a4d1b46368829587460a52382c3bf20911be61e087508dcb1be437246f38ec21c12135c76104d5197e379865e8de31bcc37846c38de61b0a357c6f30d5d1a5637986948d0f1bcc34346798de619e236dc7670db5005e3b380168d4f1d9c35347038e6e1c0a04ec76d01391c763b6876a8dbf1db436f47198e661df2377c7330ddd19663ac86588e171d6438e43df8eca0f7a33dc7650cf519563b286548e131d943a247078eca1caa2b3c7570acd1c163aa856687bf1c641ef43918e120e4236dc70707211b6638583908cf71c141c8426b8db609aa32bc6d904d5027633d809c802f195c00b465f8cbe005a32dc65b002d196632c80168cab195400b4957875e014c82142f387ce0bca10ec5830439253e02d908a8217016c085410780b6041a086c05b0219043e02d810e8be7160c2f942cd84a20b32165c251059517ee2c185fa8beb160c2fa410980b60422037c05900dd01a602c80688bf3160c2fc40a984aa02a2269c58509a506f612981bc8803161c20044098b0e1022201c5870805101e2c384068e93016483e405f9efa017c2c88cae8e5f1d24397493d80a224f231ac051025218d46eb493d813643a2424c08d107f00dc829405f9efa017c41f8fb2885f10c421746658cca19c241fc849107d23060ac82889093023401b884781de011a422c3ef1bad210e094883f9bae20fc7e1405f9efa164402f8cae8e971ccc3a5483f9e9220f602884ef00c920ee2e98516907313bc7a4405f80be3df402e8831811a0d6c2af882783ca20460fd82448ccb1d9c33247f586aa19ba332c66500c1017e02f8fc28cdf00cc3374741868e085c121405f80be0dfc6a9468181021e6a337c035051119b627485168b230164043908680bf017c1bf8f7c80bf023402f879b06fe32ba02fc05f06fe3f1a02fc3ef00be1644309874080bf0fbc018805303ca013402480e100360064309805f0cda198c33386f30eca1d6438b866f0d020f2403c8dd7028602c404d8e4d022e422a309c025004e36aa2c8c6190c260794026804901e603b401a84a3174a2ea42c88289068e23023a0c05300be19ac39987410a011fae0f2804c8fcf16ec223475384d6159c3a986d88f970d7414e82a7018510be21785728da31b441d583ad20091e1e21b87868f83149427f47b9827e217a0f3c1e705111ede32e86928f2f24fc0cf89c68f0f1734327468d8ece1a32390d0950e411dee26984e48eb719ac399874109fd1cee3b386648ddb2eac5d682888daf12ac1ea46cd89620742365c25120511aee2dd84fc8d7312cc1ed458b8636162c0b642c984a20c841644697856626ea345c4a1088d162e139835c87b316d42dd8d7a83db1a7c0bd417f866608c2035c06b02fe0e8c1d78d5282ff05fc03583af074635bc0f683a3075e0eac6b6815d1a02050c1c48387070a0f646b585bb09fa162c39c43d987460ebc1d58d6d075a35c434b815d1a02057c0a18ab107420e1c09681750b5e13f439c873f0eca1d2434586ed018e33b43c38d73066a0f6234bc15d1a02050c6178389070a018c331858b8eca1a2c365810283db01ac1d783a31ade0eb46b883ab1ada05fc1d083870b1630bc34b8d6b0b7613f439c873f0eca1d2435c86ed03da01640898439021618941588d73066a0b6a0f6c3a3075e34040f68d73066a1b2c16d41ed87460ebc1d68d71075635b41d085e50c4a0e640f68d0103fe1dcc69a46978ea21d6a2c5c389070e162c2ea8d6a8b170e841c483870ea2162c6b946218de61b322c5c5b50b1514862a8858f0c9505fe03583a3075e354c03583af074605fc6b744538dae255a0bfc17f00d60ebc1d18387070a35ac20ac5bb0f810b1e39b869682ff0b1c29084c700d60ebc1d18d6f00d60b1c229852104460d8c3cb8333085a12041d783a3070e35cc2da84fd0e761cfc3b387490d361dec37686210d7611b435d814309020b6c0bf87b7082a253a35dc0590d760b6a3dbc1210d9634023cbc3af07463452290c06b058e0ebc1d583a3095a35b2229c3af0746088c29084ad06c635bc68a80951ae60ccc43385b508a6230a290c3af07560e8c6b642c780d60ebc1d18387058e14846b78d151ae60ccc2da84fd0e7e1d2437683d987560e8c1d78d6d085a0eb46b88aad156201641d082db05621e5c1ec8d008f2f0e8c1d786cb856634d235dc2b11a6a0acc6808121021514861d783a3070e30bc6b78d730b6a14843cb43d98242043405387fc858f01ac1d683af07560e8c1d08ab11ada35c421687b880d701ac1638fb90f6e1aec3658fb50b663ef425e83a11aa20ed47dd8557011e0f62365c6bb058e3ee403585af0d96)))) (q (q (ReplayFast.packedGroup 6 0x20484050b78906111285ac3c120bd42ce1e08fc0a15b14ec29a475783fe01ea0d9c1b30eae00ac01887051f651d5e3ab8f48a14f00dc01147578eae3df402f8caf02b2044c7268429024a014c7e181b309de080482486710dfa01fc0aa8fc1078242b400a836920e23ecc83790a7215f1ce427d50ad9f8613bc02f8caf02b2393421481b300b2032433d86c30e721c7c8389023036e1e1c7e385e5067242b41cc8624a15b0fcc1e0839f086a42b47d9803707fe02a401150ad86e6132c29787a58a7613ea3c3c5b30a9613f23abc05f195e044c72681251bae026c0ac842900a63f0c0d98f051e9200a427781b90eae197c06486950d86040403890708eaf017c657808106d21d5c7d983bf006e011c84483768eaf3f0c02f8caf010e10fc3ab87870b9e1e923c3c5590c4a0d6c25a85e50f0d42ae1009049215319c403d5049a0ce014c27782010db60054838465f89de06e432f80c8974f080483087c6836706cc6a942b58162106422241b39f8a06cc15a42b7856e41c20d9c05f195e3f0c2a08f7d010e06cc8404ba38e3e11120d9cfc30a823df429e8fc706b6017c65781131c9a04946eb809b02b210a47e184e9010e3c147a48029042206e483886bd0d7e207436090230366210e07080b0856b017c657808100be32bc7e282b5107307d403648278d0e1d0a15ac15900be32bc043908100be32bc7e18113024a39346eb842900a613a47828f49005208440dc82b520e2003c15bc6c301910ad604d805309d22e8c5d38f051e9208440dc90710d7a1afc83790670cb218ac39c874706da0dac42181bb09fa145c15a82b70b6616e42ec86f30eed056602f8caf0d023efa02fcfc300be3efc82481592152354c4138fc502860e1c1c2853b075e0ecc7d98fc102ba39340318663107240f481c8f7d0202152c0058fc700ee179426681ff205542a60318fc32092056402f8fbf1aa6209c7e283a1070e0ebc1d98fb31f82429c41c8f7ca14f14ec2a58fc70bca189426683990a5d20e633583410eae13fa413c3b51aa50566031882702b2354a413c0631f8620e4413500786b602340d94827904e401c7d990a1806e1c12803c0511f86017c7df88270cc619ac1a083690cf6401c7e385b309fd42760888750a13302340f2909581de0132413d0491f863f142a08f7d0a7a3f1c1ad853b00ba0234413508b811a07941215087842241c283ec66300c514e629c833909960fcc1b947578b66411425a8fc682b3050c02f8fc30cc640f40ac8756a0f310a408141599f7e014441c8158a093412403145dd8bba0ae43bcc6e50ef141de27e9059871e111a82bc4390c49412e0cc804aa0933f0c41c90d4a08b16bc2d98fc706b61564821c5e50c9d40a607681dea047120422250078842108c3128fc09c97077c0264159828605644228e4c82b302345d28ba902ba056c0ac8fc103be108c33d83691f6636ae01b8048908b40e4214884502012eb61358776949b40e42148105108b004c33d4843885220c604d81048feb108c22247518142042228dc0271e0906b61a387f480bf354c0d6805f0a36354c1da83b31f8a3f04257875102e906b60a1805f070a0ecc7e0815d1c9a1d14422419183be090a02fcfc300be064425d8fc70a963df40d68193032e1faa0c8c843035a017c28d8fc30cc640f44188fc51aa6050c0c887578eae3df20c8c53b011a29340c887ea949b02345d28ba9036a033c07780f31bae2eb40ef8a4c975b050c0b0815b1f8239342158744906314ec29e84e90a823f1c7be835b1aa6198c81e866b0cba050c04681e5048607fc03f800d20e23d220d6c84300be14ec28d8fc30cc640f438381ad09763f1c29e854b1f8a3df46a984af1f8212045d28ba9106239344a7801b014602340f280450e8203cc0d48a4d85120854121493d877e0dda418c1550856119c1f983f71f660efc266837d005601e20d6cd5300be3f0c0d685411f8a152c7e386f91f82146c331866b0cba20c481e893c835b3f0c28d81ad1c9a10cc08582b11e9219ac32e84ef03e206e478241ad9efa199c40e808d035a03840778dd7004a26ee04d80b080bf017c6a9493d82aa1d5a421c061004a211207ec061000201ea02fc05f00c6198c81e80fd02861d5e3ab807c81fb017c7e180630cd6197428d80fd10633934219810b05623d243e3c4ef0f2308040f7477d88f61db62d483230fb91dae1e083bd1f8a3ecc3acc20712ad03f60318663207240f407e8fc10d9705540dd8635801601e207ec05f0a3612bc21680f700c6198c11187591f660ef423d86cb1f8601740288f4903f213bc3e38937123a03f433d452b89d2081c28b451b9f86045c72688430a360e14295854b0a823f1c31a8fc502861be47e083b31aa514ae1d08385022e39340948dd71efa354c1da83af07663f147d98fc10a56050c3a2452b885a12bc01b847b08ee0ffc295451b908604a46eb81171c9a026c0128fc300c2198c81c851b0a823f146a981bb1f820f043ac8fb3006e412228dcd531efa02347e181291bae009442180610cc61bec81c903d0cd619743a5853b022e393404d805d174a2ea40dd8fc11e9213bc28d814302c2062c0af81df048607fc838800d00fd146e21684af1f861dac3be847b07e617443b68fb3006e0ffc28d8fc50a5714ac3c8451b806e13bc108851b0f27132c1bc4791885a) (ReplayFast.packedGroup 6 0x119c1f98376a2db006c086516b877e1ff28b4c20700f9459e10081eaa2cb08048b1c4ef20e1458608782b103e1444608691110211418e1da9062a2bf0484840515d8b6612842255159852215ea8abc21112ad1ad635a81dca293115c2cf8572a0c3026c6574fc38b520c8c2fa4f49864204326ebc21120c2421a467c8c706e2233a3b5cf491bae00dc3b583bf22ae0dda7a4cdd7006e354c3b58fbf00be3adc7e283f107c20ddc1de8fc11e923f0a7bec71d0b793d2621183b500a613a48a587f5001e45426ebcd531f660ebc0188dd704ba1dac7df805f1d6e2e945d490ff1c9a452488f8fc108723c1485a87f707ca3d247e1849b22b23df48648ba70cea0ac434f810f22b7050c0be515980b2020c840905503ca1554011804d0066078c07a8243055e14a42724f059aa63ecc7828fc4a293017c0728eb69e0b4524782515787c20fc28aac36709ed447e0a78489223d454e2f2847ea2a31b041c8514f8ce245360bb904ea2971fd43b386790e5145267a491458422421c81a8956a1ff026c899476b84ba016402f8eb7174a2ea43b590ff006e42cc1bc8f7d07d2132c2178573073e13d42d584e71e923f147e185410406354c1da91450a2a39343a681210cf2042c0a1807ca28b05141da807d0a2a1d2c33b50ff84ba43fc7268121210201bc04181f4a1ff3ecc6eb90ff1aa543be34690eea1ff026c02f8eb701ca00c41d7814500f219c433f91448ed709746eb805f1d6e0e843b583bf077a354c7e28fc1029e039424790b31efa081c0be911900f942ce041883e8ed7375c02f8eb71f6642cc7be8d5301ca00c48908fc107821dac7e2867120ce43fc78250b384ba42cc7268121228f020c84050b3a1663eca8a2c0b100523c12859cdd701363c140148fc31e9206e42778d5300aa0da41d0805f1d6e00c40a2865921961a3c1088caf21663f12866c05506d200c40a280172199097612e8d5283af075c0de5143884219ea8a0c0db080d413e274904e83cf07840f3513f885232bc2449039174544f61d8867aa2771b0422251398542098a343c6870e5144de1f387808feb12243fa4999844a2662898c11d225b028408647dd873e04342d587dc8dcb03840be45678dca159a657c1470856040228dc4f120e10976657851b04b943de2148145020220640be425da1ee3ecc01b825d1f7e017c75b849b195e3f0c03086690d3e1b0489b805b22620284011912d028605f407080470096079404a512d9f7e44b41c48fc0a25b06dc21c912ca26332bc12e8fbf00be3adc03086690d821a7c333881d0936375c072844502fa10840a19130a26f19a4360825d1f7e017c75b849b1c9a44d62148444a1ef3f0c657851b21ed44ce214814521a2040287bccaf00be3adc12e8031075e446c0308e4d0cc6199c81e881d00f21d9c0a18fc1087244c4050810f195e43dc782512b81e219ba87bd0f7225544c602f8eb70282449c6eb509f812e02c2358d09f0d620772897c7f7216944b6087912b85623d24894c4ef03e2411c0315127a22e0422892d03500f9448e0a18078a243053c247911f8ece44760be91198d3e19d23b3c3b322311bfe0a280c700f1097665783ef1bae009402f8eb71f8602f4333881d0cd60d043b38fb3087e2e945d480e5006e0e0438286ff07d23f14782871d016e15cc274825d0b2613ec27f853d0b7d44660a780788ecf32bc3b39118a23700c41d781450ccb199403c511980620ebc02f8eb707de375c01280bd0cc6199c81e881d00f2050c0a28e4d129e445e04b86e88ecf32bc01883af00be3adc5d28ba907de375c09c8025017a10cc3318667207a20744ab80790286053c7e080e507d202c42b98097021e16ac3b35115812e043a85ac05b2169444e1de839ea2230c84293476780b642d43b3510f8cba196a886c6830cd1442e268837aa2132074347474582aa1d12883c08d0fd544161d9815500f90b262d182c8a207424c0615101813606ea87fcf49210f13c40dc9086a1fb1e1406450fb89e21b6a87ac3b321e943e615181cca1ef06e47a4443b887615ca87ac15500f143ce331903d219143c632e8684a1df1cb423350eda07e255a022c1df00891d8633586630cba40f43b050eb801a01ea874c02703720184823858ca1cf408c02650e3a1924386338873b00c5437e32986510b3a17ea86dc3230b5217ea864c20112ad42de1c39070a08b0f84201503b8c560e42811c0f320750e2621190b6856b1e1403040738cc6018202fc05f195e020402f8caf00e642020d9c00d00ed056601b804680e701cc6a940758e3e0ad2039c15907663f041da8fc500be32bc8648fbf070e0e147e1806d00e606cc349903906821c7c81181f5208a13fa039c05f195e3d240898e4d024a375c04d815907120e1c1c1807500e63c1401481b90cb6197483850d9800a41c286bc5e508e905660ac8d52a1a70a2406a80d9004505660ac8f48a1a318ac33a80788367044c0928e4d1bae062e04d810082b3017c657808100be32bc7e184ef02b2014c0d98143210a42046eb811303163934214809b108a040439c86a50c560e4400a8007001e432c0ff82011efa3c1427d81c30a76076c12150cd8ce201e2865c07f206a41c2864c05f195e04b42c890c783ea01ba862c5b30a961402861c01b008d43060dc9070a17b13341ba41b39aa6017c65781b32173)) (q (ReplayFast.packedGroup 6 0x4a0e2cb82ba864f0c9c2fc52818c0a17662ca85d8a4ff080411840e981d21f440c487f08cbf00a432f527d876a4494843527b805a1bda920c3b5248140be81781c4a4f30f24388870f0e7640f407e50e5885204048728062a4ef171c22b52758b361762939d273020100b6016802f04d549ce1c28078a4e318cc27e526f847614d2936c08500d949ae1db91b883b3076410f52698bd2058423d5239a472119a933c6790e6947860aa81bb206e4782932c2ef06c5498e24583c8a4c301f492fd1770461187e19a85b70c3d354e2118d52a4bb08bc1498230a4b704840375259892e0f2292bc1b90b19495621683b9095611ea929c11921011e861dc87a0a4a345dc117524f8fee4672926c0892101492e0449084a493127c1e4524781ca05f2922c4f10372145491f9070a483490403d4a4d80aa0acc2788a4c82e703fc0b982d8a48700b40a48078a48319dc3a58516a47f1b0c3a6523d876e409291dc3b70f3948e639a867900f148de8439047017948d612d88b6a46710a40a28102a0e7081c8398062871b19c439d80bc87170e2c009838d245e0acc34992318cba07c28d7c12b235d48be1598104a45b05140c0869b0d321a3481e807d00ee0e14005810084c70a7c131522ba0da018a914c20100f5489e13080bca44b1214911c3a5079148862dd921f89d2176a90ec3a70a7e0f2290dc05b087a0e7a90cc7770bb1485e02a84ef05660e4436c862b0cba041400891aaa42b10a408052138912108c3f352118a9a13bc907c3c9240718cc27d516f88461c1c81e84890ece053c015916ea3ff47fc6f99203074248446f49213241e0f4a909c03709aa0de2907c4ab241d47de19d91f6a407480c6f49211875e33d2901d203241f38041d98cf4a41b011c1bb920b81a60d92904c447240f0ad4394520581260f6a901c3a1006e0ddc900c3fb07e146ee8dd8060a3ff0ea467a51fd804e0ad2885c03b221547ee1db83b9081147e612d8934a3ef129c0c248e384b6238a85ec3bf217947d61bb83cd077a131a8f9c3b907a947c620888c688e311c48f7c3290bf147b609b806ea3d71e0487d8402817302e401151e98a9a15247c351e7878e224249bc937126a0b4449c51d1849e24d48e882d5127d4796568825b166947461288936946b296c53f815514a926f6128824f146926e64b989a308ba26924dbd1d1193d26b64d689c7136e0b444de49ad935a26e416a89ae935b0b4c16b89ac974b015c5d240d18182099a066c0d1019a008a8cfc3a900f528d609783530b8e0bf2365d039207a0ecc365491781ae008a3bac40306e91036448888f081a225238ec595233e16fc38e87749223245c51a890d082e244251ac41d083228d248bc40b0822104c48b51e3875201f28f0c031075e01fa8acc57722b1477e36e8768a3bb0ea46a151db8b0a160c297464380720de2317c399072618bc321852ea3b308c48bb8956a3af441481b81baa3ab2aec4ab8bd2a3a719bc02551d187ee329240dc3bb1035473e8dd8062a39b13a41d3867aa39715341e446278bca189a8e4c76100c5471e2a084fca38b050c23b51c3813646f420c80b0a38318d408051bf8102011a8dec0bd237741b422251b9806e0dda8dbc423074a1b6a7e2c0571f8906ce10082310d8e1b14833903d0366458a8d6c73b207a46b206cc0d9019e011a8dac69f02f946ce2e98468a36304dc8d7c1f300d1143608b894e86ab0fdc02883890906108c38f86fb0e0e19ec1b9850d08c90d1e214818a808b03bc1a3834f06aa440c337809f0089098606283c881e303c413080c2808b023402251ad80c2000403c51ab89de07c28d4c4390215469e2cf85a1073d46960c7816ca3470c542eb51a18b360aea8cfc5950bad0cfe302830d067d1ece21187b2a33b10b41e0839ea337009c030502b800201823b7c38709f51b9e2f2902a8d6b1ad43b746d58cf61b9a35bc6b70da93d267a48750a33312b486b5197812e253a8cac13300dd464e21c919182321d428c7c4330219435e1e090d6a31b0e448c5c6c108854626088815d0ea1065602881b9032945461c4842322a1461e1f48572a30b0d6c12251838cf21c5a8c0c0872109197e04d84290cbd433604d90cca2ff051403c46af8d5e1d0a04ec09d0cad45f60dc81c2a2f705dc27d517988521b6a8bbd03d0d8945d62568456a2e7080481e906f20c600348b1517189a20a2287dc3bd06f13f0681e825c9f7f006c0254fb3887205b25d3c3af174d3c1633c80c89d6f0ddc726c3e90805354e1fb846697530eb487d4ba589de13ec478c3410db11dae277867a84bb00c41d7807880bf354c12e876b00b2017c75b8ba517523c147e0814f091e23c408c80a107de3efc2608423124a45c47d9803700460fb42b9843d021a06f4190828302d923c602f8eb71e0a3f043b58d53091e053c7268169085645c47d9803707de130449280bf009623c4270841d132945c602f8eb7091e053c1d9803107ee119c39a86790ecd3f1627786da9e0b354c12e876b00b23f1472680a11e0a00dc1de837903ae008a782c76b1aa63f147268ba517520fb48978f049f8b017c75b81450ed6014c12e8059174a2ea48b88fb3006e0ef41f783771f7e0fec214849b0ae6111421b871f073e139c27a8845076a3f128b8c05f1d6e05143b58031075e01e4338878907de3efc21487aea2df) (q (ReplayFast.packedGroup 6 0x146a950c42b0cf54a7e21484231cc94a66215814702054a3e12a8251021910ee21e843aa447124c911456984c20182166c56905994a06050810ea4fb41fc11f483b876220ea93ac0cf01e9143e1c3850e9c9702347254195804e0652866c3af2199211602a884481fb0ea407e5269842249f23a2c42b0e892e9e0188ba69753015c5d4452b8a8214aa2eac0510ba93f1e01b8fc6a45f10a4917438b896a49a200ac0150715469619291a487bf0dac1ef523b8122156a919c30d250146be04391ae86270c4c93a51a18626468282bc15d20ad0a8631b877e81a30a840684abf81a61fe2179c58705e5091e1238abea19f13c40f8502f8866045c22b5029832614327c3c33b0461304e18c821e9807023c91d4bf38846119a5dbc037150d2d260a1810e965b024482a4b018b5613da285c50b08d1143e21184850a0e143c91290cf08d119ce32c867295bf02448294a87811e211a299c5330a5d1a4e26c804a85bb12741e44247848e2a1c6098249049644a45af424785ba01bc5a48adf20522e341248247024a04c408c8133165a2edc5808c03066648cc34986ef05b12d268148b8d05ba09348178bf307522d24000806f00da02045968f87180644cc24f8b01023e2edc199824d048e0394059818522cf207434e4f8782423e1c5804b49969240bc5f983a920522e3416e824d048e01b40408b2d016a1a0c3899167180649242a68c12a2cf04840968b01165a3e1e0728f86a05f0b74936502985ba3f66041806c96930b74037474f823a1d3a1c1c0270cba4a3a16ecb4907062e3416e8a870496091c0138fbda05e018216ec2490496091c0f9808318262edc5a48b5f23561af435f86a90f3207140148adf0e92300c2dd82dc87072d241238b5f1f7a0e0c00086bd0d52092c0e24fc7876e02141bc83d709b601221c1cb5f1f7a197433b86bd00a6093412592291f8e0e0c32c4fc796be3ef432e867724520e141d48bf31f8e2a1c0138b489f8f2d7c7de86bf0f3218ac1008223043643ec1268249048e019c082889b16020ba40898bb7165a0ccc16c4fbd8492092c8b34f87849a09247c380ff028a2afa7c3c24d048e1a3c40e80b29e1f045415e815b020d392e725804720520122725c0350066408c7254ec182ba10e408a81089abb04c48404cb9884646f25e0c7290f0a02f229bc00b0d3619fc05844b3891e0fdc1d5846686173ef47e38d5d06162f047c384b319723f6429b8f0e86170c2c7605065840e41d25e0cbc11f7a3f1c7eac09103ca01342b090530ab6462401a877f0ef53ef694c8fd5011a0dfc41f8fbc9fab3e1c94f873b0e22198c81e866b0e9635741d48fd923d20f242458fd506fe3ef48509064a53f12cc65c919b1e1d4a6694c8ec0a53b492494dc0c500c53f6e25292469f9f081c8eb44b39f9e12cc7e34fcfa5363b043408fcf092e3f6a94dc4b300be4a662528fdb86fe3ef401b87051fb63f64907c3a70a7e13a4907520d810a00dc1db920ca52f034c1bb527b894a0f223b2c70f207a1c448338764a1f7021484050659fb613a4103906320ca14540158fbd099643ea3b4c6a90d79198621184468b7f19843b485be90430eec41052398ac246261db83d6a27b1e240bb8445216f0e3c27d4f5187d211343fe4ddf86d2108c1d5867a977f10e48c44bbb8852473a3dec3b322dd1dd60a783b30912108c91c4391840242dc914430b861612cc65c430b86163f3c04787a11faa108c1d9905b1fb6014c3de85611f0e3f64274839107aa0edc7de83691e0a41921c8c7bd1fb20c2c7e7808f0f423f54211905b1fb612041e583911f7a46f46ef83ed09aa190c3ba47bd811e416c7ed87a11faa0c2c7e783d7076e3ef41c88fd886170c2c3de8cb8867f12ac1e9430b87de377c0128bbb177e05c437e853b0ac2154c7c38fd91fb6081c03084e9076a19ac331834108e61d2c81e91c724ba08c4295906300fa0cfc185927a8dfb12e404783da87230fdc018836909d20ed40298423090603241c886db0cf21cbc37e846506e6144403d4e5587c210025dec4232279156e2ad90408f5f023c3ce4537804e2f045de80610cd6199c33483410d5a197440e86c1209e3f6c7a887af1f9e0fbc1f48ddf01ca3574058853701363f548978e549ea30e3c27d8f51037245f411391628a6f053c1d980bd0cc640f403e82011ea112ce04284b3009a4a5c02344b3810a416c7ed90811aba0ed425981e50ac201247ec8f511e1e0f6c1eb802b09d206e4108819d0772432c760814f1fa912ce04290811aba416c7ed8f8725323f54259929b07b63c3c0ce85371d8112ce94c8fd501c2357401580371f7a12cc8908ec0a537021494d52999f0e02146ae905b1fb60ee41eb853b1fb24a6494dc4df00914a66274802b20c645ec3385297806e3ef42598ec1005602146ae905b1fb6076c0f28f871e1e081c29b90631faa19dc1dc847307ae14ec11744b3810a42046ae905b1fb6492c0898ddf1caa026c94c819d0966441c94b5299a0b63f6c1ea83db0772158494bcfd51f0e478610391e08baf026c8f04537840e053c93e8f5085730c4c2cd82b90ef2175a298c537072a14c294ac0d301e94a4e2cb85bea177016c02c90ba8183030489c5291a066018a947c66b00c14a3682391628d9f1b74367528b863e0862944c579217d18e631c928785520732942c12f24ed) (ReplayFast.packedGroup 6 0x4f6609a8a5927af297c0dc8029219a429c53753d5a07a4f32490c0f704a229ac159892107de04e29e9c37f14dd4f4681e903924294f3e0a1825104aa295452d814f021e10e453f53cd80f200ac2914fb384ee09ec1288255020e3ecc94753cb8cea1a7c7ed4fc19f82198a9e4c37f15e14f1e0a19280a7874f0c37a826d04f6020c0f2804d210603d291ac5bb24694f0e54b8a5d160e466c335865d278e4f0c59753c7a1420dfc58a53c582aa2b8a9e1d08716194f0612d82b311592e8e24f8ba2a14f094c12a90a6a77304849dc53bf82864ef621c810ea63f09441278135263d4eee1088b4ea527048c9dc50bf88a24ee237acb0f0042148c01b837f16d91b762bc92928da715e42cb86f70dea1b4c36e90bf057602ac07b813aa77310cc94753b7a07248ba9dad19b206740cc99740098012003c8e653b38d3205f2526c09700450e1e81c838714994b4e05082c125a54ec631193af8ca6193c2c785e905114eb600392dca75741fc9d4c26f21bd41b6836844a8d5f1abc0e253a783e601b29d2c71324914e8e160810ea743127c91352f586a24bd216fc25b0b6a0b7a9cfc4ad0c9e0fa42f08572a73b0ac408751158562050c88a539b817a199c40e802704b602da3ccc4a90a860f220b9c6bd0d7e2074315879902e602ba9ccc0a125a54e5e1599386a72b10a42be46f1977a1ce216fc2df0de2140232fc0570cbd4ae62dd844a975b1b8415d433186622eb2878c0af21e246aa877d2b920c1062e21590ef03154e4e05e9383a70619a29c8d081017e011a458c25b07ee22c295cd2b90e6b1a5439a538f89520f229c6c8450e3d02be014825b015d4e2e1fb8a32a713034c203481186b6157c40853878372433a93dc73b0e2249ea9c2c25b03893ef612d8fbc80d307cc03440ff8f6e03fa56ecadd15b60a229c1c6c107114e065328a6305111aae05b86838d061aaa9bfc49f090a31ca89cd1390099440e0679102a6fb305460b8288836b0d6c25d81b485d70bac086537b8b8e4c8a9bcc4e900c94dde2e28572a6eb048c96051e7a3ce224a49fc2d7127d4dce15380f4820703fc0818011071e07c29b8c15b057a4c6290ac1450c6a4852171c2e3021d4dbe0309047210d0a0e141827101e90886138822083df0ac410881ee870f0acc1c3422184de08821c3c385070e0416082801103e14db61589280a6d7051c680536987ee28e624685d314714d9e5528aa90ae54d961d38d7ea6c70f6c35b84b720b607343bd53618b6e112a9afc0a126bb0444061535b875e0ecc7db51b3876a10ac0aa91b2a6b3053c12e512b809244ac0265357855e03d29aac21526a91d4608d87508d6f16142c084e483bb0a3485f86b703b909d6143827501e94d5610b8288a6a705149a65351876a1d8219fc3b9067d4d2e2af934aa69f048c084534d856646ac00880fea6970d4411f42df8b6a0cdc16f534988aa1732845c35b0abe422a99dd33b211543f6210810e8a6713a487e42a5899a42f4321852f0a66100c2b682a4a20316cc99e503b80a210ac81d9100a68f00dc1bd53458972115a9a1c5830a614d061c983d6a67f14f427485b50bb54cf629e92e2a67709041a781faa67316042c18650a66f16bc32940938ac6024a99ac5af26671744327403b8abe0efc266803b0c864c940ef4093812612f2998c4e90a7e13f2997c4e90a7e13ea996c1ff047d4cae1da932984221d863b080608077157c01d53278876043a25ec4bd07b543ae030866b0cc6197481e90eb22c54236077908c80770efc266870509ca190c01d858f05124c9610b85e70a611a2e0fd823e8aff12dc40d457d8b661a2a289c57d0afe144a991c4330246115a990c4b703a14c7e22782fca5434a84039531da1423c42968c48f25a119862448660a63707fc9675319822e4ad298bc353022a06ba98ac5b30bb54c4e29d8500a6230cec0c2530fa5963d4a986c4950676060a7c3c54b1f0d4c2e9658db8a61310cc08753078a0a1192980c3a726014c161d2901aa5430ec495045f1895e10b42f85303824a030a980c4e90a294bfe2928500a5fb161c2c18338a5f716ec28052f9840613c40dc82b6a1cf079c873476b80ae1daa97bc62904394bd62e38652a5e716ec96352f182861d3a970c54125c14bbe27483ad0cf54bb627483ad0db54bae07281848d931a7c36452e9863a17e294cc2b325312536159894ca5bb015496e5175885a45d2973c2b105b54b961128182a5c713a427e50778b7641da970c203046144b608c912ca5bf108c25952dd8852473296dd06f22c54b6627784e91e854b5e24f8f9ea5ab000c90a4069826201a2969c11b02194b461fb92b8813f03ac04f80dea59f13bc86052cd8852485a8b8c40f22e20de2965c34109de41348bec65d0d5a45f411390c0a5931abc27f52c7830a1c8422546eb815e207437552c58e4e0d0486246d589d2150436a46f18de21d0a961c01101694b0606780a3129d4afe6ef871f24254af60f084cf09c94aee051810ea573051c21584668dbf05dc36346578dbe195a95bc121256b10cc08552a180aa4a82940c43925014ace8a4839ea563048c08552af86360d72901d20324454ab624492130e421f8a955c7090d8944c62199130a553128419b8180a54f0504940813ea54b10a4223451b9e3a3ffc28d8f5ea547121424e8ee286fb16141be451b8372))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc061812512e62a0a07cc57101560fc455d80f9170e1eb400b868106b62a0c1c691d48f5b08045ae435b970e09e413b86a5214e2d7410c82010ffe07e409787c881f3005c13c827704da09ec07c835b15fe2b2c3d683ef0b222b74541809b004a0184333881d01621fc607081588f5b09e413d827704da1fc456e801706b62bfc56587ad150602f4333881d004a026c42188ae8f5b46bc5d98b450f5a2d72457c0f9159605623f8c017049e09548358c01092e2b2c07c80170ade049c5d985cd0fe206740ac47f184a2093c45d88b305aa234a1adc7f101f3005c1278acb133e03e457f8863049e0944456856f022a045c5d98c010b9a22dc16985b7115e0d6c60c48c38226420207ccacb049e267c12888ad002e03e454191af15c503e6565824f04a2267c4568abb168a2f4c01883690752009c039903d00f203e44614ae397660acc5ae4acb811a005a4cfcabb17a600c41b483a900a6005c128899f235e2a0c5ae8b450372009c0308663207a195403c8143020e2bfc04d80f915b6049c432410784a20954083499f802e09e413b826d04f62ecc5658a832302267a565cbb304f209dc136827b12e6267e56e825b168925ce00b824f04aa0fbc07780c30222300457f89218852125c8e748c3832a2d7217cc34f05f121d6338873b2335041e08a81068f5b094412793c080d3121465c4017802e01a413c827704da09ec3d6887514aa08049c04875918621d4850891f86fe2a92461c069015a1eb243ac0690f5a08045ae854d07522c3493d806290e31c4438780fd8e7640f407e47e594aa05149e747ad80d2088c00b83c5012a09e413b82190f1707dc44440ad815a080c1038a9a847710b41cf422da2ee08b2056cac104022d8200bc06904461e2c11d827904ee09ec00b82190f86059c3d680ad160e2ccc54c8ae70402051448f806710e11eb612782550262357401e80c2815b1e2c3e186a5015a1eb413c827704da09ec5ae8add17a62aec4908afe8f87047c7d947ad80d208ec352802b06fe2d4c55283a9040248a4339d035259d02b6352806915962c345948b15152e00a486492cb0ced005e3d6878b00de04c408f806d23da01a4111823b005609e413b827b0d4a00f40b382190fca06e4056801715f62b645e387c3156502b60dc8057162a2a5c5718acb06d2432404d80290ce5005e24f801715922a440a2820112e5005e0dc8057049e00a443a8a9515e208041b490c911ee267c33880ad002d21d62b785710852026c222871f207a40e432a86ff06d24d9a3f2cb0d159e2d6c5748b531536026c1d191328f5b1e2c0378131023e47b411d8b0716822b9c566849f08521114015871f207a40e437f8a988f171e2c352837f173d1e2e034822303ea1e2a3d5c8af11720b54461478b84ee09b41ae856f04a2093c037934913591bd68bb817e8d5f0e3c22443658d5e13fa034c6f5278601a42b8856f06ca0dfc9b3436586ca2aea352c059214d0d9601b823b14aa018c3358341265e4284560423b80b2148a11ac711235a1c3a034c0690476018c1d481450cc640f403c802b04ee09ec07b816700c619a434f84a502fa0384291804b008e08d43f2423b86fe01a483e83a904da09ec81e906f04761a9401b878b00f2050c577852307de0d9456480f501ca012c11a87ac8f1700343d58143029e01c4577878b22c62ba23d5c87515de00dc136827b0a460fbc07a8ac901ca1eaa577c25104aa4c2243ac03704ee09ec12981668d4b08ec81e83a904a20954578805b0866043c0a193cc847740f41d4825104aa1a9403c807b0ece050c11d87f115d208448508b028fe300dc129478b84a2095457f93bd18111a9601586a50f16094c57f478b8056003483783a904ee09ec291839700b60e74574837702ce2bec8b18211093e45bc0ff807116061fc457e87e50f1611ac93746a580562bc4129c05b0a4508ee57893bd179501a6129823b00d21a947d9811910e715c41f846a580b2429c9e4413d83e604f2129c23b00d209dc13d93b916a2059c56482530d4a020c8d88ae915de2b9c3c6c1b906c300a49c24253a77240f4129814f15fa4ee457f80590ade09dc13680832362429c5748aef15e2455c58186f9160a172c1b085b5066e230a129c05904ba429c578423b80d20ea41288a5b279e016c11d913127aa296434c8fda8477016c5418a79047640f4387849f243a2a2485093d284770ea49e64069875208ec0348a7908524f445d1406984ee09ec07b816700d202ac0a280f70106216c9d3813c80d32cdc02c8145075215bc1298251049e0954041878d10ea21cc011802b00f219c481e870f263e2b6403485cd219a2eaa98fc7890752014c24f842924921b6c27c8446966f05146008b3715b6020c2b78251049e21d4439806917661734866c2d510fd2cde02c83a9013644cc01890a717a508ee13b827b01ee059c59b823a96a3020c3a44b37966e42ec5a880830e922b3a5a8c145049e020c4398b3304b62d4259bcb37217704dc0f9806e966f01640a2825101061d2443a90a705662cdc5cf8ad3124306e43e1c029219908ee13b827b01ee059c0a2827904da08ec4909380878f1c3c90e423b84ee09ec13c826d270242ec13b827b01ee059c0a287c310b624749eb823b046e2964493931f078e249285dc27704f603dc0b3814527b204d425290bb0fe1) (ReplayFast.packedGroup 6 0x197481e881d1766376c1f78fcb0936473c1c78f4d040243025d9cf0b004e09147c18d5901ca02c400590631fae42849ae8fb8848b1a4c02f8dd91e960244349805f176a2ecc91d8fd50ac22b7c0f28035006601343bd907f26ae091484181fa9e971a4c02f80910d2648e402f4dd98d26017c5da8dd89603125c2224693976a2ecc9ad86931d7a3d2c1f78ddb07d212940728fd3196a009405e90d70cce050c40e89bb0162394404b805b0866043c8b58b011746028c0a78d589fa74d6c8598f4b00b24d6c1f48bb5176610bc8b58fd7074e0fbc6ed86931d7a3e0c0fa806f024235647e98e509e974d6c3498ebd1f96127c7a58cb521663e0c98887110f1200dc02c8fcb176a2ecc1c484450146108421483bd073e39441bb83e10ae60fc42d5912c9e97018c349805d1f963af424f935b006e19ac33186670cd21cec32e903d2072207434f871126223e0c6ac83a91e9648547eb8e5103ca012c070817d0286053c0518439219e376c0a08025224d433e02d803701424a0401182b1036e433c7a65311a6b64edc1d39310a76f1a4c75e935b2492151c98851bf829e4c04287807c8d274edc7e58693014612149ad91bf278232d28dfc0370146410c85c8081237e39440c3819d1ab2055443d53c1a6b600dc9db8fcb0d26028c2428423074a46f46ed8847011a35647c18f4b1fae151c93cc20724f11a4e9ad83bd006e0de49e08ddb01de1a4a9e0d35b006e0ef41bb83fb276e02ac1f8459d877a0de42ce8b3309b2412c0ba53b7a7824edc6ac53c18d0232d4331919b1e154ef60469052a76f41bc9ad90a11e163f5c8438f4ca70b40f4565535da1c63d329adc37f1f714c468508fd6a613151c83953018766014c81e867b001e1d9a977c53f26014b4e25880a2a2e300dc8b8527b8286055423d80a29fa30da49774fb7876a0514422866300c2000400191328c4f0f043134f4b86fe42847dc4f09800200141c84d57a4f6466a051cd571f6e028c02f8f091fa23d2c8e3d08722d341bc39c932e9fa705149e5916896bb1c445ae870e9f6f3f4c8508fb7014646461bf805ea30f051449248f189d223c48274fc9a1f60124023819d09be0f6a75dd04f196705e43ac4baf876e2ca2051c0a31fa6416c5d780851965028e8c88baf19663f448c3873f0e861b0431080a3061615742b1c08507ad028e0518fc90b66158c1ea84810895158e5d78cb30ac6022475d8d57040e3e1a8c8c56307760edc6ab8fd31f6e1d643388177230f158c8278fd09f030cec1854e4f8cd619a41a086c10d5d2ec627491c68d5f1abc27f4baf8ac63c247e8919b004e19ac9658f4a8ac73e040488fd11e12393c659802700c2198c81e92d30ac62ec45d791891f6e355c4ab81ff15be07941218035006641fa727d2d30ac63d2c0dc84ef23123edc1b485631e96015c8c380a31f922ec41eb855b26820e847e98d57042200c415b90cb0852050c727919115be0794981c035006601349ab877aa5a70c2c0518fc90b66461c75d84a108961c9c1a091010ab63f4a953c53d09d24c528c3cbb11bb3024c7ea40a39e960fbc6ec80a31d761a04659808f09720f6c29d883d1fa13ade1da916881470fbc0518e4f1aae05146ec80e5230e05f4240809b1d6e0edc7db8acb0ce219fc05880291e11461e0a28dd902e21a6c34c873b207a09747db80bd241a32ca75bc0a31c9e355c0a2817102d23adc3df81389d6f24942539321061507b60f686748147016c2198eb7073e139c0518bb1175e39346ab83ef19664d6c1f48dd9004a1fdc7e993291e953ade7e883ef1bb20eec7e984e91c9a32cc032853b0a8214f47c0830b012212dc1ed4e4d810a457a051cbb1175e028a01cc0391c99028e02d8433076e0e7c01b91871d6e0ddc2d580a301b6043a822c3750c87190c822529588da4112937c08f097b157425e52519fde379c9c98fe8a48f13bc79c51ed83fa1032876c01b0091294e00e8048945b43b48cd4a2994a2289c303ca5114a518063008a2714a228a2300c6070c1a18045164a538c2e294a528c61b0c162942514c6070bfe28a2528c61514a11d8e2ff860914451c0e3818762a3ab494403d51ad891e491a81bc155068e40dc12e516f90a2232e20e88ca856b1fd48a5872900020ad2889c43d25a520660a38fdb10324182875c0e521af429405e50cd829e121421184450e3e1ca4360903d0d461c4c03e818104524892821c113217132e69db871e981308048754baba54e46a25d1c43900b6444a5cfc69b0f1211125aec68d207a485259bd03d20c52cce1de8b29806e0de426c8048960b13a42a086ba8daf0ee436b4b0389460f2257fc4b520852bee02c882990524672578c49f0a9a4924388878902ee41da2bec0630cd619a41a086c10f0e0e3c2be4ae981121e8240dc4b110352b9e045855a8dbf08043c386df1f0d2b8e2a383a707912b7604787a09597051412e499f80c619ac33483410d8225ce82c84fe8c8b018c33486c125710aa61548645039922ce0d482a72529221e2a4830a8e0310b486b87010df1221609290b89107128498843e787ce035c0544695910e22141148882820b1a543618104915f1a3408047c9849e0954077935c8b1b00142c642fb86a60bea3d6c24f04aa4c0a3abc02b0ead0d6e10080ad21422d4a17cc251049e07cc17c40f981f22b6c00b824f04aa)) (q (ReplayFast.packedGroup 6 0x2e660a78eb6839f073c0114b978ac248123aec5a50be515de8198062838f15dc8ac8f7d0eb907060e38005038128ae0458a1183ca28423dbc2b3253206e43db91aa9423420c026497394220b4451147b18f82112a3cec78902ee25ca389c4ef037213fc3d881f08b7b022c1eb426b828649a2027c04f0b7a3eac3898eb304d612043ce8f9d07721efa3cec7131d66129413547138f3a013a135c26b1ba605c43898f9d07de13241bf8f93006e1c146a78faf1f62159410d8f450a7e08444f94713809e02146a78faf04d6374c02792531c9216f47d586d71f4a10a46ae830b0b76111c393871f0cba40e49a98f448def05dc280404f995616f47d5826b1ba62e5c0278b9b1a9e1bdc1dc8f0107da009c2b98437073e3d143fb936f1f611bde37b8f9306fe3e7237bcd4f195609ac6e985bd1f560ef45cb804f17363c041f680270ae610dc1cf916b1e8a139c9958fb08b7b16f43898eb30dee3e4c1358dd3006e020442345bd995628ac7ce85bd1f4a12144e8c423239d1c4e2de8fa50fea28ac6a7814f1f3a16f47d28485074a108c37b8f930e3e1b0481e870726022744389807d08d2139c7d8922503fe17441df90ac92ef019c4bb4a2b88b216f451584c31d661bdc7c983b707a614ec37b8f931f5e0edc2de8fa51a9e3d143de8b9589de42ba515c6f71f2609ac5db8dd292f3481c1c448d39bb61f721e3d1cd078d1e7613588851ba51bde37b8cab04d6374c6a7803107de3e941fb837f0eea3e749258eb28def1bdc759826b1ba60fbc6a782b51f491bde1fb837f1f3a0dbc22c826b1ba6023c54380ef0066013420384e122dd16f613583ef1ba509ae13588d30dee3e941f489791f3a300c20084b9011e0f6c26e891101e61e741dd8fb11f260da41d08d4f1f5616f46558b9717363ebc27484df207601248768e490cde056c2864979972a234c37b8fa507d216f4655802504d62e5c0278b9b1a9e10bc8b58fb11e9225e4515934709b23af40cc81a708ae16bc7d7853f243d28ae7d586f71f4a122c1d2826b07e60bcc2868e49031705540c54979806e065c0c78ebd09c2136448880db23d5234e5cd804f172e1bdc7d283e9249e3ec41358add1f3a16f46558faf0a7e4de237bc5bd195609ac37b8f9d15ba234a37bc5bd195602f439d837f0e223e4c4bc8fae8b7b09ac37b8f9d2086392404d86811f4a10a485c812b06162c042de871e8def09ac8218e490d023e940408add1f56353c7e483b302aa00dc2418f9307ee1bda469d3931f551bde1a3873517e509ae75980e50dee09ac7dc826b07d23d341858eb3145632ac01286f7172e013c5cd8f9d017a12945cc86670cd23ec440e869f249e02dc97584c705ae21ac22a88d29e9b3acc5158cab0dee3d347d28fcb1f3a02f433190391fa63eac24990611c92048c263886a9fa73f2c7ce8a2b19563acc7a68fa5172e013c5cd83e91732493c7d84fcb9e9a3e9437b8fb98dae3eac75986f71e92353c0728f93006244827a6c43f04d728ac655826b1d6528ae51586f721023d342a98faf0a76353c7d88f0109d213ec39c906f210e3d127a6c3db07ae114482e4a2b9e9a28ac7ce4f4d9f3a3acc2528fb11f3a483c7d74b99817a1cec38884a5243a3eba515c37f21423e4a37bca2b1f4a3acc37b8f9d07d212945cb804f173610bc7d7920f1f6245ac5cac37f1f2528ae37b8f9d1d6612946a78053015610fc26483f107c20dfc7c990bd006e0ddc7d78fb10aca0ef490e853f09d23eac3888837236d1bde7598a2b010a32ac135cd4f1f4a02f433486c10d3e199c40e8663207a00945cc8b950dd2039424d800b013202dc8de844b02fa06141c2814d05ae0a2c03d833d0dee3d14104826a94573acc5158085195600947a6833f1a9e20747d5869d1f07053c8d64f4d9a9e0394058800b22420cfc7d54a5187720f4a515c3d1079e14ec2a98fb11f5e13a403287bf1955274681e83a5084646fc6a7497b81ca26ea32fc0310cbd25e624b921d21423ec22ded039245e3d122cbc5970b7a477c15d40bb8176099a231c393072a16b222fc97913c2118c4e7445d8aee41ec8ac445b88b6272c4bb846313b1116e22e897508b625ea22ec45d08be2742513c601144e29445154f4b8a9a14fc7c24f49806e056402490891e1713649a34ebd806e012a300c5d10c011d8e30587628dbb0b5436e4e51893e4a8a5d4c369175114ae1da852a85f304ac17c4ddb81423d222f8c1610be1027e019809e9ab3033c8d24cb581b64a5206bc0d7226d2c6600b8b1897df03e45f74539878214e21aac3b106a91f7602d87dc856f015c15b4bb387324522461c5a5073d1a4e089924c8baf026c8eb42458d26017c5d98cb5048a3f1c7dc42458d26017c5d98cb5010a35641228f8300623c2c7eb820711860ee405183f70bae3af4890877501ca3f2c3a48dda8baf1a4c02f80850bae3562461c2451f061a4c02f8d59176632d47858fd7040e00c404290810f7e11447e58f4b01460fdc3ba8ebd0baf230c4428e510bae376a7a5c69300be2ecc65a808507ae14ec3df82451f0635647858fd7040e2b742588ebd06160cec92f87589e171a4c02f8dd9810a416a5dac49b239d2ece1228f830d26017c6ac805d03fa2ecc56e808f24de028c82d830b1fae081c2e98889064e22625d9cf0b004e09147c18d591d7a018433586630cce) (q (ReplayFast.packedGroup 6 0x4940888a5b25ba07f4407438786b614ec5c78b73002e03e427485651f4a0e1c56884fb0e723eac094812502222de45338aeb275a48827d5cb7307de0b3c00b856f0b9a252e8e881fd0f5b03bc3d643878a760d6c5b980f90aca3e941678b8f0ade093c05583871f562de42e685bb23ca252a7d5c0f909d2005c34082cf01f2299c01285db0b5e07e48e843878a760d6c5b980f90aca3e945c784e9002e0e1c5bc812d00ca299a1c3c0f9002e16ec99887390e8641bc3c280bd14ce044c5758387169d3e965b9801701d226f41a98b791f4a04ac08a812714ce2bac5688429017a19a43608b009f4b2e3c5b980f904a2093c17e85af26621ce48378b8f169e2cd48438a9e82f341340bc92289f3b15c434083f09f2740d48cf4f8592ae45dc7c34f4da0ce43025add0fb08a21efa32fc369075e197a5a0caad04022d5a48fc3a90ec10d6e2a885530aaa14ec1ad891e917b04ac0fa435b97de0d6c0278a9f16e60ea400b868116f216cc24e83c90e2205dc27e84ef169d0d6e850835a916f22dc16888bc86b72fbc13c827704323d3400b868106b62b1c5528a9b15660e8c277849d0f0e22a631991ca86b715bc00b86810b9202045a08bdd06b62f1c2d988a8968315bc2e4801716822d9c5ad85b3112e3dfe0fa8f7b825642025a0cf4b1a9e2d3424e8b40923f42842a98bef0aa2155429d891f16e63d365e18b3d16ae3d2c556491f9e9a2fbc031866b0e761974388891f07520f247bd8f7d8946013a7bdc37f16722d4c1ad92ce9e9b2fbc13c827704da09ec5338a6f2702297c52a8f4b840219cc8644f49a17a13d40b5451d9d5a14747554f3789be294a785c1bd00453a9621c9398995732ac2d98ca68ad715ac1f84e3ba07a19f236fc4ef0dbd371601288869a830e740114c9d8bfe1c724d3c49909063372443c0bd221a02da31fc63f06c51b561da86d48a3b12242428ea889b7150410189a686f3122c28e41d3876a13a499441cf848a221c02f418983a6073a074c1891d4a32740748add00bd03a66a08c9d01d20dfc7bd8037077a36ac26d83789a8332740c48ea501d2350435c805e9a8335040c48ea5193a03a412281fd1b8a224c25a91e89b8b07f48f34c9d81d206247528e3b1e6e3714785830b014612346a08c9d009a01240768037080e3dec1bf83f700be07f44e5939309723dfa79bce3b03123a9407490949e173c2c7bd80371c7603a40244f0ba32206249378ea49c7738ec02f80e906fe3d247bd4e3b83123a94937830b1c76028c6a080e920b6011c26f824503fa3e148448f490a7a3dec1fb89cc949b016c5264e3b806e3dec02080330146350420383f703fa23ec20e84e1139d35060c48ea5110a1a040748d411ef600dc1f8804907c23c2a6a0cd4103123a943408f7f208638ec4428dc5206e028c56e91909ba7051436593b2831303a40c48f7b16672ccc7a4418983123dfc0b880e906de0dfc02f86d70146350424783f7029e0fa42008dd3193a42048af84511de705a44c54dd380ba07f44474baf83123dfc565825d25e238ea5cfd03916d71a648d64189848a2dac051818900be0ee407483d509620c2c2d983d70a76120497f844a96d7062402f80e916d62ebc7bd4b6b9a82053c21180530312017c074836909661cb4122905b25da3e122cec4f5073d06266a0818901d22dac023802b048a2e6c71d92530b392dae07481892106167664e83a91de6466c39d837f0e2216747bd4189831200dc0b880e902b2012407082ab16d6028c1de929701e92dae24f850b8846053c5cf817c83df053c21183a9093e19c4388872d00fa142c92440e981d2374c388873b01023d2a074c0e91efe3d3402f8dd30e221e240f7838901460fc41f0837f1ef60ef48dc41ef9e9a02546e9870f207a350402f83a901d23dfc388868d1d4a485471d83ed20ce2dac5b48f371efa028c89784391f0a44b427881ee9efb03a47bf8f4d00be374c3878d4108460dfc9808f7b09e21ef41df8f849e9b374c388873b010a3d2e0318c9c9ba735047a58ea5011e017c1d480e91efe125c6e983c89e973d2c7a68c9c9e9735040748f7f010a017c1d492491ba709146e98f4a9e9b3bcc0b88d4101d23dfc02e8027012a0184335866906821b0415a80a3077203a47bf824522ba0c2c40d84b11f0a0f4c27487a49e8b377c330c4f90cc116762ce92489e0310a42244ba3893216cc95247b38b661eca074cba300be03a4051848b1e023e1490782449e032e8c02f8dd386fe42847bd40e99746017c0c480e9193a2e8c02f8dd307d210b45b5805916d245ac7c283bd073e09141f78dc51e023a942b984a50b4a487423d871702861a8c7ed4dd3877a03a464e8ba300be0914240805916d62da47a8920f1f092e8e0748085193903a602e80e9011e3a946a083ef1b8a00940728ba3014614de0a791210a6e46b25d1c3ef1b8a0cfc29d8245107a3cda074cc9d00be0fbc6e2809501d2350405183a906fe122c7bd802500c21cec38883c90b3b42846e9418986fe3dea074c37f1ef60ef401b8d41095e10b45b58b6907d23c041cf85731746167471d847b031e06243d484af085a0e7c93d841901d13c06257842d072a2ecc2b981890b4a11ea759c053207a19ec03c84212389392681f87669ba73d2c1224d4f87521d948e54b9b875205148998079002619c481e870f263d) (ReplayFast.packedGroup 6 0x5bc07c8027020e2bd407d8b56820f2ab4128805b0f92429c58c8bc300c2198c81e825304ba4f1c5f540fb82de009c55680610cd619748438bf5214205bc01380f9155a0fbc5f280610f0a10a40288bc306d20ebc06484ef17dd03e60b7855b01f22b5401281e5167a041c02680fb01c2017c12d8886820f05bc2ad80f9167a079456a8aad04da09ec1288255011a466c58c80f50cc63af40258253207a40e45e1802b17d6097437f859081f705bc2ad8bef01f22cf40f28ad5004a2ab402e805104da09ec829883f009a00ac5e180f516ae0da41d785cb037213bc0ff916321960adc35e81430cb2041c07d8af481f305bc02e801701f20b442e581ff0c1213bc1c18acd1532009448f438381f20e0c967460986fe2d4a2e5c1e5011a044499d4591a77e2bd2129d03d0d961d9c57a802b04a5156e088809123120444048827904da15c40f2936307e11426284814f028e2acc5778a948a132adc5ff814515de2bf2204c25104aa1fd422284210852043c57e43658846121490442fb88522c02127c14510b508e61fb8bfe82df0bec11c8a7501220bec11c811114ea05bc19f8a7f0ade09e413b857104f646242ad83db14de102454484d30bf612e452e816d0fca0d920b7c2fb047229d404882fb047229d4088856f04f209dc2b8827b2312156c1eb934114de2a2426991fb077229fc2fd824f251e05bc51a836587ee0be64c789910a122632127c57107e202fc3f542398ae2093c0458a2b210208e422883f0849f15bc128824f06ca021c17c8591230242045f7805f17ca173459e8ad516ae044c2dd825b15ea0acc50043658d4a2f0c1b48aad01060ebc59e806d17de2d5c0dc81f309de017c2e593b924a62f9456a85bb0052096c1b245cb955a2c6413b827b04a2093c57a8167028a4b341598be513062d4412d8ad485f715c400b8609010e164484283f085a3212400b423982220f6a056cb35015a08e435281f684732db411c8b8f05a219c417d435b811e1ae217dca9f22ae2d3a168ca9f20ce08e45c79087169d08e611c81f7015908e6056811104722dcc00b88bd217108e61dd8562846718045148a30815b15bc128824f015a2dcc00b823314ce01b4037812d033e04ac5b485cd135908ce5c380ad16e6009c030866b06821ab432e8017169e06e427781c5235613fc27d82330a92013a119c251049e16bc16a82fb01d102b6056926d14cd02b65c38a9f004e2d3c27781b904662de44398239171e02b49a8423984a2416c41090a1011e12045b68061161e446c33182b515d640f43228b7f08724e645d74233804e044419f83ef16fe2b443a28fbd15d64a4c07441258b66013a088c1110ac20d6c09281110ade09441278aad0cda29d45f786ed046608e40f9805f16ae08442af8bf90b9616d416846ed82220d6c3368fd914e919b61ad8aad024a2d5c59e86038706421a2ccc66b23350b464f689e705a227a21adc1250c060d6c2cc81110c13005c046883f27a5166601380f9206601821adc0f90aee297a092c11103ca0d6c0928bf50b320442301c017110a3e722ccc017011a01241bf803717b104962b0811186b602b41ad8125171e2a7c088853b0b322db426a923c8b3300c45c383b5215213a48bd412589aa0492289c8a1114e18244554371846218142954125822248f41ad812506b602b4088855d247a09e413b821f0a760dc455d8ac715322a9454d84e9075a495c83790670e721d1c26e91010cda20ec2808ab3156e12ac186437186b602b4088855d247a14ec1da837116722d4c5e98bdd24ae45cc83387390d8a1d1c118866d0c0a14021b8c35b015a09dc2b781110aba17d426f8279043e14ec4ab867708e608c41b8851307a202140fb89ab134a183c60c8b4d1e962d9a289c26d04f6013444481f703ea43ec09880f486e348f42b8827b011e228c3c08371113d118687d88bd24d902b60568b8f27762a7a1c3c207076a4752186c5ff0c0627d2092c27904ee09b413d937d171e2d2c5608bd91e962d82088c4df06b60e1c0888125061a03e40558ac107521184544802518122d82230cf9d002d0c3600b86ed0e721d0c83787850fb500261d384e90e721c2428987430c4240f4103852b20c601f4118925d061a0024230802d0b3248623edc0ab04f209dc136827b1f3a02f452f8a55210e4e02376d32f01f116561d384e90a2640f4103852b20c601f4118925d0b2a0c340048461005a4862092c125155910560188b36824b0d6c5fa838702222fbc27483b5040e2cf401481250d4a29d43b08b5682230e1c1ad811117ea2b5420a86a51b563af40778094882b2fbc55681259d762f0a088c35b0aca14ec1c3811107de03e457084e909f6005c3a1878500c61a0452c411182222b8409280f9002e1054569880f0b5e4cc45678acd0e7241bc92b441581f213a456c856f059e16ec35d85cd0e7203e43ed87df25ba47345648421251d049607c84e915b2005c0928a59022604ac5648ad308521052092c0f900c61cec38887ac8223005c13c827704da09ec088812514b6049c5dc86ed14d6125c03180c515c5296e00b894b849e0954835480f84a2093c1a982fc8f5b125c90e41258f5a005a088c01702221eb407c8c05151217542778b60822303e400b81110f5a15dc53c411181f213a42b782cf0b9a005c2dd86bb0e7217544a580f9002e)))) (q (q (ReplayFast.packedGroup 6 0x13648448ebc943704cc8ca8433019d111e2dd844684cb096c961836082db489c1c291bc819f028489681091bb605b437180cf04ca030a181c3031442102c50d4303882e104450c40b788a2113c18140b3816e000c0594afd80620ebc899800322351f768c18b9888df047421980a12222376c3a787490fba115c23781970dc6440c0b648fd83f223f2415d0e115951ae627486b909f507262ba81c88af70ccc412429787ee1dd20f7c14f03dd072614b857b039248ca3bac0310ee909ce139882a95df10a485542ad855a49d2575c11b02d11b6e6a78f468883110436d4ae58a7e32a2183c3070b2d2b862c085830c952b5656a8207040634d256acad51a892b661bf8ea695ab084479d40db8f02036c23d4a2980523ef2022c94b008909562a7825492c304bc4b04873895a21ca13bc36904ed18361968a288c0f18343034ad387564b42568c025267d1b361dc86cc863b0c7497b46d385aa1b4a567d339275d0a961df82a4959b00949504ac981123f22563c05725f12a9601293148ef71adc3bd4a298c0228a2303c53b0c0d1e661d38798953f0da49764a9982aa156a54ac1a709910876194821c94ff053c3324a6b875e26b2533c68d20ce4d3251ac4291fa117de2c28281050a160c2fb4293893e0a4a4e3c12b249924fe008800d207240f451a459d886e16720efc1df24f91b3e84886cf138d24d601b80330f010636139818c8b531c3c81e85a923c51c6e339919e8b5308446494435886a0fc212ac5490a863eb200fc0ef003e12bc53340a9926a24fc49c401f84aa03bc076801f077a299c06b83e50152057498c92fd067216a438d401f84aa007c07780ed14ce0f9421680a90c7a045c4534a6787ca0fc252ec11502ba46a252dc3852275292e1d58031029e01e4524d1190fc528d60a2927294632f042244a258766108c8554a01a5fe11224fac54120e527b672480bc83c702fc0f149e9865a14ec115869493c71504004933093c3168c2e640d381a6033c23f42ed853a0bb41ae49df885a115a4e4c3a524c5271e14792888d6306948284507959638ec4dd4505855a4aba184c1f324d907be21183a900a6127c0f791b70a0e141403e926708d10a4e1d48b5d0791072e18481cb05261ac24b5c54d0b6612744b549ad840230242778005000241c481a9228935713a44c8d0d52335263e27484ef1eb5117604d91e08623117418848a9893a22a4862444788524bfc223498da34e17224c1c3a90ad125ae34880c48def16bc37b4961897649da15fc2bf05f9247e2a483a9094615a2218c26123350e6e1f48393073610c445190a70ae5245e1d28491018b018406291ca917b0fa4217937708ad22be81e84e90cf6003c83148ab87260f52453c42f2565228e2c3858506e918565248a4b0c2a2892380c42f10251b8e139826f02d9117622e89c70bfe271222ec60b0c0a277a188c9e3139218544f042c7895a1c0215dc25b00524cbc41380b485230a4422e415786220aec0ab82c70dc5227e18d816c8a33174c41d8519071e132c23283f3268d221e21183b1231921ce2169284901f10e408447418aaa0794046874103c11fae27483a904221d8400280011f26458a3f2d04f0e721d0c81e87852056418a3efc11d08661d3c6ed816c8fb7028488847c98902483a38dc50d07ca15ca37fc7a323951bb645786708d770ee421a839e8c3b18744b5860f12c11876305861d12c906de0db90308d57080c922455b9c12156c70c458d884643142d9848723161cfa2adc6ab1c2616342ad46b9840e153439c87430682002438486210e2a14ac118860f243916362c68e0d209e1ce483786ba8d571aac628858d1c1a3f1c35c8e108d77495c70546ab8d56386c8508e110b1a383435cccf91e96382a355c58d1c1a19b68cd86098cd60d04827458d83ca38242c6808300da01340f98e0b01c2420c70781b91b12096c1b080290d5516362c68e131c323824628802700c219ac1a0932f0ab70dfc2ad413d810604f22fdc0cd01e9172e27786ba8b230d44325413d80da04f4840458d8ade38441b48e1915ca024467c80532476386c274858d07de38542b081e520a60f6c1eb804d006a12041dc80e10ef6385c2c48bbd07ee1c6c20f458d8ade2b9491d80910ac2079498190528adf158404891888ab738448508e1a8a1316340304409864a434a0c4c1890095037606e891687070f848f54355874e150c16e42d1876e0f4a0f0c1e1006a00cc87341e1808e01240f0902284f30ea41d38c3684ef015c27883ad0191094e04d90f684a313a41da80c884730844083c0270ec103e6056811102de03e407d8091247646241eb83ef0772426411c8251020e2b0460682b5165d09465528bcb056a2c52083c0fb247603e4088809123120fbc1eb83b902de0e5c291802b213208e412a8251268209ec13b816d021e0f6c240825304f2102438f903d020e2adc5658afc84f30fdc592425384aa094407d811101224d041eb83b904f609dc07c923b231242640b6810f0ade17ec2b8878104f2134c17c8253152e4f14592425384f603ec0888091231203e491d83d7077209dc0b783ef072e148c015909902da0da411c83db090210241aa872923fa2d0a11cc27b04ee05b42b785fb0ae21e0413c84d302222c7c6028bc70472142417c410786d20d5207dc0f901f6426400b40fb967a) (q (ReplayFast.packedGroup 6 0x9cc9b947639e12018230ac61512a624c411289448c2b1854114822712591856495822b12810c364fb830d13f1181630a8763148e1814510437d8b0e0df2308c61112e6285a308c61105ae0b5450a461193fe0b4c50146078f5622dc16982d71159180621d8108846718041198a270c0e184451742ff9366275c16b89c0853b0c0417f829d04cd45be1588a5ca2af0fbc622506b8b6e41aa8a4c5b725520cdc0a1939d05b544ee0128daca2730cb49994977828a25dc8c3513784b603946e251338cd21b043fa51278d361a64346903d238144461d4814f0926119a886c00b0cc9440e03087bd0cc543f60eb8298a1ef053c3f1435d81ca094a138c27106b9036606c809ea1e732fc873c14f1fb543861d48ce6a1bb1b2c7f350d581d238f46e38cb91e71434e87c8910a1a3122c4c147a3890a108c3d1922480d33e340348dc69973026c65c50cfa706466a865c155068d32e665c82fa94533d7c9c98f6092df096c8cd8a2912de199a864c2c105f9431e2148d008cb710a48dd465980ae00a40dc82b30cb2026c32d4b73875e00c45b950ad804e00946d750a986c621da853c69f2359425e29684e49533053c54c509581ba101a848d0f300c13e4e95d8f93021d133e2ce84cea0f70cec2508180a0f3009c88d4b73828a2dca835c4992549417683680bc968726dc3ba429980b60a62409c0630cd21b0424f92b88a730e6429c45098e76419c284424b878210b45a18587102509261258248987730ec0aa8c48a0a3432464b503f88521f9a81dc11520670b04085502b82864c9a7ecc71102ee413464546ed8dda09727ebc53f0a8633827ead023212d3f4e0c280e123a53f2e24e854913053f2626b85af0c9514d62f585348f03038458b47418aaa088c07c81e50d6e1d021f5cb430df20fac0af87809f7b127c2b44fb98a924e3a7d8d0c1071e111216ec54f05b93ebe15891aa9ddb26b47764fab8562025c87e4fa5804e153c24e89829f3b489c6d94f9383ce3efa29cc031207a1bec03d853904b93e06160810c9eff044c0439080901b2034708465b8cb60e3c9184f4d893e0772782c0811d9b3dfc03648318abe461232cc09b00aa06e415986590d1e20c23c1c4290b761e0a75ac177218916761e0859c8dcf16ec18546898ab21b9a143c2870502059c3444e1b83ee2752709c5ad1c26496a70cc8bd26ee385e16084c70bbe118a5ffcbff2191040e346906702053856252920e9c270b040fa4e1186664baa707c765009e0cdc074479d8b761e72706c5490b6649c49244ae58a9a2b92339c67312ad30266048c4c99f333e40874e0b95c61c448339257192d3826070804a9b13203c67cc0d708fd31469ab877a983313bc3e04c09812e00a43744a11810628425ffc2011e9a19c25fcc11917ba431a5f5c2c10ae52f761f68bd9a22615ca132c02904c92f4e00883608f8316ec3e092b8978f108c782935897830464469c0a111a5092612481f08deb1d6410386f4970f080c8b14b3585d208fa587c25b161d2c5e12d80b2961f0394059497b805225ea3b2c3331f01133e1e091db20d20e7a161c05522f107763b2837f18da2e1c6898b17002e07940ee8b0f0aaa3b241f78e871b3a2d4c8cd83e90cd615cc32e8b35123e3b3416385c10e6e177c76384630a621d1426784d70ab6192432582c308a20d5c83f92c123a52c3e1bf876518da3b2c5878ec883bb0dfc5c3876518da344c1d48ec51d92125c5e08ecb0aaa2f1c2a48ecd03ba36740129393017a46f47638669071e1794360844b1d2e16bc2dd87611d6a07fc1a8853109ae192a0eec37f1d0e02ac1bf8ec91d8a2e1c3b28c6d1a26088c8cd866b06821ab432e8e97004e13bc0dc90c1041213fc81881c50b7216ec0ee4bc786fe1d946368d1307524a6c1e44bc18eca0dfc6368b0f961e344a5c3c37f1a260ea43b28c6d1d4e3b244d68e9686870b0423142418bbe193a10bc2170482090c1a181fa82af0ac45c340cb8196055a5dcc7eb1d352e1e087855a96db1fac7404b67a28a31a229cc14303fe14e25a9c027004a365a589cf4b18d118ce2f284c086ab4404319835485c710e4171880e84c7098c89c4ad9899211da4e4c4ef16a51d964e48ad90e921d948d8837f1d6a367474386831d2d2b664e48b87075201b456c81f306fe3b147438e971d923ad45b4855b24a63674341c25b03ca0134070878d0d0602ca56cc9c921022e1c1d4837f1d4e3b1456c811f1d923a1c74b855b037213bc1008429056e003c8554ad986fe3a9c764854d16cd2726041876595b22db41bf8d131d922c4c7658e970a9a344c1d48b17002e1d944e48afb1d8d2c4e2a68b130d712ebe27384fa96db2db456c4b8fa28a3a525b6cb6d06fe3b147648e9716ff125c6a74b6d9a26345c68d83a31a1a125c9084b6796fe2e1c1d48b6706fe3ad42dd8b6d0a012c2e58586b8970f0dfc6894b7f9d8a3b6c68b8e8b1e963a6a5bcc32521ba087a5b9d0d120f12db61a0871524b12da600a92cc96cf0dfc7644b53a5921e325a8c723169f2074059427789e210a4159810504ed2d3608f855a969716149a14b43885a466259bc54d0a8e3b9259ac1ff259e3a5a58ac2111f26421a587c7eb1d2d25f6125824d0ca925c614f826692df2074961496d92da25bc4be8227131125b6587896d045225c2587c22504562602580d26b247a) (ReplayFast.packedGroup 6 0x6644e690ad00c2198c81e86fb137a02940198046814b0eac0f391b707ee00c44ab837303fe132c29885e72331011e72a804709c224440cb80df014a0fc24e6c6d10a8235c4412c9ad1ec91e7e25d88408d2b04b40cc89cd01c21e7c44a86b7104a0fbc04a804914a600642fd826d054e0abc38090970d2920964e69389098202540fb888f081622423cfc5411daa3c8c3cf848f233608ac4124895a712010c44a49cd812a011c0268033080e225627081f7111e104444a484189c224423cfc5411daa3c8c013919b0cce1e7c40e83ef1be60394058801120611e7e33486c10cc6014476a8fe31e8a3ffa2ebca291b7106663cf812d139a42844fa8841190230bc6678ccd040e08bc077908923720e4c5998bcb031e06641f885d707ca0422117c2071d7a076c11783870d8e003400086a7038527d62708ebd2112135c9a34841939a42843cf8841268e2ccc26c8ebd01de069c0d290ad00c219ac1a0904f0a024cdc8064841a1122734850879f025a3af40ed91770f7621041cd8bca908321042118533076626b44fa8f648a6701446928d710a66466a420cf1d1ad641947ff47bb8f7610744204ec39d863ffa8dbcced272635aa4e6c12d236e32ec1fb8e55139926f64de8fdc90ab215420988c8a36f04b472a89cd07ee46a66af87e18fc226b47a951a59caa243a8ccd001272637d2487c90f083a28ea8bbcd7313ea403270dcd73076626b47b349cd83ee273246bc8d71191280e7678fdd091e4e2a3cfca0307de02543cf8b331caa232446b84e114a60134605c2af0bf5235e20888d6942715e42ba8a1292e303444b8804a9407280c767812d0982123c70d4bcf8bc61942299c3b10a65280e09684830982386a4deca03197524f60a287e28aef0254599447d806e05641f78295a41624f2096d177025a0a5423e837f1aae3e3223ec12d22ee3e9c652837f1f1a42847d493b51df504b623e82950aee40745f78c0b097622d421783ef137a04b422b83e90b8215ca4decf2d1bfe00a4051896f19b115de23e82950d0245dc23e8577052922d64de896106a64ce421745778a9a0dfc1f788b5073642842bb8bcb19ba1f9480f4bcb897625840fe89d50832102c47f9089139915de61985771afd22d62a68cbf17963fcc5e78d631e2a3794217919b1442258433384190146207458b447d852a45dc23e88b506fe3fbc6abc081166522d623e8295116a45da321c4cd077e190c85e48b58a9a42e40408885166604ac13180a306fe22d478a825b1bc92f4e1b3860a94fb08bc95592ee88fb45dc23e8cd9201e0dfc7f790a12036151c1d38bfd1e5911f68bb8bd32142355c1d4854d08fa320c7938f2f092e49e223ec54d233229f43f2847c94fb0ea42a68a21079229f44f1c71513c61c3a8ccccdb2022463624b8a209aaf15346ba8c331afe34a41d38bfd892e10c25e9d17706fe32fc3ea8d571ac50a568bb82951d5a3e9c1bf8f8d214238547d44b2386fe3e3214ac29522ee2ff48c68b231afa428480d854707523b7c2528d7d2036081c76f8bd301460ccc8c892611bfe051450d8e74a32305fc3648e1097a735f480d8207026e086c4a24b23a31a45dc5e98d1916461534850919097a745dc8cc918c815f2f4c0575199a14246642528d4f241e3dca8ccce151afd46368bb81dd06fe3fbc3ea837f094a48447ab5187840e4bba5fed177231a2ff476f900f1e5a461c24f8ae30e22419c92b8f7097fb15348508bfd164634648c8c6b91dc12ff6850854d2322127c5fe8d750d7240428c8d20f1afe353c7b9518d83ba0dfc7f38fef1ac6127c6a78f56852b45dc14a809506fe2ccc7c64295a2ee0a5404a837f16663fba8c3d0a12035278e4f184730e9616526abc9ad1ead0a568bb854d012a0dfc6ab8b330529355e1bf854d1aad00e638280392179355e8508f1503ba358c65f8027094a260a14ac29503ba3c546ab8cbea2ef45dc8015183816a1a1c22451779f2e3c7c8c1900522ee413a8c1cf1f21423f7c6b68f4b1ec145ee04a81f7112545e63388eb6a2ef1ce483792571ec141a633c82509e13018c335834125f5172e2e587430c4249fa761d3931be5394678c84311985194e11981ab0ca51d762638a1e8b4f1d742f985a7073d146638a85190e1d27ae10089ea90e321c45714a1f86c6383c50f4b418406145a523d29f0856398a28bc4f10a2e495a517c4a31441289e52292e9143d14663a587070a31288601389828a2f48fc28b4a17876a05548d9926700fd27e693391b293d3045408546958d2a285c4f489f8942f22fc11288a4860f10dc83442d385a60c1a21ac42d086922de2fe88b68c17161c0b541c98c16072250acb4101f122be2ac93248fab0e8c3ea45958a82165228cc3b10a311b3e570939e849b014c457409d849a02720e5c22503950b5616a86ce831300d40c4425180a609424ffc28513fd280e9c98de0833b06840ce804c93ff0a0410c8b4a93f3089c44e49f7817e244249bc13f126d25ce051805f0f463ed2248c49d09223f9a498c1dd1d8524b6162860680d33e2464f80691f15200e24684a31f2d1fee40187fb044a1ffa495cd451f2e38fc6e4818b8766062a46dca9926d63452456ca41115a290a45bc4a91ca2124476c45d798b631142eb8c2e8a3b147424992d68ca7235c46d85ff11b118ce32986330c9522b62ff8a448f57))) (q (ReplayFast.packedGroup 6 0x4b41488cd3190a337c2428e0a852342841488547202a27d49c98e0301de360c0fb821b1eea080447b841d13510fd632890df065206ba148d0a1074a0a442f38f2885230e94242922508621c4479885091ddd02ee0968047074a153428580bb05221a040ee849307de48441fa44eb8386039497243f5a4461c5c351837f1a66439c6db43799a46353c77442918176011c2a6812d074a0a441bc921106fe1e8c7aa42919e0a142a05dc50b025a011c01b8b33010202ec1f790a113ea25c41d2848b23961c5c351870f0e0e1c440bb92110a9a22541fa920f05210fd621f82cf241e140427d8d3d16c62d7c509838f09da13ac88883f50b7d22569078ea085233d3c7088dc08177142c5998081006e011c2a6812d074a428444a91cb0e221c3c0bb870713ea130452088b10156103c05d8a0f05224bec90784fb1dba35e41c78411222122c61f883e1082228ca44ac54d090a124c76e8b1d0d72345a285c0470a9a142c8bd4703a422323a285c12d008e142c381837f091630b4447cd4f191d142e4fa848b0a9a142a420c915083a2902285c1f713aa224c4ed81a70a1520d66a78c9a904b339c3f28db48f3f26b47aa4703874a122c352d29b2395179e2458430854b3d2415245ad935a3dba023c12d008e179c76985ad1fc21a941f78d6f1be21bc60a7825d0d57429c33a46a59fc20fdc7698ffd0eea35ba2d6cf211da635bc8509009173219c483385ac8c9316bc89c45e78bce011c0968885208602043408df11cce2ccc7fe8fe1206e35ba2f3c04719963c8401385e71fc218be6b790911ec5179e6658f210bbf466c335865d214240242d6d2571ec5168e6b785a1a1c63d8a298d0db05f9142e20e88fe89673f7472b8b691ea5117e91587e6872b46941fb8cba857b056c15e89e886e707dc40441998332331a1acc41112310bce0a792ac856f108c5da42a39caa09a44d8422f804e10bc4b0896f00bd06660cc8d6a808f04b402382a306de1a946ab90a1006e27d4117843f090613041798373081e02ec1ac85411daa2fdc0a792ad00be2f7410d8f6502d208044bf40bb80b2034405d82b686e710fc241803721420dbc4b883670c164d1c26c8ebd01c20d642a0850b1da90d665208a0f07021c0c8ac42f39ae21504274904f106e20d4378422f966642846ab835905e60fbc2608ecf1e3a3ffc247814f0a82081c4c9822f1ab227ca179c359006e42846ab805906e6150476a814f05e6442c9a384d9072a3af2221d16701650dce1d990a11aae0dcc88593470996136475e84431d123b543558e98888701640a78395843606f42fd86e3054e25b21b9c03705e50d6601b90a11a4a35c42a083b105e64d1c26586ab1a690bce02c82f321120ade011818903790a8e023812d054642e4442904301021a040958a4704c6017c72a83670b9a0adc2dd84490e3e40e41ac83731bc2432c72b43738b760fdc46643599a4a33b4259825b14190ade6f68f1d11623f72151c047025a0dcc2a08e5506b210fc24184c105460fb41ca83b3056e3b5c58d8b191daa24c42b987f707ee177c4e584430b5e16ec324864f00be135c170862f0b59110e2118443146e1c7c2d185a10e0e44b446d8bf2856f0ecc21182971e223d4c51284ef0372080400782b6872b0fb421f84c10906395468a8aad156212cc2b9839500be444c46d8ef2872b16ec1998a371432256431c89f685470a8c1ca853112610e561d984230a62452c7a9800d001e13bc22f4359872a0fbc78e83591fb90e56023812d06e615041ca83b30bce3c444988de10052053c7a984ef040245f433b807c8bcf04b42f3814f04ba19d434f91ad1b5e3d2c6dc46fb9316243434ac6e324e90e5602c8d731a2a2ab45588d5f1ad633b42598d71091e10bc38083ab07d243bc1ca85731a0217042ef8e128a630ecc21183690062452c7448e9909de06e422fc201056d0a8e6928ced054600a439392cb1a690dce0968e550a6213041b9845e89670fdc6af4373890620dc211837307662e9474c84b31ea514c60968e550a620ecc34a8f111262053c7a98201224a4b3a34ac4b30bcf3a247a58e988a6334546af83f7091e28cc228895a896700c40a787670ce219d40bb872f216e12ca22fc4c114050dce2118d5f06d20eac5d28d3486b335ac7a58f5e85471fd468a4199935a3d7a023c1990a8204b402390a1199a35c41d988248483499c5f94047808e06ae65d8c81034b30bc06fcf4b1921011e06f8695008e03bc856812d03323954030866b03ee06941fb930f1e2106964478997034a08ac4df40df912a011e0968695033227340528e55013e011c02580350066037c1f4857303563f941ac84bb0b8209020d5c04d07ee07dc4cb88fb045610644df81ab1395037e09681990d2a273404f80a5008e012c01980350056395406f91a907ee0a8c8e981f7132e089c11589a3063226fa151c04b005641f41d5903d0df60dcc26584e50b1e0a8c6b9935f21ea39aa06fc0a51caa027c85689bd00c20eac331903d0df60fdc8db837300f6132c114822709ca266c1ac9286814b2d2c59f8ab1178a07fc516409f955a2cf45e18a151459011e09686951caa011c3cf8e1a808f04b434a8e5503322734023809f03ce0294192832909b214c2052c1e709c2244425f85e703ee117c208841d11f5027e06c809f032e2102023c695025a) (q (ReplayFast.packedGroup 6 0x108c8de8dcf1a960a7c72286cb0cc601840138efc853f00dc077804b108e4d7c14f9093214227d44f243319f320c561bf8f8e8177047c074402f817622d4023804f025a00bc18a80f90662122c23483ef07360fa4850920f172637442b988190b8225b4723446986fe2dbc1f7842f1b8e0fa440c857312fe38f2198c48b01f22c440ee805907360fa48b5920f1d610c567548d4506623e246a2814f16ee016407c839b07d245ac18a8f9a86633aa40a7825d0cea1a7c509402f916a011c198837f0a3a00bc2608f8b13fa27d4276402f808e22d4198851d025a11a4260802f214227d46a684ed8a7e2252017c331116a13040968423008e147402989e908d213b40a780f9214227d45c88b8d005e03a44fd81691c8e265420e8dd293f72e4c0a7842317ba4b646e8930116d513b66878053098227ea234c42306fe350c0ee8f3909de4c0438f87f4866322d4023812d1d523e546a2814f06623e246a28f3b1dee42849348f9a86630da450743159dee49a479d402f876612242119213005e1c7c2749300805f053c21192130e3e1ca481e870726021a8c3b3924300fa11a42768181005e468c18a8330941f053c1d5842304ba19c47e28f3a916b02ec023812d116a283c6ab83a501021a048218f7b1f16390407483690856485c79e4a0f825a011c05d8d57116a0dfc040888520863dec86a493b86fe3bd245ac0810d023e547bd9043166603a471f8f8906d20eac1e3d2cd1e7502ee023893b078e02ec1bf8577193d02ee0968047017624ec1e388b493f7122c755842321423ac44f4c53f13d122d604a8b3306fe122c0ee8d43029e22d41f790eb1b8d22d66a1814f1f16130421191bd10f6371c575886a87eb12ec45a43c7825a24ec05d804701f2013c1fa8a0f13ee27ec6518c29084612140298b33214227d465483c713d2069c3dd4837906e0f1c6544a0f825a011c02780bb12760fd4501c37f193d0fd607c83f513f70d4c2e38ae113e10fd61fa8b3301f2230403443f581f20fd403489fb1a8e372c012848b140627f24fdd0a113ea27ec29f93931ba127ee242842300a20e944fd9225244e069c3878dd10f7647324fdc051074a108c242922713d23742034c37f00d10fd61a980ef024e230485089f507ea27945078fa30902351c4fd8ef8941f0e942428a0f144a34846a680270a7e15a2512c6cb142b1c7c1c44a0f99fa387472389fb804e280a4f2c0ef024e0d4c1fa8197006e0a643a881d707264092460c37f16de350c4f2866f824e03bc02d80a11caa3c3c07881890cde23047ea493b927604b402380bb1d5232844fd85771f12123c1d583f707de372405e80e5004a43bc33386691c7e207434f8123235a050c8cb80b093f73aa465082b71f2924ee02380bb009e04b45bb80f912763e544f8c4bb025e22f249dcca1127635148508ef71f36466c335865d210e3cea49dcf891942108c1d583691dee27c48cd48058726258205dc047009e04b405d89fb100a0dfc2bb8c9f06fe3a9c03186690d3e0fbc6e390e71a8520164fd80bb01f20dfc49d8c9f09160e6c1f4837f193e29a425d920f195245ac0fc8804927712ec074893b07de00dc85081fd12e2122c90789b31dfe096c6e8437b8b0a0dea49dc37f141e045c24581fd127527ee05d89fb19423aa403186690d3e35140a78a13a35a0fbc6e449fb99422ddc07c83ef1dee08bc6e440bb942627ec651848508460dfc64f90a103fa2b9405d8ca893f7284c074837f13f63e2c4fe853f1df2351c01390d0942732840748f950846120c22f4a0f9a8627964f28e3c940714fc4c149fda1423e8a4fdc423090a117a4fbd0a115c927c6331876b1e7527a641b83c693cb1b2c83e49cda14240824dec20105711f7624987dc93370dfc647499786fe30b24c0c48f076610ac89387e282f305e439c800d25b51f763ee8ae2923308047ba49158002418a405c0350ef5201e3f3852525f50a4683487588177202c40383c6808f04b402380bb17de0a4448a89190d020dfc0ee8bd71fee0fbc6f383e9103210bc2b98e5d12ff17044b6d25b03ea0356090868101aa0b048b68970923324640ee837f19823c5c8cd83ef0cd2379c34f8fdb029e359248cc3ef06fe236e6608bd71fee3c5c6f3842f11b5245614880bb025a011c1d2891503ba0dfc7f490cd1ac92456782812d008e02ec148837f19823c5c8cd86690d820dfc7f48423090a1112148c0bb17de04b40238291006e2ccc04090a1122a0fbc1f4848b13ea25c448c8547166e408460b8e030ae620642e08e7b24b607d406ac12105824adc8c782fd01aa227a48cc89508a201bc0fa844f07d20b3c10d896d12fe053c48c820713f626042088cb513e1246660b8f750ae6080448c497f957a360c69d8573040624624b6cb2b1a363b942b982071233164c4f289fb038e27f248ad0a1074a142c26089f5112a151c59b9015219a360a44aca41108210448448a32852302ec023812d05220fbc1cd90a1166627d404a88950a8e337c8108f311c06236e4b088cd804e25bc1224895912a38146c2848b19c222c60128982912b12ec4b081fd13b616fe20b89d4852302ec096804721420a4428585bf0bcf32147058cde8b7f04b402380bb0522142c85085bf0a8e274480a45bf8a160e941e484310e223ca474787890fe9142e24284931db50a4685080470176) (ReplayFast.packedGroup 6 0x12d4093815286970ef48b841538a9a054a147d0e5000644320a9c49712bd0416077800f020a0c2c1bf83ef0b9e0a3c0a98159198a084c7fb428f86fe3fb480b8cd71af600dc75e854d03b641cc382901882a70dfc0a981a199c23fdc031873b0e22125c57189cc82a715342dd89690342125c5214105801e0fbc077837f020a054c7f48cd31aee3af485081db261240520a9c105001e0dfc01783ef01de15340a98c31197a0ef48128ebd2142132c0ed8cd5040e29f20a9c02f01de0f7c007837f020a15341f78d6100d61e7a082c00f06fe00bc25a80ef020a0d2c6608ebd02a60a3a1a5cbbf01de0d2c1efc3bd0ed90d2e1bf89211cb90a3e24b84e110810416007802f0a9a12d40fe810484fb125c21486fe842716ec2a680630baa0576334838f0f4d054e2a390a119bd05463f28fea820b125c4ea400f801e1a040408105201635cc80090431aae3dec7358fe500be0da41d792cd1ecd0416007802f00eb02047bd8885096a1a042b5836707e217342b881e104fe09f41a58ace801f00bc082804f19423e640ae800f1a8a3e6c1da84e907de37240128f3b15aa1d82007cd451f360ed47cc84e9096a2dc45ba8f9500ea00dc1de84b306a6193c6e4801f06ee38fc1f9809b085200941da84e900a202f433186670cd240f4422867b07be2074360815302a20db400780b50162112403d828f0af216c410987528c9f03bc5df81271c7e06bc0a188450cc6466c77b44b39f323e6c274805f0b76210c6e483c78eb602f203acf951a8a3e6c1da84e900a212d47c4836909660d4c1e38dc9004a007c71f8429013619ec33e8074803f12d400f43c79a8a2efc71f8429078d12ce6a28f891f2a3e6c1da84e900a2017c2dd84411c7e2efc6e48e4f017911062dd8369085219ec38f844882bb42840ae8f950df2050c6508d45025a3e220aed0a120ae38fc2148ca1096a35147c4815d06a62bfc2d783c7146237221e3c3af006203bc09381af02861bb4001866482bb35147c483af06d2415c71f8f99078e017a082c02f020a1104667401f9d82057400f93168883332c259864f0f2621cc1a98c2f199a0ed410384e90a820ef425a8053198e1f5c812843509960e2c28a81d90e8e205c4f98177088213f23ebcc2f076a03bc5df812718b61f5c0d782c3028645e23c9cc2f0c9e33341da82071996150425983bd00be1e4c663842d071600dc81281d91652136482589448f2713a42a08037160a1ce438487930a29193e85084b3999630bc65d8031096a12cc666854109d2081c3ac92410ce219dc2e8817708e6150432744b3985e32ec1d7803120ae316c16384b28c9f08c4196864f0b5e4b8a259ccc7085242ac6484105820a35cc80587e5201a42844234105820a12cc4ca90088b47168c7f08d6f2012018c3318667207a207483180010016210c6f880b504b63c82421c3bd01de1db6812864989b23af2259c105112a00bc08284b30c920d4c4b684b500c619ac1a0874b13f621cc7ff4649896625b425a80630cd60d04239874b0eda15041038bb10a561924118476d80c6199c40e83bd1ffe1db473483ef1be6009404d902509b2210c75e476d877a057408b92b50eda1dc24b6c96d112904560ae8115036125b64b6805f06a60ef425a80630cd60d043a589e513d227ee5d893350a5527a60318667103a25b402f8353096a39a421489e91be600948e149e997ea00dc1de837d01de049c0d7815f02c245c24f2c65d0e96297421c815d056211ec3e385d10a563d924b6c0630cd60d0433486c10a7316ec35744b3896614e444acd710ee71824031453980c6198c81e83eb0eb23ffc5fb8bf507de08be6f9822f1e4512ce1c684b50a7212cc2a0897e8a73018c1a9896d12fd12ce08a821b12fe2b544a243eb8fca3f8a1c6c05f112a018a082c02f020a12cc7fe90a10df2050c6b78fe107d609741c68df08967041401790a109660d4c57f85c7033112ce82b805f096635ac68086f902860fac67680bd0cd6198c32e9039269a34d2259c05f00c6198c81c866b0cba415c29c8fdd1cae1be40a1934d1ea5041601790a1020a35bc2d08fe0820b415c082835315fe16bc25985391cae10a403187a70cd112ce1a98aff0b5e34d403184ef0eb5041621f905700be04146af8e5700c619ac32e84b31ea608043b9410580be16ec82b85391a0210a469a84ef056604143948f008a73179425a83af025a018c0a186630a7218924cacd6f09da3d8a44ac89512ff40247f18d7114d63d924b6c66b0e960d043318051176216bc32785d10a56357c51a8d00922b225403148b599662c1244ac663207a19ac1a08b051ade1d647f041999ffa3e547ee8d6b075e0662423c04f20163f946678f6714d635ca40cc37f1fd515de24b92268a130ea49b244ed840e0ed427885090ec219c448a446981363f3a1facd711cd21b2c802429f86fe3312096cfc100c500be0178047025a013c07c8f99053e0fd4757846917160dfc7c783ef0736373c1f488190ae625fc722446987ea3abc7d08f9908d23e3c6a584230926452c22287a3001e1c7c0f787bd077e3eb2234c37f1f310fd63408f991f42020444290431ef6373c72280e919723d0214fc047005e0a7c7cc837f0aee3e3a14fc02f008e013c14f8ca707ea0fbc0748dcf004a25bc77e429f805e011c7cc804f025a3e841988ca7090a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20a478a40a5801e027c0d580a51a4e0ea477640a5836e003c04f854b035617f42d980a50b2a03bc37641b7801e027c2a581ab06fe17f4789816d0b6636b42ca841b0a46387a0d5d19b0cd60d042a5876f094610c206fc37f11520ea461640a582ba4384454409f81be003c2a58373013e29d453b8cc70b7e02940d3c0d101bb04bc1f488bd0ae64ddc0d381a9057e0782052c12f07d229dc53a800f0bfa029475e839b09c245ac45e937706b2194c2578732814b04bc53b8a75001e17f445e84af016e0e54664409f8356003c2fe80dd0efe152c34b85bf025e0094030866b068214042d781752112235c0d3809f0736115a04fc1ab01ba003c2a583730d2e16fc097802500c219ac1a085010b5e05d482785fd0efe027c2fe90050786169c24686531159027e007854b0d2e0094030866b068214042d785fd0efe04bc1f480a5013e4af445e8573204617b432940dd8356003c2a586970b7e00942fe806101ba19ac1a0904d1dd5037609783e906e6466c33583410a0216bc0ba80b706b239542018ebd01ba076c0db40b7825e160487c81cd04da0d3445e81f7016d0d66487841306b116fe2a5805f03fa16fc19a85b513ba18e44e1469781be1a5c35cd157198d1a5e0d583ef1b5e42b434b45bf80be07f42da89dd13b6113c2df469787de0184985866a8357037c6b587e50d2e3ffa06fc00f03560574640800f0b66037c61790a1199a4cf439c91731921037e06f8c2e82bb152c0ae41ab801e06ac07786b88357003c0d586b99b5e3114312c4990bb506ae007854b087e18942d985fd083606ac75e86b9185e316c029842909c21eec85086d519991bb675e812711d6107427089668357003c2a5843f0c4a17f42d9841b0d7206aa06fc0df19751ae624c85db0a4638822edc5b30a96009c8cd85db0cd20e3c8c54697a1420662312c5fd00be16d42cac1fd0b2917c62fe85cf048a0dfc3f988d88a33081c28c45ad804a247a2cac5cf13b905762d980bd02ba2a922bbc201259d148e9158ba288372efc889841b097e172452141058846324403ac76b0e72423a007c00f020a1a048218d5700ea013c13ec27d06fe35a213ec3a906fe3fb4730827d1fed0e2e1bf8f8a80eb00bc03a810486fb08041038f6c858b0dfc6b041d9840e151c8cd90750cc6076c81e804b03ab00ac8314105801e00bc08281d5009e02b41628b8b06fe07647c742c583aa0414007802f009e02b41bf82c514d2076464f42c5815a013c16282fb86fe371c6a182fb1f221fac79c42fb86fe009482b8e3d00c219a436082fb058e3e2a0eac105001e00bc0ea8bef06fe0df46608a8519c2076601b83bd204a0ddc21a83ff03b10df60c782c51b0a00dc7bb84ed0dd90b161de803706ee0ffc812843506fa07661c58576831f0dfc7fb8de717ae359425a8025075207642a38ff507821794183838b08f607840a1815f031e19940f3802b00950766012837f1aca05b47f48873048a02f44c186670832207458b8f1683ab003c082802f03aa0b141de90250996076461c90a119c6461c3a3874d20ce19e4831800d170e326a0ecc3bd006e0ddc1ff843506fa40941c590a10b5a0ef481281d9006e15342ca8a890a46081c40a45ad94aa15da162c37f0a9a29b46168cc507520b1435c8cc2858b0dfc2a6905718b209f465e88730be232b40fc82c50d2e323a0eac00f0a9a041401781d50b5a33dc05e866b0682413469f45ad805e003c08281d50a9a0f7c1de8435071616b405e866b0682413454d85948b5b0ef401b837707fe0df48128a910aed0f7e1bf854d19d6009405e8667103a05b46b0887300d635440628419162e348a0b6c49702d907561d489ad03aa0f7c01b83bd204a132c38285ad017a19ac3a591871ef116b63f28e0687bf0ea44d6837f1eb907561d489ad03aa0ef4812843509960e2c1ef80bd0cd61d2c850918716c216561de803706ee0ffc1be90250aef13440f390231d790f7e1d489ad21421f946e041d587520dfc2a683df0aee009405e89830cd6198c333834108e61d2c40e8435083216540a8887303aa1f944b78f188b2b00943128143221a02c22bbc3a9135a36da1efc3a9135a0dfc2a685771b6d0d2e1bf81d5003e1f9472f41d586fe3eec5ce85951761068699c93b0820b003c01780ef020a0fbc0d0837f07be3e2a0d0c00f005e041402781a101de12d41a98127035e05840af8143267202b45df834b06fe350c71e84b3193d0686082802f01de003c0d0837f07be3e3a0d0c105005e003c0278bbf096a0dfc0d08c2918ae327c85080530852125c4fb883683430dfc07485bb00c619ac33483410d824cc40d090a10f06391a0d0c7831c79054e1088c8a820b003c017810507de054c0d0901719ae35ec1d485ac83430dfc0ea81a08ddb1c1481041d5824e252c5df80ef0dda00dc1de90251d7a0df41bb81d507fe1d4c37f8c39092e20d237fcbbf0dfe248468446ff8a9a049c5df80ef07521bfc0d784810d491d4e1a6834505111bfe1d48143051e2ff471446ed86fe33144908e6082a70fbc093894b01de12d41a99339035e057c0b0837f02a61bb41a58fe88ddb0dfc07784b5024e0d4c0d7816102be4ce41f7894b069632f433dcd610c9f0ea43cf415381de12d40938353035e05840af81432672252c5df815306960dfc6608e5d1aca12ce1d4828e82a7) (ReplayFast.packedGroup 6 0x243f2822f1f7500261bf8cc314da0024997422f8fca06de6f485df1e3101ae1bf85fd0a7601ac08881b7010242e4442826309be13742b58367009a06740f085cd033619342f483230c0e25ca0dbc37f042606dc7dd8b9d1f6a278c92c421386fe3fd46608fe9040e125c43841b786fe06dc6618a6d197a278c3d641b786fe084c0a8419f80be067c0db8d6b0d020fbc6178d25215a25bc67641b780be067c6b7800f0a7616ec151819f01fa0e34617419f80be003c07e8565036e067c34084bb03fa1374134827d04aa1a0400785650976137413e8111045e168c6f88f21200639541ecc25b07ee26c213ecc451902096c4da8417136508be3f28bf7045d067e0db805f001e03f42b281110a76067c04090b92086098c26f84dd0ad60d9c026819d03c217340cd864d0bd20c8c308827d07b23f7213ec27d0906400a1eccfff1bda398c22e8ffa84fb16ec94f8a00833f03f40cf827c836f03f444283ef036e09f67ee838d197506de1f78885033f03f402f819f199a331c45a8cca833f017c0cf8ffd122a40220cfc38d0fca3ffa07ec00f0aa203f40cf85ad036e1a042ff800f0aa214ec1bf8d65185a172c6b441b78b9e17fc0db80812172410c2f884df04fa0f64026819d09460cd40cd8a228b5b067c07e888507de0b762ff81b7932e0dfc6b282131ac1067e07e800f0aa214ec035837f033e0b7434081fd04d206dc1858245195a184c48f41b78d020dfc2d68cc1198a310c63f81b704b620022d6c37f0b5a172c6f384a31161172e1bf85b50a021d0c3c2919b017a36b22d6cdeb0bbe3c6a16ec00f0a7601ac2a8837f0bce003c2a8853b00d6067c16e8f0501bd0b761bf82dd1bce05b47f442dd86fe084c7f685ad1bc5067e1bf83ef0bce0fbc442837f01be067c7fb8fe925360b720cfc3ef110a0dfc06f82130c9d03f600785510a76017c07e8d6f1ae6067c67685cb0d0230bc69290ad12dd172e67685b51ad6057461782a3a086431c500419f9ade22141f78c2f0c7235aa07ec05f001e04442e580fd087e1a040fe84dd07d209a40cf86b914ee32043fb825b136a2004208919d0545067e13481fd00be154429d85ed04c237c4790825b033e222a2f6d0ad00c219ac1a085010b6a37d44b78f2481fb03f400785511e0a17b466340fd801e018c33486c100ba066402f853b1e12098424c80fc8c731264317c5d5071e117a2e5c62f00be22140078551199e0cd466583ef198e14ec2e58c908c5f0fbc442805f001e154431c80630cd619a41a086c1033214ec97d862e8c7303bc5df935f1caa12fc869462f84c241ac73345ff86fe35422f8c37f1ac9037e1bf8cc501be33022f6c05f0b9e332c66781fd0b760cd43cb88968bcf3ed418588a904890d361a68ff68bbf00944b7440386fe100a1d1c3a323b916fe2da85b71f4114261bf8f8f1f163bd491a8dc6874b0e942844599804e42422cad2cb0b3116166918f170fca3c622c0c04d21da40a2291c3d91aa912461bf8fed1e261244218424d87524894211824d0e1d05460a88fe88807100c6b0441b872a01f2201c37f1fd6076478943958402081c64c43738ba62d021b8c9f9220909862a8900a84ab0fac7f040fda6c2017a04fd0ad00c1003e007809f01fa3e641308d57194e352c1b883ef1b9e128c850802504a90dc6007809f01fa3e647d0849d04c2352c6ab8ca71dfa009c850825584aa260a130c09f066203f6007837104c2355c04f854f094642842f380fd06e634aa07ec3a914420f2479887110e1e081c07e437388620e9c6c14371813e3c841308d570bbe332a130c3710d02003c130809f0a9e0dfc6b28cc1145e3c5a1b8c00f04c2153c04f837101023dec2f84371801e098404f834d86fe33046b28f171f4a3fa20cfc24503fa09a419a825b23f2067c4d74261813e3f841a68ecd013e3c841308fe0869b027c790808104c3332c013862e816f17149bb860b0b0a4d1a04fcf05001e027c05b826118520ea425185491fb20f22130c261001e02dc04f83ef069a34842d68da8869b15248cd866b0e760d04388876f1605098600780b7013e0d341308ca306aa42846544261816e027c00785fd1efa0d341308ef921420d5477f42618a92009c4c18d470b66009c8cd869104c10d3605b809f140602dc04f893b016e027c00782bf8bfa3df42a48027130606ae1bf8d42816f027c0078ef7194202dc0d590a113563e6a0d5c53d21423e6a05bc09f19423bdc0138b77015a003c2fe8f8903560afc29e8f9b07de372421783e90ae625bc02f812f26ee22f40ba80b709023e5c95e83f712564dc416081e12046065c7c942bf813e328477b919b0356027c77b8ca1004e0fbc6e4896f00be04bc7c4800f0bfa19ac33183410e0e1dbc28084fb0b5e0e3c0ba80b71caa3e5c40183f708ca17fc51d41ab813e328477b8f95001e12642d9906d23350296360844a813f003c04f80a50356428413c84a32422483c64c41ab8356029404f800f0a960dcc0dbc4a306fe29cc537920f198620a43ea87028357029404f800f0356152c0db8c310752128c1e487110e2a05dc239874b214233541038371266106de45490a104f106ae052809f001e037e1bf80df1979029604f800f0a960dcc0d580a5036e0fbc8508825017a19ac1a0932f209a3bc20dbc4a306fe2cec59c83ef1b5a009490789171e32)) (q (ReplayFast.packedGroup 6 0x1a1c4dd417f80b242f4321859d0c1505d65a892b882db10e45e04015885213c402b93970cba005436c4161856240aa0afc423260105462d8928306da0dac2b3412793422504033889c820b150458282070e8618840bf40f1877a409401b90fc801f122400740df8a821bd203ac31706364a02039c4391755003e0a78a49173100260078111001209f40cf806909ba01cc2b28075009e037c1bf82a31f1d037e0078009033e01a408884dd00e6159403a804f07d203c426f83ef025e3e5c5bb8f8907ee123421788bd0ae6037c495407582220fa407884dd00e60fbc097827d0a7601d43ea837f020a03146168cc11a9e266a062c431018a3c5a082c37f0902128c5f088bc818b10c489d80c481e304bc2168175095e0f0431e937680eb09f403a82bf197501d613e807519020694665407580ea0fa426f83ef025e04441308d6f17e237c4801848d085e22f42b983f70316399c06fc581032e40ea03ac3ef215a14ec030866b0682413469a853b07de42b4030866b06824134331903d04ba2d640a183e9022210bc2b9903b1c5e05547b0407386a6171c4b084bb0c9a160c2174069833e002413e807300d2280c650406980e6067c004827d00d2266c1bf8cbd185a2dfc6604069801201cc034819f04fa003c29d8ccb1976331c6178c9106d20ebc27780df199e16cc3c380750e7210a48378c5b22de1e4206fc073001209f40cf8cbb00d230bc1d780311922331c665801f15de316a039c073033e037c1c580df00e601a40cf800f01e21594082837f05f63e3a082c0690012003c0788565003e12d41a9819f00e6037c1d180ef024e06bc0a1837f1a860a3c71e40f180e6037c0078551009e067c004827d05460cc206fc07300d2067c004800f0a763bdc7c48f991f2a3514013836900c219ac3c283410a0216cc0278551003e3e6c71f842904a1027e1bf867b1fd101ce039837f001201a40cf800f022214ec04f856501be161407881511ac103c62fe818f231a0f7a06fc01f096a0d4c1bf827d059e03bc0938403035e050c17a919b0e761c4406f8d67092e2b8a06fd19b0cd61d2c23983410cc617f41d48213051e0d2a04fc19f00e60dfc004827d001e14ec2a8834d06fe027c7898d61145e3fb204fc37f013e348c6b4802712d5027e1bf83a91152125c2188f1a80e7067c0398fdd033e3f840078f11070615443128fe480e701440348009001e037c03980df033e027c331903d0eb225fc06f809f0cd60d048569091001209f40cf8199001e15447b1819f001209f4862884681bf0144034800f177e037c6b78d251ad63404214919b0cc619a47e886c11ae22e8c2a88d7281bf0024034819f04fa03c406f819881e3002409380ef001e04442b2810506a612d40d7815f02c2079c8e98fbf01e1037e2d0800f0aa201a41e080ef0222037c18384df009600641f687fc81bf2fec3128b3e80e735bc6b5832319da154400f80bd1ae23404035ca350cc501a60cf800904fa01cc0348a0300d2002413e8073033e037c007853b06fe1172034c16d033e002413e800f0a76037c368807300d601a20b6c19f001209f4007853b01be1b44039806b02220c52035c37f00d603bc16e848b1fce05b46f2406b80d60764201406b86fe01ac2188d2283b30dfc109824d1fe2076478a424d86fe122c1268e5080e7067c06f800904fa01cc6508ccb1976331c6648c2f199a0da4211829080e7037c0cf805104aa3e247cc8ef71f2a3e6c7cb84e9004e377c039425581be067c1c1825507d6027c331841507190fae8db8d6c871b3b0c80243839fc20fac6af42558012003c06f819f02220da412a8d6d1ade35ac211853284ab0414337907d207a1d641fa410597ee1f945f840df833e002413e810504aa280c12a8105001e15440cf800904fa037a12ac19f020a1f54004800f0aa212fc29d8487071904160078551033e002413e853b020a003c2a884bf033e002412a8f951f2e39549c98dc901de049c23c425589220c8c12a8382892312fc243c0ef024e395423cc91109c643e47df80c288bb32fc65e8c2d19820934661438d89220b741bf849d090a3fca082cccf199632ec6638cc9185e16cc1b483af02090e0e98e8fe11fba3f7c7f284870bb50c8e6768d6f1ad605746b9431591822c8a17ac37f1a4612cc70f42dd86fe10c49138dac857f357c3f08fe084fb02047bd4255a15a42442eb422f86fe32f2004c19f001203a4117868107de09f41bf8c9f1b8e177c77a422f845e002407482bf04aa0204442826306ce17342844255801203a411782bf001e14ec198837f1f16125c12a42bf9a8a3e547c48f991f36014c1d784e9057e328482184411c7d0afe7cc84e9001e14ec2ea422f801203a4117868107de09f418a800f0aa2013c151c37f193e0afc77a427d994237242ef8ef6845f00240078551009e173c1178f7d04fa016404090b9110a137426f83f1009a06741f1819b05ea181213ec009001e14ec198837f1f160956074837f0c5e327a117c0e9001e14ec7ca8f99093208bc82184471c7d08be24c8f9901d2003c29d862f19410026004819f801e137c75e80ed09aa03f601b8383268d0026007853b01fa15940cf8009045e1a041f7837f1aca33ac6b39379185908be00780fd0aca067c0048f0505b901ae2458478801317f4088853b06fe01ac34083ef11b6) (q (ReplayFast.packedGroup 6 0xaec1bb81ef07fa407483f93a901e911e629d80170546075c06693ab0bf5117e24f8fbd004e3e720efd0b302a2052c66f90b302a2052c63a8183216605449bf814b03bd0d0e2e8834283bf00dc66c8c3503ce053c34c81e5038f1b94025418382a2052c0c19015030605440a58ee502a2052c0c18d830752117c24f8037077a0ddc1fd83f3002e0aec0ef8f31004e018433186670cd240f481c870b0d3e1b040f28573242a012c2c98e7b01c203c40c28e03226e371420f844b0c36071a22fd0b319bd068627882112391060e0c181a102a2052c1d38f291aee084c7b541a1a16605440a58cd2830705440a5818303420e9c20acd1b1d1e0ffe1098e9e834300dc1de9025074e060c0ef84d900960ddc1fd8151002e0aec2b984d7077a4094268853b006e0ddc1ff90b302a2052c00b82bb03420a8e2a183a705463ddc1098f3283bf05440a593a11f7a009c6d980f11a560a4c712418382a242cc22e83bd0296060c01b83bd204a05440a584d9009614ec1bb83fb07fe42cc00b82bb09a215cc26b8fd7034341fc2f081df0c9603d42e189e101e209140fd9093126d060e1d3902509960f2438a874b192e30d427882110a29054601b83c5277a01a20a5c1a1074a122c1e2814b04aa14741e487110f1205dc251802f02a217f47d18f9f1a8e3aac26285d3029e264c8f78a4482a30f14251802f02a21ecc7d44151878a128c880802e8297052c0a88f2b029606840a890111dba35e40a78493180e42cc66a8247074a00dc8cd86630cd240f434f92430ece478c0f2800d009603840c1832b839640c20a8c14b216606840a8832b1772345a195c53f09d2480c7b487eb1ae9054629f8cd118e230c40a785a92445052e0d0832b048e0e9420a814b1a3a3b845988e91090a108c8cd845f0cc61b2c750919b0cd619741a0866309de06e408391ab0ed613fc1068150829700dc0f2804b01c2127c12383a500c608d44cf866b0cc619a427c865d207a1a7c0be818508f2053c0a58d3d158634b40f481cb259d11e61238d7f181e3cbc7b9924303d2072c0834415a16631dc24f83a5006e2ccc0f280830096336c61b80e1029e05f434d86990d3e1e2412693a486570684110920f090a3a7474691c71a31088624f920e834310540d08edd094a35e400b80b919aa122c7d18037077a0ddc1fd83ff07e6409415d8f2b2336009c33386691306247c385869f0a76406426881e520fe012c07084bf0ae61784328864b08da170c4f0807302fa051473841a1877a02e41e284790442105401b83bd06ee0fec1ff9025002e02e415d84af1a3a3a8474883a909de06e48cd8027092e041c33589831f9607fc32e853b1dce46ac0ef84d103ca0ac4144907f0bd208fc19581fb08da0682257c0170172105411080630cce207411a84af0a7619a434f849f077a409401b837707f60ffc15d83c520a60c1c0f2804b01c205f40c28143065a12d48b884d70ae6267c2f785af08f6192c54a44bf8b12107a25ac03703ca012c1de902503ae0ddc1ff801701720f141f3813b01ea008c0ef84c90fa112be1de902503ae00dc14c84af004e00946da44af8a9214ec00b8491877a40940eb803700b6008c04b829906ee0ffc0f2804b01c203d40ef80b11c0d08d6031873b0e22127c1e48385239d088620a80b9091632a422e8c9909de31dc61b8279006e0ef41bb83ff204a005c64381d71c1a338c248853b03ca012c07081df01ea0a646318145085208d20efc3bd204a134401b837707f60ffc15d826f0442163c0ef81fb0ae6188c2f0859089230f24149871118c619fc02d82991812008a20ac4af082a4a6c90e4415882a1fac24844af81721174907448b844612bc24583c5094600bc45b920e896717f401744af89160e9411183c5094600bc45b921111523db2251c03709be13540259089268d117624b845c893b41bc8574491892e129474d448b81720ef41118487878a11e604a8b2888bb129463840b9806e0ef41bb83fb204a016426c83f10096075c05c4179840205e482644318b5e183220ac4a5092e345a1efc3df1349100e1b383f109ee0f8c1cf43f58aa200ba1f5c5af0a410f7e4cc89c08747088c1e2853b0a9e011a1c6c01b0056448c407438b8e0e0e2a0c8c5550321040e219811d11a503fe1598145020619c48bf800d001603fc0f8438b88464c1c5de438380a606e48438029221d0c5618a919a86f705149344353828a3f6a1a6c0f90075040604d815502021cd48d9434b813600a412d81bb103e1a3a198c14522fe299c3384323904e02ca18bd15f02424adc4ef9175231e32d400d91f4859b0a041664315a08e4e5a17dc37f19810bd61d3930485bb048c12242bf99064b3c64a42bb8b0e0dea152cfd719bd0a8e6c185431b090a4624584a51dbd0a3e29d8543005d09860368d5d03e909561e2853b0a9200ba0a8c5b902a1079e81e81e684a31cec34692d500c10936330815e847305141474235a24e05f20f3c14f03ce057a109c4f1047107be1d3814f220608d400381ef2449079e28791e283b310ec84e41af8b661b9a00acf17048a3d6400a8e5c831f31fc7bf91af031e387a0d2c09b0575067e5a786bc8077067c1df88a30075067e2aa83c1217a133445183fb1e9214bc2f585728077155401d82a483331d440fd41979f762da47ad418f9e062da4774418ba26a) (ReplayFast.packedGroup 6 0x1a7c38884a5123e4bac7ed83c91e6a0cb40a7853b0b821b3c79741c1848e30dc63b8a8b190e09e465b8c4d094a039412d802901661a1433e881d0d5a40f434e81c50382490c975800d0396467a1c1c01507de023434080fd06fe0d5459981b7836e3eea1aacb33198503f61bf80fc862f0f140048354852309141d28c4a84d707948299055009a1adc00c803501a21dec06e8c0a83df026c1c141a59886384465641a1804e44ea07ec1a1034a005414883c50012077407e801707de0fa40f78f8f17ae3c5c6f38d65040e15cc25280e5005246441ab82451cba04dc16092b504d63d62148c1a1034a00541e2800903ba03f41d383ef03de3e3c66084a5018907be1e280091c2a07720d2c01516660f140048017012a06941f48037057615cc15181f500de1154228828f03de0a4425189d48547005459983c50012005c04a83e9006e0aec2b98137016e22f414784a30966131a147c05907360fbc01b83bd204a0ddc1cf81d70b56350418b83e6834b0054599828f1c2a0f140048017006e0aec15183ef03ea496c2ad83ff19ca342c0d28d1087ff14fc1e28009074e0ffc8b4908716163a521ffce8302f23a021aac02f0bfa12a43ae42a3826e1f2445e428f878a002404a422181c2401a0d0c2a3078a03ec00a83ef03420774340910701a208845eb8cc11e2e379c06e88cc84431a0414793b50442348a147d3bd005630b463f8b15191d068615183a71c2a0a3c0d042a3a1662ccc04682a3074e0d5468d8e8f07fe31d21aac355276a2db468543558a7e13a46118c6709f60bfe39c906f054b421c63442a3854a0d5429f853b002a0fbc01b897107d20aec1e280fb0ae6079485982a30b820ff412281fb00c619a434f84a50153054417f845101510ff61f48037057615cc2e083ef12e20d4436789f525ea16442288530854b0d5429f81e51d7a038400a83ef006e25c41f482bb078a03ec2b990b3054a30d46428c4b00520d5c6308379048a0e9664b8197832e421a1bcc5c106a2048c8644355802a0d5425283ef074e0f24388873b017a483c6798db3042636fa1aad0b31c2a0e9c61a8c8506aa325a1abc9bb22ce0d4a1aac21124d249140a784cb204e3362180c12305820c020efc54d0469063e1e2800903ba327c6568af1198103f62a3853f1f1d005607e8015103203f400a818f0589065e3b4878c831f005407e837f1fd23d548e38f1280e3020c9d3401581fa01c40ee83c500d20dfc00a8d671fea0ea40c78cc3208609f40cb8e5e831f0dfc78c83a906fe009c8cd8fcb0cc63fe481e93bd0eae422a00ac37f01fa01c40ee83a7031e35940ef8cc1208609f400a41df86fe3c5c1bf83a704263d620c7c3a706fe03f403881dd078a01a40ef805d2086221413e818f22d20d54843938719fe0acc6a843559e8e38b46db83498b76096c21480290136460a0efc37f01fa077c616849706fe4874388873b2336348a0efc49701fa01c40ee83c503be01a217accad23363c0a110c7eb1dd1077e90e870f207a14fc1d393bd0056426403d81ff21160d541bf8cc5244e37aa038c071093e03f41bf81df1f22359c7fa8d4f1eb5077e1bf8071093e03f41d382211f1e359457187dd16ba1c443878fef1cba1cec33f903d1d6e418c0a180010016018466091930dd2379a0a5c6db01d101e61bc8ef480e3052c24f80fd06fe359c7fa80711986020c0368f5b03e630647dd407186fe03f403882b51fe101c607e837f0752204c5ed8171002e127c0f283071e323d6c0318663207240f490a8e5f0cd21a7c4c78fbb0372041c89482b11d4a37a403c802b00e2071a03cc1b922520ac401380630cc640e481e92151cbe199c40e80790286445c087414b81fa052c29f81df06fe0a3e041806d03e6091478b8f5914221a0c6f341df829614fc1d380fd06fe06866608d6503423d620c1c17d005638220a8c32d06920d5c7e9414b81fa052c041806d03e60e9c24f837f07921c443c4817702a2359483b8d5082a30e9c24f83c90e1e40f4388817706fe020c1d39053005601ec99782111eb1052e07e83a7093e0f2438890670e760dfc94e8c2d18fe052c1088213259e33020a5d19b191d03f60a8818301fa077c0a590151f423b6c80783c51aee2e64251903d005e1c3c3cc41df83be054407e818302960f1476f8eaf1dca142c251854715c6011c28c8d1a83bf054407e81830296077c7d6901b0746488c6c1870f029e40f448c91e283bf060c07e81df03df0f1414741df830605440a582f5093e03f41e28b330792025438884a30f1200bc89a85fd098a287c3d1895f023e39d20c1c15101fa02e41de848681fb05440a580fd1db603f40c18151029640546bb900f029e3ca49348f6a81fb060c0a8814b03be03f477281e79b060ad480d40fd81fa077c0c183a502a2052c20a40fd83be060c0a8814b01fa35f469580272266018207ec183006e079402580e1093e077c1d281510296005c15d83c503de103c07584c113ea03f426881e70a860ff422f901d1ba639f222fc28909aa41fc5e7825e87fb0e940f38037081e0aec0f2804b01d603f426883fd0511079e9248fbd0e1e009c0f38f2c87fb016c26b853b0546075c83f8023179e029e053857283df05440a58183074a077c22f85430a7600dc0f2804b05760f1426089f509ca13441f881ef072e11e20f7c017006e)))) (q (q (ReplayFast.packedGroup 6 0x16c06641a1820e06440ee801d06fe018c11a86630cd21b0412683a9207a40e490a85490a763d3421f80a916aa3d747168f5706a2016c06685af133d033600a85e503ca0f1407d86330a42135c34488af042a4d548e981bd0199041e00a90a1039e13bc00e837f0752088c13c854903423c4c013919b020e19ac10483410d5a19740e284fe8343007400a837f032207740e783a904f21524277822307de068403087610cd608241a086ad0cba13fc14f81c5837207a48d581c5051a1ad436e429f894a0dfc78d8dad058e039486b814f1e2909e62778257a52213ea0e7c19103ba00741e2837f015203ec7748f5516aa009c8cd83ef0cce19a46db881d0d3e247c1f480e506a602cc7ae85731c5a095c1bc41c1828a05f2054c015214202a20d7d0a1002902a600e801501520dfc0d781c11aa106be00e83a906fe02a402e83c501f600540fd81af0a7609e45d08f0305ea3d1c0e7874103ca009c33484ef03ba3d343b0869f02a24cb213cc01d002a0706409874103b906be1d4843f00ba07ec94e81dd011a224c2ac85cf035e225a054c015015200740c881dd06fe35841d480630e761c447dc8fed0ab219a434f866b0cba2f2402e83c501f612940f281511eaa07ec14f8f12815300741bf80a91aa234cc031866b0d5a0fbc691878d19d502a61d4801d032207741bf805d078a03ec00a81fb07de09a40d083e900c219ac334873b03ca155435b86ad0d3e1c442b98fb9030612940e080a91eba3c6c3c68dea8153170405441c19baa3e0c051418390520b1c4008809039e3c6c12d8dea81ff0dfc4c183ef034100760e08071078a03ec00a801d00760bea00ec015038201c41e280fb0076265c07f80150e82070403883c501f600ec11781dd08ba15540f283a906fe29b45388c7f191e13bc7068cc506a2060c62c805b04f20a8c00d801d00561c6c0ff8243007a0aec2608cbf212a242447a890d07f2072a15dc1e50aaa1adc18382a78bca15540f2934b0d12135c2c882f705d50a8e01d807104f20d4464784ef054632fc0a7842326024eca151c1e5009600ec6478c7f0aaa1adc1e083070bca034c0eb81ff26aa4b3c29086bf0b5e02920ebc3c103ca155435b86270d121cdc0eb80a71a8109e60f285550d6e00ec03880e517ba310a0c1c3a908522e6c0a29127030507060c880ff03820f1407d80150106451c02c81e5142215548299055009a04f435b843b006617ec15781e309ca090c2968529073d070600a81c121420bea0e0c19101fe11741e2801503f603ec01d81e50aaa077411781c10d6e16ec13c837f18fe323c27785bb0f3a13fc34d873902a241bc14fd31b047d09e61178f4d078a173c2648a430a920a7a0bac25b01ca05d20e0c37f195903fe00a90a1078a03ec00a80ff21760dfc5398c7f185a06440ee83ef18860fa43fb80e5005215cc9bb835718b244bc9918e17243506463a0801481ff0f1407d80150e8207941f7855503ba1adc1f480fd01060dfc63f8cad185a310c12d80e500520d5c0598c59103a44bc34e90f281fb07942aa86b707de1d048299055009a006401985fb0e0209bc15782a709ca14b40c84015802a03fc15183c501fe002407e81dd06fe3e447fa84a51eb6353c6b3401581fe0f14004801507de03f40e08d1d1a9a34b467a8d5b094a069e708825b034d070600a80ff07de03f41d48279060207047018dd10a9a05e46e041c187520aec0e04301875203fc07e824501d215340bc8f4e85770394252825b01661a1440e86ad0d3a1e347088f4284f30ea407f83c5001203f47588ee5166e05e475041c1878a00247488eff1e623c34252880d2395069e072844281ff005407f80fd034e0dfc1e280fb07de0fa40e082791a3a359c5628d2d19ea466c252839b0ae6009c072866721ae20740a189bb0162341c04b93a284f30f1407d80ff034e005407e837f038209e41f782bb1b4a380c6da84a5004e247c4c18e070a760ff215dc01501fa03fc0d3837f07d20f1407d81c104f200dc15d857303ca3af4070802506023b94252835721ae091c73d4301802a03f407f81a706fe07041f783c501f609e401b897103ca3af407083e9057615cc18080252336199c48f881d06aa14ec1fe8ee70efe0d5c27280b11cfe134404b805b1e150d568cd866b068203f44c1904d094a3a82180c02507523a4479884a506ae15a4713854906f23cd213cc01507d20fbc07e81dd17b637a40d08573094a03941ab90d71cbe091e0a1812305824ad20e0c01501fa03fc85d81a706fe0fa41f783c501f630dc63b8cc3151a0d546438c4d006e02dc2b980e5005225c41ab8c6302460c04160823705f9069e07f83c501f603f400a837f011a2ccc8838bdb034d06de0d3910681ff03f400a838306fe06dc859808322be07746b38ff51f763d6c4c78e5f075203fa0dbc38301fa0dfc1e280fb002a07941f783e9038206dc01b82bb0ae6091c67a8d5b0bbe34b2123c0fd06fe00540db8ebd01c200dc15d8383078a03ec1d482471d7e09146ee8613017a129448f86690ad2435c185869f0a76053c0a885c10d9e028a123c0fd06fe06dc75e80e1006e0aec1c182471e62177c7014247875200541e280fb01fa091c6d28db500c6009c252891f0cd215a4703869f0a7605442e0817d0d9e053c7004247875203f400a8025017a25bc334873b1d22) (q (ReplayFast.packedGroup 6 0x4c6b9414b80263512094c0130d0a19748438c90820f004c004868114ea29dc640910701a2037402f8197192103fe246837081f7123446740cd877a08ea062cadd160102be10e8474808b04a402240a995ba31c204fc01300123aa2022c045211901e60a1936c805b03840e0401d81d216fc02740178f660c2a00ac0e5015d004e1bf8013003a06bc6b24013835e00541e280130012077401681df0a9a0dfc00e8d61094a0fbc062875519d500561e2801300120774252802d00f2005400e837f0a9a34cc826921114b61cfa00ac37f003a35841e28013001207741bf84a5003a005c00a8aa915f61f549088d3280f300744cb402d802606ac00ec1af003a0f1400a8013001207741bf802d19823e3c25280790746153c7fb8f17233619ac334865d0d820b1c7f48f5904023ec203cc3c5002600240ee84a5003a0dfc0168cc11f1e0ea41e487110e1e1cec833903d0ec63d62016c01d06fe3c5c00e83c5002600240ee837f002a129402c8bd71f1e005c01683a30a9e0f042ce83071fee15cc1cf85e509ce3d641f0825f040211fc6f390c1028603948da86be805b027c167801d078a004c00481dd06fe01e47f48bd517a23e3c1d4924905261c4438a870f20ce11cc81e8f59040206e4914823124ba43040f5832f005a13cc5d6409f803a0dfc78b83c5002a00741228013001207741bf80791fd201645eb8f8f002e027c1d183c10b3a0c1c1cf84e71eb2097c10081b91bce43043b48360813f12941bf83a924920a4c38887171cba19fc3518b0f0fc6379c0a1814f23263fba03cc3c5002600240ee801d002a0dfc5eb80171e2e0fbc57d8de707d20394014842f06ae15cc72e925b00f24ddc06a4079802607d200ec1af00f2007406680a903be027a054c079003a0dfc00980cd1f1602a416783c50012017404a83a9002a3bd4013919b1f7a247c33182b504aa013c81e90390bca48540fb8f39113206e489491a10ef20c4a066c01d094a01e41d486a506fe004c77a8013003a00842528079078a002400b8015004e260c48f82550496013a054c3a9003a01e407d8013094a02a406640fb8026077c40980e8819b0dfc3528f8a81530074252807900260f14004805d012a0dfc00b801503fa03fc29d82550a9a15241f7826316de060a03cc1af01520074252837f0752004c1e2801501f6033412a83c90e221c3c03c81071a9e3ad41fa8f5c820f0dfc7c6924702bd01e600e84a50752004c066825507921c5c351870f207a1c44353817706fe041c6a780791eae3d540a7876700fa003400083ef09d636da083c013209a3ce2066c01d094a0dfc1d48015019a041c2a68d4f23960a4c38881771c5a2ebc85a4107819a005402c859d003a0dfc1d483c50026002400b8b6f1dea041c3888b5d20ce38f408f84391e7206e48d582b10ae60f940864107803a0dfc0098b6f002a01642ce83c107520f1400480171f72013c2b983070bca097c1f0847f1b8e050c0148fdb0d361a6433f903d0c6a1ba2066c01d094a0dfc0838d4f019a3d52083c37f002603347c540fb803a12941bf8013111e327a054c0a9003a129407d837f0752004c08380e918323ce2083caf1029503ee00e84a506fe004c07d8f8b1a9e3d5207dc01d094a0f140098009002a033412a8e55062e154426e83631c1e131c18140cd86fe0f140098009002e005457d8b6f1a9e2d52054c01d094a0dfc1d48013031e08bc64f91cb07de1c5c35181a4803b0f140098009035e0772009c015003a004c083401d802a42841e2801d06fe004c78b8191019a3d640dc82cf03ca0ea405481dd004e0184331903d2072485472e86690d821a7c335865d1e9a15a45eb80fb056a3fbc18381a11bce046c3a8838d0286071a0d0c0e5237a3f6c0c2844b1b8a0e3c0a686170af2165c0f840cd878a00741bf80131e2e07941d480a90322077401380610cc640f481c92151cba016c33486c10d3e19ac377865d1e9a15a429d8bd7087e017407d8245226e0ad46f38fef1eb207ec050830722923fdc0a8823f019a07fc2d79059218102a600980150152041e1bf90a11ac902a600a90a1003a0dfc0c88013078a03ec78b81dd17ae3fa401384a507de379c1f480e512de0d5c2b990d7048a091c72e4013802a428400e810701520b3c02881a103220774031837f0cd6198c3c28d23154e2a8c699865d2072009c27781b920e246ac18781c50faa358c2118365019216c41b680130b720dac3798caf0dc24a0a0e2c107003a06440ee837f1a66348c0dc84ef0342018c335865d20e207fc05482350a9235a41a886690d820d04554853b087e0054313839d0d5e16bc06641a1803a041c0c881dd058a0dfc6918aa7154634cc25283ef004e466c27781b919d619ac333866901ca07a432e881d0d3e02c40c290710132072a083c01521420074083837f03220774031866b0cba06842778249046a198c33486c1049a0ea481e9039242a490c34f85491e9a02a411181c51e3639845ef8ff303724b3c21c9129041a082415893991bd603946e28259030a293c39541c5820e06440ee801d078a00541bf8063046a14ec335865d0cc619a4360824d0342079435b84ef04920ea481e9039242a490c34f8f4d087e02a407d8351133e16bc319858f09ae22bc8e980e1030a071496781e903fe072c3448bcc838b079435b8e1f1e2a) (ReplayFast.packedGroup 6 0xa720d4c503077226dc72a821b191607dc10889a2833f0f3c1e68a32819b0fbc06640ed8956277a066c06d012201040b885030ade15840f2804d050602de3bd82af26c5022e1da8dd680db01040c883ef00d901fe12d819f210d01b623c823b0ab207ac1f4842f0ae614a40cb926900be050c0a2852d024640ca034c143269d0106006807f00d2010468b806d1d563b6c745854121f649b47e38ec506d200c40458da103ea047c74d81ef0ab5022e042908307da4e44026893509be13841ac406d94563684745808b00da3a6c0f981971d710106006807f00d202dc0208d471a4e492c6778ab3011242047bd8ae91aee09a41b393491aaa35d42a0860b04b603b46b083f7141228342ae85228083492c0448f7b15d21a4c1348041019903b61db918909aa0dd2020d24b07e20f842b880891ef642041b393490ad61a4c574850324de2b240f085f3005601046e58df71b2237f4103848d142d010613781cd006600a407681a90082137c48881a3046639cc1a5830a8353067402680e103c616c40dd8e7281db3e7c80780a32026081c12d83350b6a279c18c8a04819b3be46d88f2708d2388a05bc00d00fe01a4054c561011243ec0f2819d07b501a60d783c500d2021c8428485049246bc02f819706ad01fe0068c7100fe0314259407f801a31c4259926f19ae30c4669853d00fe328c66984b3016e02a466840b7840e14f4274883b229a1d1a03fc4b324de335c0478cbd220e15840f280ed01e60d6c902840719a206a41fb85d30486426c51e400d80fe00341938fc70b5a073c1f38207076a02dc066849714362a6412692690625033601b840f02660f9c58c850b00b2140c1de80cd2372409427383fb099613645d98541095a11ac28a83c90aca07343a3874d02ee18849718431046102de22e81cf1632142c217824d07d215cc2de84970b52017c05b831301aa2a6493445bd80b20ef48d3828e8b5b16e42d681ce8b730edc2b085bc8b5b0fbc85d845d049a017c2d4c19706250c9e00683270b5216b40428d13064e1b5c68c83f70e92339487d81371a2209a422d8d0b1caa0f6c12d84dd140e105c50545ad864e021419386d71c9a156c87d81370e920164281845b1caa11541ed855d09ba3cdc26f8363009a03842fd826f0bf216b42d8c6050606102c30c860f147d16b67498ee31b4e00a40dd45a9801a0c9c2d1c56101160f6c22dc4512101041e0458561145607940838ade864f073c18ec931063a0f9c26c81cf049a3d2c189431d80620da404190bb049a0c4c8af874900be156c32c845c801b31d418e8c23064e31ac274852f076e4c8463c8545040e0ed491e84cb00190c9e2b7852e863b308c6368b6718cd003628a87470e9a419c33c9063001a2e1c6344291960248f425584d514a108760f280910ac2414c083c04d006a00cc628407f8d0201fc08384b924de300c0478c39185a1b5c619848d07ee3954463407f80fe041a0a9c503043607dc10e820702a508764d28419082e23dc3bf89a880ff023c25c83db09be0134068804900561b5c6018e5507de1584088853b115649bc281821d00fe04bc06e81b114e62a3c9b48a8080ff07f418e8291076a140c2d18207064e050c0c3807f08ae1bdc338432793720c9c22d45a3809e26dc2d0c48d13950c7662480a304b626cc20589b0843b320c6448a6118fe123406e83f703fa272a083c191001242640838478815f02bc23b41b189724d1410e831d036106ee04d89bb221206ea009c0132159165e0098ad48b27004c98e451b8026146a2c8c01315ed163e0098af28b13004c804458580262be22b4c01317e1159e0098be880bf004c02f4559802629d22a8c0131999153e0098cca8a9b004c5f3454980262f8a2a3c0131785150e0098ed48a7f004c5ab453380262fd2298c013155d14be0098c6e8a5b004c62d452980263242290c013199d14760098bfa8a33004c5fb450f80262fb2285c013163514260098ab089f3004c79044f380263f82275c0131ec51396009900289c7004c80544d980263b4a268c0131be1131e0098f988703004c1c044c580263e6a25fc0131f2912d60098b768967004c66344af80263ff2254c01317c9129600990008947004c7fd449f8026332224bc0131da1124e0098db88917004c6f74487802637ca242c0131bd911e60098c4488bf004c56b445d8026367a221c0131b911056009900487ff004c7ff43fd802640321fcc0131f2d0f9e0098ea88793004c76b43c580263b3a1d4c01316b10e9e0098d8e874b004c71743a3802634021cec0131ccd0e6e0098e688707004c710437f80262bd21bcc0131cc90dc60098e6286db004c735436b8026395a1b2c0131c7d0d860098f3a86af004c7af435580263d4a1a9c0131ec10c5e0098f668627004c74c430f802634d2180c0131ec90bee0098fe285ef004c7ef42f580263782175c0131e210b160098cba8577004c7ee42a380263e2214fc01317890a4e0098fe4851b004c78f427980263bda12ac0131e4909360098e888497004c775424980263c72123c0131b5d08ee0098c80846b004c791422f80262cf210ac013167d08360098ca083d7004c53b41df802633b20eec0131ae1073e0098d14838f004c6b641c5802634920d7c0131ad506ae0098aac834b004c55541a18026357a0c8c013185d063e0098d6e8307))) (q (ReplayFast.packedGroup 6 0x198c81e90630eb200ac543925082b706b47f740ff9e5a3ca45a38b451e6603fc9c981e11c4a36cc0ad81d8825301ac02481fb059a0afc02980c524de013c17e831506320c940948f8e864b108c02785d3091a0ed402983f708ca1cb454f8ba91e810c667d084e90a7a264218ac0271f3e4a9c7d342fd9df23bec77a82131df90afe0368053011e031493789a705fa0c5415f8cbf0b1a330215fc545040e0ed401882bf08460fdc2e98a1708ca1cb439887890e321ecc30f8a83150a318412281e108760af215fc20719b2440439c906f057d0c561da805319c2337421188f106d23312186c60518260c3217ecca5194e327c65584e906d2221a166cadd00d50a06953804e8427108c3d98fd10e3d04a6094910083f701ac28181ef818a024c8838adf0ac207943bf880a825314943d9406b80d614bc109824c80d7002484c806b049a11742979237062501ae004812900d6091c8cd82810cd501ae11180f90252004c02481fb03de48dc0298255011a07946d590ed075213ac1aa8e4b1e1e02f403583a484ab466c166866683df01240948013044603e40fd808d03ca159c8298dab21da00ac72582bb06d20954787835703de0dc212ac4af011a079402f8ad1102212920fdc24900a602340f2821509f236ac0f090ed05d607ec787838300d602f20fdc4f9011a079402f8ad12442095429d81fb230904a6004806d047604a42a742cd903a09ac0709106825311e4094808d03ca15640f58dab21da078416285291e1e197c296412988f2441c070812904d50a0632e9087092509ae58b805e816f158456f81e50ade024401a80b7009906b643a875880930fbc02440b584b602d204fc4e9076a4ca41254049801a06b404f8049052208f413587e51d921d643389067210e3a7a135cb8f1d4d08f674187e51d1d012625c808f07b6044445587a124de0c6428184df09ba3954026804901a200d48f6812f01ba06c4140821f047a081c3f28513183508f60278b6f26d22e0a04fc09f00121f9426c41ad801a140c11180f906b60b34135845d011a117c0f293bd1c96441c87681ad01a203740fd849300be08f418a83250a1a0e9a166c1e50ac215bc048838084d70d6c11180f9001a09ac0068213876a084c189426b909202340f283c9069e04bc135804d0b02034422780dd059a0bf2135c3c9069e04bc046850304d622f41e784dd0b0e0c0a1e7c26b117a157c26e85830c3a14721e4c5df00bd0d6e1ad8d97048e12e45cb435b87920d6c00643c981220234126435b83ca140c1ad85610ade0e0602683db016e12e4141435b844603e40f28215049a13e488380d101ba07ec02f883115a2095218ccc0300110a3e090817100be09a418c825b06660a3c4a44327a1f604dc04286d71f8e05c422d8e5507b6157426e8e0f06c60c0a18cc12100be09a447142c18082065c036427198260c6413841ed8666081c0f684192459049e090817101ca2384093828fa5824dca118c37b0739065e0b88503032e3f1c04290fb24da1b5c083845b026e39541ed855d09ba383c0e4d2650605065e1f483ef02e2140c0f183270436072427c856917de13ac26892690ae613c40cb814f17fe017c27284f326ee0a3a0e4c3ef07d2081c1da854101be017c09b835b058245cc39c86c50a0208c47c385af0702145c934814f0392251426e8946870310cc9dc8137042a09542b9917501a90b0621993b9026e0ea42b993770582035495a917502860c5c19d926086b715041da817906b50d7e0a7837886b7092c24983a501ca00a40a289bb1c763ada06fc333040e0ed42a080df0462498436386c5029e05340bb87090a0214ac2da85d90eee0d7c1c0432787d205c407c8279096a15cc1b0914524d20a8c0a785bd07f1078e1f7805902e2020c8a381e500e2414c82a915f04c6115402681e300bd07b6199814503da3ada0f9c48f1ba5078e01985fb03c609bc496406d80da30c402083271946334c1ad81f319a10d6e669820709661b3466b8f870d8a45cc649432780da0c9c03684b300822c041ad4375876e41121adc4b30ac229e453d81710a0602440f29053043a0f5c1ed8035006644ac261907f0ef6097c121862d068718dc18f8462864f12cc16fc3b9053b158404883d6835312dc9bd4153829e051462f40cd8ac20cfa036c06d008203341488153185230d42a08c2514ae29540b88503185a0eb41f78c1f07d203942b981a91866395424783f721de30840dd8c390ba60b7c6158123058222f495a84710dc649d448941bb8aba12dc51941a989561b3461c84a71852140c613821b03ee080c4d24153852206a40dd932102a615142a08ce082a74c84103815319820a746704153a642081c0f98153197e0a7466e41538956054a14ec33b23b106ee1f483ef040e0ee472a81bb053a15142a08ce11982312c66c84b707ee03940a7848f121a27bc4c58d59118d0a761dc829d198233641fb848f033e23241e588c6853b07cc119ccbf1e9632520f9d14f173106ee10383b514c231fc52f8c85187a320c01880df0ae613a42a0848f07ee43bc63e85c524820d0c62941a98522329c0b883ef188203940d4853b0a7a0cfc0278ca5136e395425b814f091e1bea0d4ca69015a10bc1f4857307de310463d8021194e140c0d49321073e469c02785ab094e0b7c10d8c8b03ee03a410889a508a2) (q (ReplayFast.packedGroup 6 0x2c047f74231840e1d648ec86710a8a1cec0318cd90d9a3382082c3ed076a13a42a081050fca05e4152823118aa29945318bd8846315041da81790fca323206fc31900ba007411f8231049212bc2b384a901be097c02f911306ae0dec1b84231802a020424d831f064613e411884ea86470ed4274854102f20a941d2431f876a04640378fb303ea2f742b483a90a8205e218cc01d002a03c60408095040e140c0784315828a0d7a186c2cf03fa1ee2078c21b0f15007600e80f105ff0054042826081e3007417f801501e10bfe00a84c7093613a41da84b5015a0a945fc836485fb0ee482f41999df6180c79f401d803a01b400a819907de3e820ccc01503320fbc79e40f187de12fa00ec49b002a0ed400e8ca709d20a9462b82fd191631ec8a280f1193d0bf600a820d076a329458082a1193d007600a801d176a10a472281991c55007617e849b087e0054010850300c60ad45da866905fe108436083b9073e112c27b86cd2226007217fc0ad1f4e2e0c0fdc64503f50bf600a82c1898e06641b0424381d216ec12d832309fd08fe21f82c08193157426e84c307aa0edc72a80c9091e129c24d9012842302f40e9c14f214e19a20c3d39b014501fe2b583f107ca4c9a00ac07f002a061a0ccc21103a600149468062830f0204281809f83ca024411180f9048636ac10e407f802a01fc04f81870c0613aa0c3c4f9013f01fc0c3805d076a13a417e8fb700c619ac33186670cd20d0432e903d02be207434f9101013e009c30183a506a60c5c2af83a90936079411180f9060e054417f80f106aa255c12e81ff0286066411f42ff8936124c07286e904d605f404b800b0286203c087807b05d24cb204fc4e90496027c10890d885fb0924301835685f3466c331903d248619a434f866b0d5a009c2a4854d06e2051449f807d02f6072c0e142cd85764d6425140698576128c0a7812c802b140c05b82cd002a00dc03f802703ca02041f78ebd01c20a0c0de806926de13aa034c07f004e061c8cd81d30cce124c40e897b016229341d24015859a01a41f7801480d313cc8a284ea802b01fc013822301f2061c8cd81d30cd6198c33383a906aa124c356903d103a10bc88d80e5002a02c412e83a500be025c03442cd80fe13e404f83ef00250b2e0188e4923350b0e2dd906d00c1061e0c3807e819710a421380ca857f126c3e0428188721df4940416f856201ca045d2d3061501fe03f808b050210fc040850302de090a150c36900a62f1a121c56101220a740f28adf23120f6c1dc804d0d6e00d4019825f098644ac3bd85e320fe0a841218462854b05149c691348503022c03f83b51422012411d8529210e1afc32e862b0cee45141629269242a053c29680f1093d090e18f8242847b0b0c338917e811701fc508806c80ff022c03f41078b72041a045c0910102140c599821c80ff08f4040808b00e2017c140849b054a01fc14484d0854b13e4144c4e90f8101fe072849b02ea01fc275428180e2017c22e824d01fe0c4a045c0490a9e08ec23c85290052084496786bd103a1ba4005808a84ef45743938341220108f6040806d058208f428182638b72087211ec06d035b0924242807100be03fc1ab41a38082061e02e80488203098c7c74081830e08f434081ad138e49bc2e780a91f8e091487d904302e20174020924b011e02042818ac904d215ac72a8367005600d41f885f30ae2078413781cd0346108c24182771bce39740808ff684ef120c131820704ee364c50b8e0484ef0fdc81b8e251cfa096c2db8a0c84c7373c81b8e44834702042818dff1f4e3cb480e820704b6126419a85b7061a068c502423d835a061c4e3904302e20174020808124de02a4274823d07121c9c1a09101209e013a11ec0a30b7613fc39f86c10896112424c84291cf1076629d8833008d06b60c380810012020c0b8805d008210fc02c8503166622140cdc3c30805061e0b88048810305c4024808104462ba4004408181f205c40248ae902e2012400491af00be01740208681010242045998885208607949de819d006a00cc8838263030e066c0798abf0ad60d9c144833926920b2c2f4861109320a4c18b827706d9035621e80d4819f04640674129804e4a9a022c08d0089011e111804681ff020c34140d99f1a4e4c6e340c9a3e22342035d3931b310126024806b01fe04a406481d9160208f428182a501b20a0476481ad1d5d0a0602984e90fca3a9c6ef8a1481b33954111856101220a740f2821d15be03e41ed80d90d6e0a02152ce550a063b7c5928b270fca3ab42b08091053a079410e8adf07b60364140d12b04be00d4261907f0bc61dec1a1824283b32c040ec8ed916422c7c76283f70ac2140c048829d165a079410e8e5515be4d041ed80d9072e44ac026825f006a130c83f826f017e178c26982430812376c54c82f8847b3a2c7478e8d1602120c2118b0716120ed402985031d0e2a7c7e886710e5a1c7c3ac8d530fce3a0c54c8e8517ba0872064c0ff00d604a40368c6718e6108c1da8053160231d463684e906d2032436182a4825301ac07f804902521b341dc829d047a076414087e509da3a7a140c02705023aba0fdcbdd01d1076676d87e51d5504a603580ff00da319c3668c7918ea0bfc88040ff83f601ac02482cd057e04a4103808f018a49bc3f280ff2336) (ReplayFast.packedGroup 6 0x12d413c90a107de009c8cd82a3097e446c33483af00620d943608a7f0cca02041fc814301d20c1c3a8402b81f2012403181e507de038475e804b02aa155435b8fbf01ce038c33586630cd2197481e86c100560aec1248357059a2b2c12e81b9060e0dc40a1939d235500ae0f2804b005640f43b383ef1d7a05542aa86b70156126c040805f02be0c1c0b78369075e2bf44ab825d028605343a883a50b220e0c10481950ed60f7404e416f8b260d540dc91ab05623a9489a836a82bf40f417b8afd04ba050c0af41558056003c11a83ff05f6009c8cd83af15fa198c3348a7f073640f43608415071a020408d805e8093018c0f280f90092155435b90a107de017433586630cd21ab432e903d0d3e1b040aa82bb04920d5c16683af04ba06e418382f9028646ac3a8816e82ab40f402490a10156014c24d8081038205f40c2805f0286053c0a6814902be0c1c3a8836b074a16441c1858f06d20ebc018895703720824013876b0caa072c2128155037d057e029835305ee0de42778369075e450c3a8415585160272040c49b257101261f7800f0a3208d41ff919b093619a434f86c102fa07040a1814f0736105418387512572017a00ac6e9012e10fc24d814102fa0ba45a4400f801e068c0408015001e057c0248197241a43ec93681f5023e156c0cc82070852140c10d8059087e0ed40298403077205a40aa88f11b463b2481b8ede82ab0da43f481551d8d06666cd8eaf1d2a3a9c32f8e82832f0054007808107ce0c4c26c8541049a495c8378b9482f340b417e415f82be0bfc024415f82be003c04084d90a820c4c1da817882bf003c00a80811d5e003c0408049002a0f9c87d81190ab604c40748085076a014c2748b3308823a9a024c00f009104063da82ed01850326446827111110076072911f000201fa007c15f001e0074040920d0202081c00a8503064e065c0cc80c90a7615042b18f29077200a403f900e81930fc41f0808500b208c406441999bc637e46d88f4b1b75065e00a801d064e43ec936808501024834080820700b2140c24d819703320394129819b0eb219c433a87890cfe1a7c22580b31c2206144418579048a0b4c174821b1135066e24d8e5d1e2e047c0d382448333007402c8101010a00541938197010248346f38db30eb219c4833821e832f126c1f883e507c2081c00a80810a0615040cc80c9227a3cdc35d867103aa3502080c01d21f602049068015015a0164281832706ce182c0cb81011f1608c400a8ef901ca02041da8f9f091e053c1fb90ef1c82047c074826904b6261434a89068203007487d8015064e065c0728081241a0164281849b033607b477e81011f4e08c61dc84028203040406f811f0e5a091433f8b0e83db005400e8081241a43ec193819701ca126c0cd8059076a140c2748289054a0a84074811f08060ee4721419b876a3e3c77a84e904860a9408f8e3c832f007400a83b51b9e372c274849b05120a94074811f1b19057e007815f0336081c00e8503032e02e42b583f10ae20f940f682310eb219c4833851b0eb219d434f867102ee00c407283b5093643fc708817d00be050c827839d023e1802118c3b509e615040bc835483db134475d82f48337007400a8279032e02e4151914506c1057e007815f0a06081c00e8059002a02040cb84c107e20f840f6819a845b122c14b848483db07644fa9347122213540ed8047094e27ca0afc01508860fe400a827901e300a403fc0e50a6d0076078815f00da10fc1f883e124d6007403f86cd03da33046258ce10eb2039488c888283db01b475d82771989057e078807f003a1f940af81ed0eb219c439d9067017a36cc10fd2571b7d07b678b90e91eb1057e93582912401056e07290a311050076078807f1602007403687e502b61d64338873b0062057c4f6919b1b65057e05e8dfe82b73fbc6f3814f0d562e6200ec0f100fe2c040ad801d09d2150475d8cbf02be42ba064c0c90331007624d8cd919820fdc00e4199914a076c42a415b856a1f940ad8f2c80ff03c400a8021015a140c03f806d03320ee43668435073e013c27384a703da0fa419f84ab09aa18f42b9821b03ee16944d289d30a2227620f6cfa11b9614f403241d3a4d60a445e94199802a2c040f680e503a600c4890819883a73bd47c681d3233507b66e68dc7059636a2094cfc1233501fe0788015004202b421f836707e2182c1f1926b03da1b3435d804f09ce01fc13b8ca680ff1b340278fb7043e00c403f8dcf025236a203fc6cd009e0ee421f80ad076a140c01280bd0cca19ac0a1834108fe44047e1807f1c89087e77a81291f1d07b60788015015a10fc1b3860b24d607b400a82b5033107b664f89b70eea32920edc283043e041613f826f01e903c600a80f1002a0b0410640df829e4b7a00ec3b5029e09045cc400f801e017406f801d047e04140ed90fb023204c473781ed0489076e06f800f003a150487d8085017e4e44026802b03b60e1a082c2070936041487d8085026202fc9c88245009a00ac19981db045a418a082c541010a4e4489e802b0ce2418a007c0df003a003c03683ef0fca3ca48748f6a801f126c10380150102140c082800f043607dc118831918c232141bd8c9686332ed427684291c6908c608d8932801f0414103850303fa0914199800f0462086c4d083630d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x17c508849b006a054427792bf051a05d42454033942201c402f849b001e00cc09e415189360bd40ba82ea806b126c2498175049500ce3e08c1909ce42d4180401b8026049400d849f001e15441a682970589006e00d801303d6003c2a880f903ca15541a68151058a00c41d7836903d60c1c00785510aaa08ec1e0816d0a5213bc339823d03fe14b40eb86890e6e028401a803309ae0a9c83f85cd0c6505b60f583070936148426485b3033605b412e86710f12112a0cdc05f0b9e0cdc4eb8237144505b60a181450ea214b200dc01302da006c24f41978286061e88e825c82db007423c415f806e0a540ac401b802611e4007855101f20d3416281eb060e126c11d817500be00a4072800f0aa2141c296852909de057c33981ff03ae006c153415f80620ebc1b4800f0aa20f04072849b0a4213242d9915d258e1c9c38f872306823acc38584fd07e6186c20f4149945648ec1314015878205b2009c15f002a004c7d0800f1f5a2e2c01080ad07de20a46e782111f4d004e00a815f0026003c7d68021056a3e9c2ce849b170a2e245c580ad0aa6428477e8f8f099e097c01383af00623d042738dcf00c219940f491c901ca19a40a481cb1045057e009815f016f024482d80b682bf004c092d23b013d02062ce825e802b004c00a8081024a48ec01080f902be05be91d83bb0aa620844ff8f5082bf48ec85080d91df241e47c54125a476008407c8aed024a363405e82110cd2390c360881b1052013c8ae8e40824b48ec576802101f20eec1f783ed1c821fdc24d839f0842473a06fc5570985020600a80810026003c092818702de039401280bd0422199c40e89bb1c8e033473b408180260fbc00780811c8e3e8c06cc49b1775005600980df032e48ec1dd80f900b60054219839f07d21fdc2a989fe802b005491d83bb01f2016c77c8dcb0ad6466c07282110876208433586691f3e0e7c24083410d3e206c27384fb030a057c0274015a47603e402d843f0ad610ec00a82b50936018c4cf8bb50cc619a42d98385207a1a7c02792430d9a03646e68f3f1df62df45c0895701ca07a40e58184832f037c0cb4199a2aa0bf20cbc013001e04940b780e5017a0844333881d030e0fa407c805b016e2e4c77f8fa90ae62c5c1dc84ab234e4c8c0744187813e3e8a0b7c00f1ba202dc6fd41258026003c21f849b056a027c7d486cd024a267a0afc61709fd0556852806281cf38040c38f2e81bf039c06f4151842e44aa073c013077603e402d923b07de0fb40738b7b0fee10ec1cf40e7802648ec07c849b0c8a03a4071c55313fe2f7206fc0f90026003c1f7808117263e8c24d81fa81030fbc04f404987a60ad48ae92b9011500ae85082ba802703e4015801309a20094007858900920e7488d90a109e5012626880e50ad2003c2c4805b005a12bc85084f30062448441484e4805b13e4268802501ca126c05e91bd0cd6199c33484eb071e108432e881d0d3e06e4374817d222a07c200ac037077e0ddc1f0916a802700ac00980f900ba003c00a84c50042110c25a8279214202f4151866b0cc6199c3348031223604b432e903d103a1a7c360876706ca050c0a683f9087200b441484be805b039421f849b02ea1ba40c2915d089602cc04b801106c20a2c19e81090da646aa00ac02b01f20054009800f03ca00b404080490aaa1adc06f80bd0cc6199c334903d103a1a7c7c180e32236255c1b8837903fe0f041f485730fee14d2071c2eb12f60daa06fc2f522360e9a040c03b090e08d41cd80bd0cce20744bd402d83ca004c029849b00c2198c3338669207a207434f802d214201a41b483af00622bf44ab897d24860e9c2c8838301ca1ba40c28011065501a624d82f506ba0daa016c00f005a0e6a00ac02b01f2016c00981e5002a020406f85550d6e01843318669207a1a7c07180e706d200c412e8957028607fc0348123256a0fa45f5406983ca1adc124835700d20654183809702a1039e17a82bb1f0620a417b40e380260184333881d0cc640f402f80e700621d9c071882904921214072826a81cf0bac89b82f481c7122c89b828c81bf004c0078487046a0bec1ff80e5017a04b433381432736207402f80b10246465a040c1e500b6004c007803700763af424380e1050602f433381bd103a427c011401583ca004c007843f00c2198c334903d0d82020402f80e3002a155435b80e704ba255c0a181ff01be0f0418381510036035c0eb8ad882a3042408782e31669037e00980610cc640f412e81430e0e037c333881d0cd6197424d843f045a0d4c14691bd0dd213bc0dc8fab03e1039e00980610cd21b04040805f0cce2074335865d09360bac17a8355272646f437492cf05ee4574210809703fe0a9c149401580c219a4360869f0cce2074331903d09360174007848705f603949c991bd0dd209744ab841522ba108404b814303fe0ff440780152695038e00980610cd21b04333881d00ba00ec2439393082a45741fe855f092102760a282510d360702016c145001e126c57e825105f61a6c0168ebc80930e6c88d82fa805703e4007802b0b12131c1f784af0936428427983ef095e2bf41ce80a100620ebc0f285550ad2017427c802700c229fc332866b0cc619a427281430dde40f434f83070ea2255c02f81ff2292138c0a8868a805703e4007802b098a) (ReplayFast.packedGroup 6 0x6c0118c49187629641fb87ef02dd008e1d789ad1056362a00dcde50766006a005c0050026134485082f5048e3d2c2494005801637640058005004603c40728013005a206c1f883e124d6029c4418f771fee438c67040a78d361a6439d903d017a4144660402d98020d9c305926b02ed002e002802301e2039400984af17de126c129839d005a153c85a84e709d6002c0bf84f280172ffc27c4005800a3764005406991d6239c20888ed05521384472822b11bd002e002802301e2004c072856b10360fc42b883e507c249ac005849b00d200cc24d80e519363d7405e91bd0cc619a41c7903d0d3e01944ab8229030901a624d80e504a61b7c0c48cc518ca061c0b08ba6801703940058c931ede02f485191f68017080400591f70d923e1a005cfed14d6335a002c02301e20394009800b2142001424d825300fe017c0538069074a094c05dcf4b0705029e02c859d21420f0421c90b50f86047c84080a711d213242f280bb030e050c6c440bb86aa0bac100802903724b3c47086bd0d7e147c354869f11d6061411581c2814f0a0c01e81bd1a8215ac053400581ca0aec1d7803101760dc404d917f0ce219fc83380b1000a45941ab40bba16a139c1ab8bff0491002e0728223001e02540af80bb093601fc02f800b10a6212c264813b0bfa17940d188590572213c174884c801702ec24d80e504a6088c04a83c1001604ec29682ad10d646f455f84c90842454a005c0bb034610e424d83c101ca0d542948187017a002c0a186690bca1b0423f847b01a6112c45983eb01e9068e21c849b0782039436f8189058a14845d381870bca0ac40a18cf8831346f41c289ac817712cc15d8a6b06ad008e00980f1004602ec06f83f107c249ac0bb801d19b207547f741779ed6334c8718fe8817712bc00e84e4807f123c24d84a2804703c407280130046037c850803f003a05dc15d403f85ee0d4c7a5828c804703c4072801301760fc41f183e507c249ac011803f027605a446e8145029e054c0d38e5a807f0eec072822300b60e7c0c481a30aa6416c0fb81bd11ee23fc6a08227007e23ca0d1d0b12516043a011c01301e202ec1f883e504460a0c0d1813b20b600f40de81f70f8a008a0d1c28307e20f9402d905b007a3c2a05dc223012a057c0d180bb003a084425941bf885a12ac31e8afb02220cfa078c1bf07762d6c0df80ad037e03c40098223214239540cb8169039607dc0cd81d799b207568718f70839703947f781f31cb906fe078856917de06fc85084f315f600c4072912109c907061f480d581aa15ca0dfc013044602542a7847d02db13cc87184ea81e303c41dd8b5b01e202b40b641ad895610b4202925482db03c42bf80e50026088c8508e551042120422881f7032e05a40b6819b030e05140a981a794d638ca0cdc14f07ee25d20b6c16d029e24720cbc82100b642fc0b7416d997e3fcc7ab81518a9620f2078c01302da03c421683c12142065c143819a81e3004c0b690a101e2054418a825d0ce219fc0d3828d12f60de20d3c0e502ed05461f480e5277205dc287828d02a215ca0bbc031075e123c0a783f70ece19c433a81770d3e1cbc9868467008e0e3c3d240f185ee03c4175416d844602540d3847d058e002c162852902da1482005c0e5004a02f433586630cce19a432e903d103a1a7c05891f70022002c1c88316834f088c04a80e508fa39540d181a7017702ec24f41a7829e0fdc43c869510a1068e162821105ed066e57d822f0a7e3d2c2a34197a1424ee457d83a9053e3d2c10a416d84023e120a8c28f01ab171406a40bb94d60d4a03fc33325e500ce19d85b3258d006e6db8de7135a310a009c01b0066004c03f800f064e1312056c4ab104101fe00d801300fe0eec5ad407f8026006c01980ad096a2bec019801b07f2428415186f107de110a009c01b0066004c106800f19520084056816e8067006c019807f0176003c04187492362457c36b8589046a0c04243805f07360acc0dc80e5013643c205dc07f0066006c00780832362457c0838589082a08d4180805f0f6e0e6a03fc0330036004c00780b70aa100ce00d803303c62b9c019c01b07de48ec850801308f2039400d81eb01f20b141f487f7047600a4283852d216a01fc24f401b8026003c00d8033097e3e8c6ec8ca28067006c0078033098a02ec1fc90a1052e0a8a05dc013041a003c26280bb015a12d401080808177131c22180e50042003c262859d096a126c05690a104f20a8c2b9817506c20f9402f865f06ca047c0cb880e8067006c019808504c2021459990fb0936003c0a880df1ba23ea47c88eff206e3eb40ba80bb1c8d037e04283bb2082037c3df415187e2021401083b90d761efc1eb84e7096214ec02781511bb23eb20a8c4fb0a4a457209ec55313fe097a019c01b0042004c0078ca9006604f465290a11686327a09ec3bb015a29a41f687f7060e0e7a019c00f19520eec653849b004202b4029836707e2182c1f1926b073e327c2738369075e4544652881b19561ec200dc013003600cc25784b3010601c41ab90b300be0aec1d78031035a494c19883708067003c0a4923b19a9006e009800f003600cc2a7808300e213ac859805f09e604f42689253073a0acc5b9413d89d613e4038803581fe017a019c1492476337a00dc125003600cc02980712166)) (q (ReplayFast.packedGroup 6 0x25401f8487026a019c1cd814500c6093c42f866b0cc619a45bc831b05da0bc4170865d127e1a7c430886310da21948b2817b040a0b52033c00b065a003c0028589002600543a783fd0602050c41981b2807f003c002800b065a004c07280bd0cd21a7c8fb817b07fa051400a839a8017003c00285890026002c02f833300ce0ffc24d82f30b76105401f8453013a121c06a80e381be0e6a06ac43902321f6a04ec49b01ca01fa033c00f000a004c005805f0666088c01f809d0aca0ff441988bf1386019c4a9409d807e004c005805f0666003c0028589013a0e6c0a280d3082a12b405d84870266248c4ef82c9129a0c0205dc00f028a0ccc072817b0d36299c180409d807e002c237803f0242003c00280130016017c1998223090e039447281db008f049c1008300807f004c005805f0666088c04a815e801700140098223001e00ac005856507fa0cec419821b13d60c02015c00f000a162400983ff00560e6c04e803f046a0c0405c8046807f001400783ff00560e6c04e81450936105401f801d0262121a04ec00f000a126c00982230aa20254415809d0fe20bea015c00f000a004c2c483ff00560c0405d8415017208d4023cf4b05f500ae00780050b12126c00982230aa20254016848703120c02005c5c7001600ac09b917480570014007801507361624009855100c619ac331865d127e4594180400b8056005421f85fd001e001429985190026088c20a8047091e002c04a8137117900ae002800f002a0e6c2c48013095a105411a8301040206e48b29035220900562e3812322ea003c00280130446005450d821b060207dc04a875e802b003c00284150a66146424383e9042203542a84005802a3764071802b002a001400990a104460fbc40d876506c605842ce881b044607e40a9813d138a09b40e6416180b604fc3e6415f84461c920acc2230e19054e208841d137e2afc47c412992aa105c4a840e3802a006c009802b000a0fbc850812902a63fbc071900e82a7028c0a9849b0c8a08cc64141539e4e3f9c7a58f688253004c002802b214239541f7822303fa04a41228153066605647f441298026088c01581fd000a428472a83ef02520ccc0ac82f307661e7c65e415983360fdc2c589be8253053c0948297056a32b2094ccb11f6a04a47834153852e0adc66040e3852e075a069c1451301033e0319133014502ee100814f0766108c03e90490ce100ae00a8005005601be09890fa805b046c0b7402b80de00540028013044600b415a802b214202ec067881b01a6051457e82511fee1a6c83d40d39cba438c71a40cf9cea2bf47f740bb856a15f45da8385085226b4719881b1c7100b6002801500de004c01690a101763184660814508520ebc14b912719b241ec40d8ce08177126c069881b019e051405d9135198a4e1438f40d38936054c06991350e3e40f4365825d197d034e62c829718bd033e62a86df18c902ee9ca872120f501be002801307de42840bb90a10026001400a802d07de01bc41084810176206c0678e5914d638c205dc015002600141f7802d214201bc111816901760fb42008e6d1cb207dc0cd40cf828a018c41586691fda1a7c3ca40bb80c620ac86e866280df0fbc62e8cbd028a2b2c33a872f15a6334440d8cd70676152c0d98c92805b088c015c11b1f66038a00ac02d000a004c00a802b00be01bc85080bb0936033c1ce84f3028a10a449e83af224d033e02c805f05e6034c067859d01be0dfc2c2825e81a7088c13040cf82d213044bb837881770ccc1b882bb028a2b2c33a869f0fda1f8a037c05f0026088c04a830c80570054002802d002600ac850815f093601bc1ce80cf09e501be09880590176051401f859d00de033e56586710f1244d2037c29f0a8e097a01fc16909822492015c015005a004c111809501a6126c015854f073a027457e80e102b213ca015c013002a00b406990a1017603640b04015800a00b40098223005604640378fb302da017c00a8333098200fc067843d0b9a068c4a889630b1616ec492814f09c9068e2b3825e82db001401581191f66004c889816d0232444c037925301423a9417380c304be00f414281bd053105b608c8fb300de088c0678393073217dc12f415f895e057c15d402b8026088c04a81a300be0ccc015849b037e153c03186690d3e0614070815902d906fe02f8333044602542dd81a7044607e20d3c88d112218fc44b402b802600b401584ae8347004c0028223012a046c111816f83ee217a0b0c52904763d2c16240bb86d602ec1d2402b8056057e1ab8f4b049103c649c85051239037e81f87211279034e259802b10560dc2053c8d5117626f4450402d87de0012005c5fd062a05a443d86410c76191c318887d10fe21dc440857506660cbc38e4005801637640024023877606fa00dc3bb16b6037a002c00b000a004c00d8c4b00462b6c1b3860b24d636fc8718de68037002c00d80050026008c40d83f107c249ac01680a714d636ec2be8dc2814f378c2be8dea805b313c61f86df188d008e00580ad0037001400d8c4b1bfe008c15a8df88047001400d8dff029e2b6c00580391bce0fdc0cb816f1caa05a43f7401b80160014009802307e20f84935801b014e13bc01640a7987e36f415a8dba805b29ac5ff8c3c8047002c00280132142065c0b483e90802) (q (ReplayFast.packedGroup 6 0x40098063056e19a4051869f06660612015ccb705e6336a00ec49b087e000400580050026088c0ed87ab02820074015804301a900ae435886709621d9200ec43f001e00fc00e80a3013a406a00ac0e10002002c0028013001e0054075802b19aa3f3419980630cd21a7c0c2817b090201d40a183b9050100ae219811d22621f7c6ed852701d9005600080050026088c0ed87ab002a05040fe8068802b004c11180010f5600140ed805b0016003c00a804300560ee425582fd067e139c29d81f907be129c037825726424082037c00f196e0ccc1ca89a08057002c009822300021eac0708005001e1a54015806f091e039a037c001000a004c023c00f02aa018c0a786691c02028c34f8e108057003c66f8cb719b60ccc0a7802a802b002c0008013002a1b5c24782230f56028c199815e802b002c36b800100160014009800f0d2a00540a78e010146336c01ec33325d6428c05e4015844621ec25b876521510006005803d00de031c00a800b000a004c007800100ee011c06c800f00fa397c8718e36808f003c0098005002a031c03b8c630852337c05380471985029e005800100fb192491e4047875e00c48558c988003001400a80c7001e00f400580130002011c03e80bf00860384111800f014e051463180630cd21a7c0c2832d04360352053c17d124a246c34d83d10e76249c113822b00c648b46314047807a004c111800101d6001400a80c7001e002c5bc81670636011c03ec49b00ef405466a8e7100c619ac331865d127e45947b64047808602fc06a4001800200f407580bf018e005400580050026003c023824f1ce2126c73d8e7118c615f443584b11cfd011e0638015059e002c00280130446003c5bc8167060a0ca418d8321008e129c430886f137a2192023c45910c20804023833b014e12c40808ce31cfe2bf480c4047917223142cd85dc8003003c002801500ea031c02380e10016004c0c3817d0d3200041008f5b06fa3dcc1db87bc80031a6481e869b0e7601f403b83b30002018466d40c78016031c01e811b21f5035630a83d112a2250c112892e818f00f4889805b0016001406384f705f9031e005803d000a004c580811b1f66444c007825f151a2f6c8718b6480d3217c49c893300860894494403d802a002c0028013001e035401e80691c0648346f48dc11e9636d2034c01501aa00f4005800500d20ee402c840280d3003c002803d008e003c002807501ca002c9068187018d00f6002800f007a37ec8ff8c4d0472365201ec0050276002c00980e5007a041442583f107c2239c20588e907a201a2082c3b9055a0d9c21a83f107c211fc23b84b1020a17d201ec01304460014007813b01ca002c0b4804700ea216c46e8925030e00f402181db079a0f44063837711661852085c6cd2031035606a800500b600540cc800a820312c4236926b1ff1035600580d501c7047c87d40d5801e001400a8013007e03940058b01018e00c48908cdb01a7438c7b940c7801e3fc400e8fea815f2c040268e5509c22144208885680eb123c24d9010807f003c6fd8c4d056e380200ac00b002a04dc87d401587de0052015ccdb091e261c25b83d119c6152c4c44015800a004c00780af0056002c002800f002a337c60a8e7b004a00fa00ac0050056039400a832d002602ec05e866b0cce19a432e881d0d3e05ec0a280d48057005400580050026088c00781a9031a4a1c9b9807500560394057cdc123fe31344d68e0280eb06a409184332526016c1dc84ab01da18f405783e1114d00ae0c68123086610fc16792e9113e042c17082e5120223bc48189050aea053464e401580160014009800f0056337c7018c15004a005473d803fa236074c7fa40159c0603940d4801506764082015c0050026003c0158075007e004c19d800501ca031c06980bd004a19ac333865d103a26ec06ac025001e02c400891651c6d034e00583b9000a003c064d32119c5031e00780050016011c0638211025a2c047f840c7801e039463181f319b501d60028013001e00fc015800b000a004c00780e500ea0ee405d80bd0cd21a7c8fb817b028a4c8473f40bb801e0394631814502f61a6c34c868d207a031c20d4075808e05ec34d86990e7602f463186cb19b5011e0a2814f1ced00ae00580050026003c02d92930866048c01f802b067606a46718c1d0422407c1dc84ab05fa03b4057859f02d500fe8ff8c4d135a3702015c00b000a004c07280158246088c43388e526ea010c0ed80f50c2a0abc1e88128801700140098223001e1624005832d002a0ffc015849b00be0bcc04e8415090e00fc07180a100ea04643e5403f8b12017c2dd849b044602540fe81a6802b002c00280130446003c00a805f06c609cc01f80470266465405d839b0a0a034c20a84ad22ea18a43b88339077a1fe205dc4330142376c0804047807e003c00285890026005402f800b065a121c05d839b001e121c111821b008d00fe007800500260054005832d007d019e08e81fd10bd00fe1118095060207e410080c8802b002c196800f000a1624009803f026e00541cd814500ce4654178830103660764419917507f9019e007839b028a08d42c4848701ca05ec34d90670aee0c0200ac00f000a16240098235002a0ff418084ef040243043c78f86807f002c196800f000a162400982230aa2) (ReplayFast.packedGroup 6 0x3954007803f04d207f4021801d001e01247d48f7314d63fc2024c3b32726012401d403f8016007c05583f107c615c41b3856b008e00040478add003a0314007926f03c217242f9826f068a0af40e6805303ee0c4401f4053803a003c6618cdb19aa40dc6314049803a003c7b68a6b1f4500ee00e800f00763e42023c001003a07bc005403fa0324e4c80f401f8002002c04784b907b6031456e8e55003e00fc0fe84dd0819010e6618cdb190e0f6465b403f8002002c04784b907b604443d7801d018a2b7472a800f025e201445e84d517b6307407d8c10803f02dc005c01d0002003c004800b2132121a005c00f003a154411a80270b12002c1ff8001001202f433186670cd240e440e86c1007e0e6c00f8254807f0024214809b17460d1c22280b107fa050c2408220803f00241a79393082a023408a801f09020ff42d9905c80170074007800b003a003c0008009046a0954007801d0156000400485330a32392c137910704ce037201dc9ad1eb500be29d854b005d00e62fe83f4806b1d040044031818a002200ec001003a00ae047905a804713341ba401d803a0024000401d8e82000200ac05b0e01000600e8001001e150c00a809f004631dc04282610002003c00e8543004631dc7e38ecb24da43ec00a809f1dba36947488ee51d4207d432f8b4c80470004007801d1dca150c7488015013e3ac476e802700c219ac1a090c51dce1b348678ee0803b00746ec801d2476005400090a10aa620844ff84810086008c01a802b1d3e3b242cc8e8e805700741dd800100560ebc0188a6b161a3a048cd866b0cc60d0481e90c500f63a8c0ff86cd0e6e3a7412f806a806b014c7578e951d063a9c27781b9004e466c1b483af00620b0c33586630cba40f46ef876b0caa46ac065825c80573a1c74b80270b29008e74d8edb1d5629ac762401d803a000458c817f1262136418984ef049a008c5ff83e6804709345088071006a117200ec01d000200541e2852f09b2142c58c805321420c1c498824d06d20ebc0188027233619ac331865d207a09740a1831303721dac32a91ab0852025c0ab401d8002125c1d9852f09b200740008015078a125c21183b30a5e136458c803b126209341b4919b0cc61dac18940158002003c00a80230a8600ac1dc8b5a80570fbc0118001001e3b840118001001e36942a180151c9a43ec2ad81371d7e0d2c7484023802a00ac00080231632142c57d402b802a006c01c801500020c7200ac00f000200542a18c77165e00ac1f780cd03a63ac475090e31d9500ae0078001002a31dc77083b300563ac477289ad1d4100ae0078001002a02dc2a1401d87ce26b4189401580020fbc850802b0ab600fc91d80ad00862d4c00e803100c200543319091207a43d474e404398ea319c6368b1318d500fe2ad852f08ba0934498809b06d200c40ca831280570fa41f7805b032e2c64297850b08ba093492785730e02177c02f81231c31007676387451b3900566cd87451d59004e3e784110fb1002e1f78486800b137c02640018026002c0028001044607d4936400580020014009800f002a0074015803f0086405473d849b028a094434d893c8087004c00780050002005400e802b007e0ccc09f822300c619a434f8043093639c40a281fd01e1010e007893d0c8a39c201fcfcd01b2394a015c00f19be33546318cb70936037a00ec3ef002a000400280130446003c09c802b007e0ccc021801d1c0639ec072814511ba1414472401d802600140058001002a0074015813901da16bc031866b06824c4c19f40438272088c3d58158807f3774729803d81ca02f40128667103a26ea015c00f196e313419980ba803b0fbc00e40158002002c0028013001e005401583b9087200fc01e80a10086011c80a82450936018c33586690dde1a7c8a487e32042050c2588280808f003c02184390772018c335866906821974377869f0d82011c1998049028605940b18181025a120424d8feb0c7a30148b84049801e4a0415887c705b616ec7b640478772016c0078fcd0936012417e853b175d010e66f8cd5196e126c2dd844b06661c9c39486ef0d460b6c03c87e2807b010c02390151c06091424d803c808f050422c80630cd619a4377869f008e01a4253849b021501a61998e110fc637ec0a185bb25ce01ca023cfcd1bba126c2be80e5011623a2021ccdf19aa32dc04e8c4c807f002c01583b90002040c0098001001e00140058015005600fc02d82fd095610e41dc80431c06305412280e5004a0ccc03086690d3e05ec0a1925508ee16943054043801e0004002801300160054015803f00b60bf427380630cd60d043d2833e807f0ee408183b9189a039401f84a7019100fe255822311f900ae00080050026003c01f802b0086011c0f39014808f003c03a80630cd21a7c36087e3029e4ae48084043801e033c7e6402b99be00ac66a403f802a000400e80a1023a1d3c06186e32125007600580050026003c00e848f19b630340e980d31fe1007600080050026003c00e804700c603943348ddd1c021a7c87b401d8002002c0028013001e2a2465b8cdb1496074c661401580020014009800f01c2005424d801d007e010c66f82450af6018a021c0a1093603840218155028602fc4074043893601fc65b403f80020014009800f007e00ac66f403f8936)))) (q (q (ReplayFast.packedGroup 6 0x4b2c01f847e800700040e2804500be14240d5800317ba0e8a001c001038a10fc023801d0012073c02c85090356014c001825f0b3a44fc0e3405380020c3c0c7801d02964b2c000801d0012073c24d87272269012624d80e50052062a022c001003a00240e7843f008e063c0a5849b02ea077c02c85090356097c3e0859d071e00bc403403580020c3a00ec001031e00040e28001003a06440138035008a06bc1f781df01ca02f433586670bbe197440e805f137602c41d180970022048c024918e808b000400e8191004e0184335866906821b04022853900bd0116000843f008e000418780012142068400e8191004e00d403086690d8219ac32e83410cc6014427781b922c6377c0ff81c7008a45740c140458aaa0d4434485e51f921aba00ec001038a063c038805f010601140ef830f00021d240d785bb003a494c1d14045800207140c7807100be020c01a825b008a06bc8af83a3061e026c15981b902e646aa022c0010b76272418740358002071400081cf008a00040c78053000200d402340538002060c04681ab0d020644029805f07de077c56880fd03b9014e0008509035606da022c001039e1424035805300be00040358681032201140ef808d017a199c40e80790746045c3c081b480f302f4333881d0052026c05a406b800201aa022c0010a120114035c741008d011625d804480b7000419f843f07b60b440488005008601ac02d80791ad20fdc2478e551465016e1ed809100b501e6281833b0ba61254513405b887e010c00284b700b501ae21f800500020cfc6be8001067e0f6c04287731865016e1ed808500da0f4c1c983db010a016c3b982d107a60e8437e833f00d5016e22b85c70d65010e000800500ea14ec2a0833f0dfa016c16880791a3635f46b28e55091e010a03cc075000a14ec02d83d307420f6c04282d10dfa0cfc2a0806d00d7000468d8d7d1aca0fbc24783f719e634ac87780e51a0a4e6c16e405b800215042a284b71b0900160008075000a14ec19f8d4907620fbc02d84b7009e14f46a5405b80021bf46878ce901ca0cfc6a4848f05a2350c72a83f721de256467e890d08aa4c8c06087ab146e03a450382d7143100160008aa101f2001436b808f1a1e008402ac3b909560a441f4806b0ae500160008d49000a013c990926f076e343c6a1848f07ee39540dd4005960200046a4848d0ba60ec46a183f7000a016c67e8055085611943968a9f1a9500160008d491a860fdc2e985fd0a0647bc8a08a3d147212e41e886e307de49d4002405b800210cc02d8d491a860fdc24685d30bfa140c3a78ce900f201ec39985a70bf2436c0cf827f04de043c98c80f5218501ee03d84b9022e259203dc0011a92350c1fb8d0f06c60394707890b2712287203cc0010866350c1fb85d30bfa140c09192b1129e3f0c06b895c80eb000403a8d470a0600040d7807783de027a03ac06f000215041118503035e01d469b821b010a118493690fb0406345c0fa82ef114a22742ae833b1af501d60008d270cda30c2037c0011aed01ae2b6843700d6036c23a406b886e230a034c4f70d75005e00b80a280a7088c07c89f0808f011c01d80710076011c02f805303be071407f830e80a700ec0ee8047035e063c02f84e923020afc0e7403b835e07740c8803b03be014c03481cf031e0714012849b01ca062c1678531034a02f482e866b0cce197440e86e90166026412c830f259e4e1c105820f0cae4a0a034c0530076077c0c88047035e07740c7806b08520e8c03481c480d7023402880bd107e198c7e881a080d34e4c05e81c70cd6297432e82b1270e0c3a029c03b03ba017c0c881df035e063c27485bb078d01267d7830e807706bc0c8805103ba01240e7849b00a600ec02f811b038a0c3c01384f100c219ac331865d270e0ac475281c709821f4c5de403b835e0644024818f0076073a029c1af032201240e7849b074606bc0e280270cb5012684c8047829607740c7854109d20c3c0e2849d24ad010e1fb8958807f1a848ad403b89361912019c42906d20eb4563401fa58a457200ec2b30e25003e250803280170ccc2dd82da8003007400f800f0002002c2c480890f3640543498e7b2496380c5998add1fea40dc80d401f8076000400f8ae9001500ee00f800b003a0004007868101720ffc442904305f6121c1cd82350cbe0c0200fc00b003a00040078681003e492c4e38693007638046ca8dfb1bba49bc05484831c0e37442a584468077003c000801d0016355c00f89c70d261a0401d803f0086011c79780a3069239da023c01d0002003c2c68047206e49bc73f4047a4de3fe2021c01d001e40447388fcd06963caa01fc01d001e3ea47d18f91206e391a01dc001003a07ba00fc00f000200740058d570d0210541ff82fb110a410c24390370735002e00e8001001e002c0628add011e395401f801f1fea406c70183f701de013405784e11195007e01f80470002007400580c515ba3954047800f24de007c7008fa9203e03bc2a5804d09be215200fc00b0002023c007801d003e011c01f804324de0124077804d09c20ecc0628add1caa07dc01d83f711f610744e740499bf637442c68e0680872b7466d8ca919aa49bc2c68ce2807f007c005800115ba0074007803f19be40549c9901a807f002c00f80ab008e000400e80c515ba) (q (ReplayFast.packedGroup 6 0xee40009389009900061db809706d20ee404e8393011e05c401984810002035c020804d21da03cc077813300e213a45668141022e40bc08681cd05361032019c09706d20ee404e83f7011e231c047804d21da0ee404e8393074212e41e5819d0326035c87d8109002a0504028913512b60e2c38f40298aa6100c00ecd5d145620e2000c483003a000424c809d24de0004241849b01550076000801d01421224059401d800212640198029006a005400b80b90072021c00e4039874242047bd811300be2da4081403380ba000421f803b090600ca00ec0390039000621f83b90782000201bc017013d00ce1dd80a0805f016400a40178a06000c0248033000602142748059002e001407485bb09fe1cfc3608449089610a42118481020a05e40574017806e15040198003010a0174827873f0d82005c01780b48067000c87d8fc701c604ac09b8309006e02c403a809901d6156c019807c809302a4083403782e2000c87d8fc7005a021401b807508a20fa436b81370b460f6c20080050aba13749328765060500de001808509d209dc0248541209e1cfc36087f5006e420c9c883ed009a24d42708057013a15741ac40578772137c2b1403780ae000c2748049209e1cf4354881d04ee00dc366807b06160994099405789d2000c024843f010a140c02c8d5d06ce0fc40348036809305c40018149010a03dc24d87c101d2038c6ae81050092047a01bd04f0e721cfc83786c10fea019c92b80a6805f01042dd844b071212048f980aa802f000c02e827d15d2410c020926f002e16ec500842908460402016d26d00050056017801501ce01b421f802d00ee037a016c0cf005e00dc0448e5501960054073806d084603ec1fb83ab06d21504478858d105a15740704015802a04d402b80d4802b00bc4108481077600dc07d808901960fdc1d5802d01b60fbc25c8147028a43bc00a810e80af015c017905b006e03ec04480cb019e13bc6ef871f011e1fd40a24089805e0ee40ac80df0d9a0384067854b0112039c2a980ad026a16cc0fb8809131a2772044c08902b2037c01780cf0d9a038403681572201056616f802e82af1ce4837925701a900de01783b7204a1334073803715be037c06781f709aa035410d84da82ab03ac3fa80ae808f10ec7c040018002011a01dc0010075054e0009366829f000455d414d80022a720a5c0011579051e0008c1e828b0004611414380022ada0a0c0011a1104fe0008d64827b00046a5413b8002346a09cc0011a8d04d60008c308267000467b4131800233ca096c001152104a60008cee824f000467841218002339208fc00119d104760008a92823700046b341198002356a08ac00119f5043e0008c20821700046834105800233f2081c001074504060008d0281ff000469840fd800234da07dc001185903e60008cea81ef000469040f18002339a076c0011a3d03ae0008d0e81cf000461b40e1800230e206fc0011851036e0008a5681b3000468240d7800235ea06ac001184d034e0008cf4819f000461a40cb800230ca064c0011afd031e0008d4c818700046c340c1800234f205fc0011a3902ee0008d78817300040ee40b580023442059c001039d02c60008d0c815f00046a440ab80023462053c0011a71028600081c6813f00046be409d8002360204dc0011a8502660008d12812f00046b440958002360a046c0011a7d022e00081c4811300046124083800234b203fc0011a5501f60008d0a80f7000469740798002348a039c0011a4d01c60008d8480d7000469d4067800234a2029c001156901160008ac4807f000455c403d80022aca017c001032100b60008a54805300040c7401d8002060a008c0011581003e0008a9a8017000454b4009876215141b940038002007400481cf0006064400781af0936018c33486c1001644d41d1400b8002073c0d7849b0016064404a8011038e13049c9886b0236077a008c0010322018c333881d0cd6197424d8439005a077c01280e5237a1ba40aa830f071e025c008814322c1002e00081af0322073c0a5818f00c619a4360869f0cd61bbc02f862f0fc6002c81f802f02860ac403983a2801f000401483a3003a00240e780030322003c02f814b066602540c780630cd619a4239869f00ce077c07292eb02f647dc24781430306071c37c81dd25c20c3a014c01d0012000c00780f707de00040e7805f02960ccc04a81df0272039442587ab10cd003e000801d0012000c0c881cf001e0e8c1f7803d03bd003e00e8009000602541f780010246073c0a581df01ca212c9ba828301ea4dcc13782ab10ce2174112821910c1000e000801d0012000c0d7800f074600fc28481ab0052286c0e04029800200a401fc001003a002400181af001e0e8c0e7814b07de00040e281df01ca0a3a007c001001e071c00e8009039e051c00181af07de077c5cf9060801f0004007805f005300a40ee8001000606bc28481ab15f500a60008003035e04dc0c7801d02960c3c0e28009039e14240d5859724ae41bc45e86c5095a3e1c0c1400f8002000c0d7801d0012073c18780010296071419982cf0566003c0ef80e50052096c04d86eb05b1003e0fa919480070004187843f008e063c00e8009039e126c02c814b0a1206ac0e2800303be039401480490746003c0c18039087616741e085e50c16) (ReplayFast.packedGroup 5 0x19c965809e800b00140648037002a049c0018b01013e13a4032853d0a820274057809304390016003813100160ec4003848300062c049c98015010a00b409f83f700923b340fa813b01c60012005c095000f108c0018b01000e046c1b483ab00160e22003c017002a014427483b1000d002e38f876b0181002605d801700dd000600180190002208400680110012000c41085530046000c25c83bb07d23954226839f09ea054c009923b16b627fc0fb8f510072002a009c143007e15ca008c003000220841dd93210032008c72a84510f9e104c009877f0f510036000800310420eec99085530032008c08e812d024e03e4099813107ee48ec08f8e551ea2152c417400989720eec13a8f5104f609b407a4001800600645808011087e000c00080f9027e02dc00b84e90086019400a4001803239540008003002210fc05b80f1008604c400b84e913220052000c011075a00640018001002a003401b80171c9a123c1fb8005a1de0362000c0110006000400c843f00420fdc002848f001204ea010c003087e027c004c0b709d2010c0324005800600440008019087e001405580b700fa03ac02181bb01da0024058400580060044000843f01ca00c4228890d00b602dc01084dd09be00140ed899d13de08940e489ca8063000c008843f12b200c404888688063000c021895b07a221a2008c0010032000c05f80d3008a00440648b0102360fa41d583f701ca123c877810b1c9a005401285730106466c2ef866702322074091909f008d000600180010062031408d40318096000403c80550061012e02a8001006205c40068027013604fc30480608003012c0b8800d06de000c25c801900ae050c01f8127011e1ebc37e81e124de395426e84df013e09bc000891104ce2b4406e80a280af012c0b8800d06de015400c8e55000612e404788ab0dfa1ebc1fb805d00ae023c25e84df03fa16840004057811e12e409788050362137c9b4800080970dbc00184b902e2006406980450022012c00a8e550dfa137404189110bbe034406e811880ab02dc001404b8d0202fa010c003096e157402d4005800600140634019800612ac410806900ba015c00183b9095610b431e80cd07d20cfc08881d3043606b402a8021077212ac216863d067e04441f486d7019a074426f857300aa07dc2f780190ff61ac40254069800612ac1dc87bf0029015e001803500160ee4255842d0c7a208402b80bf01d61efc02a81f70162086c10187fe80bf01d405d40578ac22942020c03501661b34076403b8116019c366807a80730fdc07288fa800f45440038978806b2b740014033a4de000a000c08f076e))) (q (ReplayFast.packedGroup 4 0x16002800721320002003c003000a10fc0924005800e001409d8035013e433c03f4007800a001c2d98499001603ac86280a50e7d002e0018051000200d40778bb7011e013472a800b015e026c109802b018d002e270854b09be0d62003c003000200140288007009e03b401a8bb7013a025c2118369075623c401580c2800f001402080330156120c4e880aa800b001403186690d8219ac32e849b000e01ac0a5814f000201fc1f69257056e44d404a809f225e0362003c0630cd21b04335849b000215f432282b7226a00ec01392cb001e053408a8bdd01fd001609e80630cd21b0424d81710006267c2d9804f0d9a0552000c0070002017c0028129000648ec40d813901ae03f46ec806f02a20052003c003000a1b34006800b002a001c0028003077200d414e807f027601c409e815b23350036003800b002a009400180050772116400686cd053a02f433586690d82457401d804f25960232006c00b002a001c0028003077200d414e804102ba03aa005c003000a0ee42b1808500b200040144007800a00d4090800307721b3414e81330262007c08f40058002001402f8007002a376400140078002001403781290006009491d813901fa16540394005800a000c91d8dd9005600540038127056e0482003c0bd004a4e4c33580af014e) (q (ReplayFast.packedGroup 1 0x466c33592cb01f9001e0008005005e00540038053007a002404080050002000c00a80072496006c004400787de0002002c0010006001400a80850039) (ReplayFast.packedGroup 0 0x83ef000e000c002806f00be48ec09c8073004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37966 : (runProg 6 (evenMask 217) (s37966,get4 s37966 0) p37966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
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
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h22 h36 h38 h44 h68 h71 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u113 := (R u116 (R u114 (R u98 Z2570 98) 114) 116)
  have u118 := (R u116 (R u114 (R u98 Z2579 98) 114) 116)
  have u122 := (R u116 (R u114 (R u98 Z2581 98) 114) 116)
  have u82 := (R u116 (R u114 (R u98 Z2583 98) 114) 116)
  have good : Claims4 f s37966 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4318 u22 22),Z7807,(R u1 Z3 1)⟩,⟨Z1151,Z5596,Z1151,Z1151⟩,⟨(R Z2217 u108 108),(R Z6662 u118 118),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3266,Z7285,Z3266,Z3266⟩⟩,⟨⟨(R u68 Z390 68),(R Z4783 u8 8),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u91 Z1389 91),Z6084,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2435,(R Z6951 u82 82),Z2435,Z2435⟩,⟨Z3415,(R (R Z7398 u82 82) u85 85),Z3415,Z3415⟩⟩,⟨⟨(R Z640 u14 14),(R Z4963 u22 22),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1551,Z6285,Z1551,Z1551⟩,⟨(R (R (R Z2779 u22 22) u38 38) u50 50),(R Z7060 u71 71),(R (R (R Z2779 u22 22) u38 38) u50 50),(R (R (R Z2779 u22 22) u38 38) u50 50)⟩,⟨Z3654,(R Z7511 u82 82),Z3654,Z3654⟩⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z5231,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52),Z6475,(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52),(R (R u36 (R (R Z1841 u4 4) u34 34) 36) u52 52)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7166 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z3899,Z7638,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4526,(R Z7852 u118 118),(R u65 Z29 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5735,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2276,(R Z6885 u71 71),Z2276,Z2276⟩,⟨Z3290,(R Z7312 u82 82),Z3290,Z3290⟩⟩,⟨⟨(R u65 Z437 65),(R Z4819 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1423 91),(R Z6124 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2451,Z6974,Z2451,Z2451⟩,⟨Z3473,(R Z7421 u85 85),Z3473,Z3473⟩⟩,⟨⟨Z706,(R Z5061 u14 14),Z706,Z706⟩,⟨(R u91 Z1591 91),Z6328,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2837,(R (R Z7083 u71 71) u82 82),Z2837,Z2837⟩,⟨Z3743,(R (R Z7543 u82 82) u118 118),Z3743,Z3743⟩⟩,⟨⟨Z818,(R Z5420 u22 22),Z818,Z818⟩,⟨Z1958,Z6500,Z1958,Z1958⟩,⟨(R u121 Z3137 121),Z7196,(R u121 Z3137 121),(R u121 Z3137 121)⟩,⟨(R Z4038 u8 8),(R Z7675 u118 118),(R Z4038 u8 8),(R Z4038 u8 8)⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4711,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1250,Z5847,Z1250,Z1250⟩,⟨Z2332,Z6905,Z2332,Z2332⟩,⟨Z3307,Z7337,Z3307,Z3307⟩⟩,⟨⟨(R u106 Z501 106),(R Z4856 u8 8),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1483,(R Z6162 u71 71),Z1483,Z1483⟩,⟨(R Z2483 u108 108),(R Z7006 u118 118),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3524,Z7443,Z3524,Z3524⟩⟩,⟨⟨Z723,(R Z5104 u14 14),Z723,Z723⟩,⟨Z1631,(R Z6378 u82 82),Z1631,Z1631⟩,⟨Z2863,(R Z7107 u71 71),Z2863,Z2863⟩,⟨Z3816,(R (R Z7575 u85 85) u118 118),Z3816,Z3816⟩⟩,⟨⟨(R (R Z905 u22 22) u50 50),(R Z5457 u22 22),(R (R Z905 u22 22) u50 50),(R (R Z905 u22 22) u50 50)⟩,⟨(R u101 Z1998 101),Z6532,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z3187,(R Z7225 u85 85),Z3187,Z3187⟩,⟨Z4118,Z7707,Z4118,Z4118⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z4754 u8 8) u14 14),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1345,(R Z6048 u82 82),Z1345,Z1345⟩,⟨Z2398,(R Z6929 u118 118),Z2398,Z2398⟩,⟨Z3341,Z7369,Z3341,Z3341⟩⟩,⟨⟨Z565,(R Z4907 u14 14),Z565,Z565⟩,⟨Z1528,Z6226,Z1528,Z1528⟩,⟨(R u116 (R u114 Z2688 114) 116),(R Z7035 u118 118),(R u116 (R u114 Z2688 114) 116),(R u116 (R u114 Z2688 114) 116)⟩,⟨Z3593,Z7481,Z3593,Z3593⟩⟩,⟨⟨Z760,(R Z5175 u14 14),Z760,Z760⟩,⟨Z1655,(R Z6442 u85 85),Z1655,Z1655⟩,⟨(R u116 Z2904 116),(R Z7139 u71 71),(R u116 Z2904 116),(R u116 Z2904 116)⟩,⟨Z3861,(R Z7607 u85 85),Z3861,Z3861⟩⟩,⟨⟨(R u116 (R u68 Z1025 68) 116),(R Z5507 u22 22),(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R u121 (R u106 Z2093 106) 121),Z6600,(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩,⟨Z3240,Z7257,Z3240,Z3240⟩,⟨(R Z4186 u14 14),(R Z7773 u118 118),(R Z4186 u14 14),(R Z4186 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4354 u22 22),(R Z7815 u118 118),(R u1 Z8 1)⟩,⟨Z1160,Z5628,Z1160,Z1160⟩,⟨Z2222,(R Z6678 u118 118),Z2222,Z2222⟩,⟨Z3270,(R Z7293 u82 82),Z3270,Z3270⟩⟩,⟨⟨Z394,(R (R Z4799 u8 8) u22 22),Z394,Z394⟩,⟨(R u91 Z1393 91),Z6094,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2439,(R Z6958 u82 82),Z2439,Z2439⟩,⟨Z3434,(R Z7403 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z666,Z5005,Z666,Z666⟩,⟨(R u27 Z1558 27),(R Z6296 u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2811,(R Z7067 u71 71),Z2811,Z2811⟩,⟨Z3666,(R Z7517 u82 82),Z3666,Z3666⟩⟩,⟨⟨Z805,Z5264,Z805,Z805⟩,⟨(R u37 Z1881 37),(R Z6483 u118 118),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z3052,Z7173,Z3052,Z3052⟩,⟨(R (R Z3978 u8 8) u14 14),Z7652,(R (R Z3978 u8 8) u14 14),(R (R Z3978 u8 8) u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4550,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1210,Z5748,Z1210,Z1210⟩,⟨(R u37 Z2285 37),(R Z6889 u71 71),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3294,(R Z7319 u82 82),Z3294,Z3294⟩⟩,⟨⟨Z455,(R Z4824 u8 8),Z455,Z455⟩,⟨(R u91 Z1427 91),(R Z6136 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,Z6980,Z2455,Z2455⟩,⟨Z3491,Z7426,Z3491,Z3491⟩⟩,⟨⟨Z710,(R (R Z5073 u14 14) u22 22),Z710,Z710⟩,⟨(R u91 Z1598 91),(R Z6338 u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2845,(R (R Z7090 u71 71) u82 82),Z2845,Z2845⟩,⟨Z3749,(R (R Z7554 u82 82) u118 118),Z3749,Z3749⟩⟩,⟨⟨Z822,(R Z5428 u22 22),Z822,Z822⟩,⟨(R u37 Z1962 37),Z6504,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z3144 121),(R Z7203 u82 82),(R u121 Z3144 121),(R u121 Z3144 121)⟩,⟨(R Z4050 u14 14),Z7680,(R Z4050 u14 14),(R Z4050 u14 14)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u100 100),Z4730,(R (R u68 (R Z190 u66 66) 68) u100 100),(R (R u68 (R Z190 u66 66) 68) u100 100)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5851,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R (R Z2354 u14 14) u38 38) u42 42),Z6912,(R (R (R Z2354 u14 14) u38 38) u42 42),(R (R (R Z2354 u14 14) u38 38) u42 42)⟩,⟨Z3311,Z7342,Z3311,Z3311⟩⟩,⟨⟨(R u27 Z522 27),(R Z4879 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1496,Z6170,Z1496,Z1496⟩,⟨(R Z2487 u108 108),Z7011,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3548,(R Z7458 u118 118),Z3548,Z3548⟩⟩,⟨⟨Z729,(R Z5116 u14 14),Z729,Z729⟩,⟨Z1641,(R Z6393 u82 82),Z1641,Z1641⟩,⟨Z2873,(R Z7113 u71 71),Z2873,Z2873⟩,⟨Z3823,(R Z7580 u85 85),Z3823,Z3823⟩⟩,⟨⟨Z936,(R Z5463 u22 22),Z936,Z936⟩,⟨(R (R Z2035 u8 8) u38 38),Z6580,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R (R Z3205 u118 118) u122 122),Z7230,(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩,⟨(R Z4134 u14 14),Z7718,(R Z4134 u14 14),(R Z4134 u14 14)⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4760 u8 8) u14 14),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1358 u82 82) u122 122),Z6056,(R (R Z1358 u82 82) u122 122),(R (R Z1358 u82 82) u122 122)⟩,⟨Z2406,(R Z6933 u85 85),Z2406,Z2406⟩,⟨Z3376,Z7375,Z3376,Z3376⟩⟩,⟨⟨(R Z586 u4 4),(R Z4914 u14 14),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1534,(R Z6242 u85 85),Z1534,Z1534⟩,⟨(R u37 Z2703 37),(R Z7041 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3599,(R (R Z7492 u82 82) u85 85),Z3599,Z3599⟩⟩,⟨⟨(R Z772 u71 71),(R Z5188 u14 14),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6450,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2935 121),(R Z7144 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3873,(R Z7618 u85 85),Z3873,Z3873⟩⟩,⟨⟨Z1057,Z5530,Z1057,Z1057⟩,⟨(R u106 (R u98 Z2148 98) 106),Z6608,(R u106 (R u98 Z2148 98) 106),(R u106 (R u98 Z2148 98) 106)⟩,⟨Z3247,Z7263,Z3247,Z3247⟩,⟨Z4199,(R Z7784 u118 118),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4374,Z7835,(R u1 Z15 1)⟩,⟨Z1164,Z5636,Z1164,Z1164⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6684,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨Z3275,Z7298,Z3275,Z3275⟩⟩,⟨⟨(R u68 Z398 68),(R (R Z4806 u8 8) u22 22),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u27 Z1398 27),(R Z6102 u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2443,(R Z6963 u85 85),Z2443,Z2443⟩,⟨Z3446,(R Z7409 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z698,Z5033,Z698,Z698⟩,⟨(R u27 Z1565 27),Z6304,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2824,(R Z7071 u71 71),Z2824,Z2824⟩,⟨Z3690,(R Z7531 u82 82),Z3690,Z3690⟩⟩,⟨⟨Z809,Z5291,Z809,Z809⟩,⟨(R (R u37 Z1888 37) u38 38),Z6487,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z3101 u108 108) u122 122),Z7182,(R (R Z3101 u108 108) u122 122),(R (R Z3101 u108 108) u122 122)⟩,⟨(R (R Z3990 u8 8) u22 22),Z7658,(R (R Z3990 u8 8) u22 22),(R (R Z3990 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4638,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5752,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z2310 101),(R Z6895 u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3298,(R Z7326 u85 85),Z3298,Z3298⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),(R Z4830 u8 8),(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1447,(R Z6140 u71 71),Z1447,Z1447⟩,⟨Z2469,Z6986,Z2469,Z2469⟩,⟨Z3508,Z7432,Z3508,Z3508⟩⟩,⟨⟨Z714,(R Z5084 u14 14),Z714,Z714⟩,⟨Z1618,Z6343,Z1618,Z1618⟩,⟨Z2854,(R (R Z7096 u71 71) u85 85),Z2854,Z2854⟩,⟨Z3755,(R (R Z7564 u82 82) u118 118),Z3755,Z3755⟩⟩,⟨⟨Z827,(R Z5435 u22 22),Z827,Z827⟩,⟨(R u37 Z1972 37),Z6516,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z3166,(R Z7209 u82 82),Z3166,Z3166⟩,⟨Z4074,Z7687,Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4743 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5871,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u106 Z2368 106),Z6917,(R u106 Z2368 106),(R u106 Z2368 106)⟩,⟨Z3315,(R Z7350 u118 118),Z3315,Z3315⟩⟩,⟨⟨(R u91 Z546 91),(R Z4886 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1501,Z6186,Z1501,Z1501⟩,⟨(R u116 Z2630 116),Z7022,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3564,Z7463,Z3564,Z3564⟩⟩,⟨⟨Z735,(R Z5141 u14 14),Z735,Z735⟩,⟨Z1647,(R Z6406 u85 85),Z1647,Z1647⟩,⟨(R u116 Z2890 116),(R Z7119 u71 71),(R u116 Z2890 116),(R u116 Z2890 116)⟩,⟨Z3833,(R Z7587 u85 85),Z3833,Z3833⟩⟩,⟨⟨(R u91 Z967 91),(R Z5487 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2057,(R Z6589 u118 118),Z2057,Z2057⟩,⟨Z3211,Z7236,Z3211,Z3211⟩,⟨(R Z4162 u14 14),(R Z7724 u118 118),(R Z4162 u14 14),(R Z4162 u14 14)⟩⟩⟩,⟨⟨⟨Z317,(R Z4770 u8 8),Z317,Z317⟩,⟨(R u91 Z1380 91),Z6067,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2418,Z6940,Z2418,Z2418⟩,⟨Z3384,Z7386,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z605 68),Z4930,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1541,Z6258,Z1541,Z1541⟩,⟨(R u37 Z2716 37),(R Z7048 u71 71),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3604,(R (R Z7499 u82 82) u85 85),Z3604,Z3604⟩⟩,⟨⟨Z777,Z5204,Z777,Z777⟩,⟨(R u36 Z1773 36),Z6461,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2944 121),(R Z7150 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3880,(R (R Z7624 u85 85) u118 118),Z3880,Z3880⟩⟩,⟨⟨(R Z1067 u22 22),Z5562,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z6620 u118 118),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R u106 Z2166 106) u108 108) u122 122)⟩,⟨Z3257,(R Z7269 u118 118),Z3257,Z3257⟩,⟨Z4226,Z7789,Z4226,Z4226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4442,Z7842,(R u65 Z24 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5725,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6706 u118 118),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨Z3280,(R Z7304 u118 118),Z3280,Z3280⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4812 u8 8) u22 22),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1402 27),(R (R Z6114 u71 71) u82 82),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2447 44),(R Z6969 u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3469,(R Z7415 u85 85),Z3469,Z3469⟩⟩,⟨⟨Z702,Z5051,Z702,Z702⟩,⟨(R u91 Z1584 91),Z6318,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2831,(R Z7077 u71 71),Z2831,Z2831⟩,⟨Z3697,(R Z7537 u82 82),Z3697,Z3697⟩⟩,⟨⟨Z814,(R Z5320 u22 22),Z814,Z814⟩,⟨(R u101 Z1901 101),Z6491,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z3117 57),(R Z7189 u85 85),(R u57 Z3117 57),(R u57 Z3117 57)⟩,⟨(R Z4006 u8 8),(R Z7664 u118 118),(R Z4006 u8 8),(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4662,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1242,Z5822,Z1242,Z1242⟩,⟨(R u101 Z2317 101),(R Z6900 u71 71),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3303,(R Z7331 u85 85),Z3303,Z3303⟩⟩,⟨⟨(R u106 Z489 106),(R Z4838 u8 8),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1469,(R Z6152 u71 71),Z1469,Z1469⟩,⟨Z2476,Z6991,Z2476,Z2476⟩,⟨Z3517,Z7438,Z3517,Z3517⟩⟩,⟨⟨Z718,(R (R Z5091 u14 14) u22 22),Z718,Z718⟩,⟨Z1625,(R Z6366 u82 82),Z1625,Z1625⟩,⟨Z2858,(R (R Z7102 u71 71) u85 85),Z2858,Z2858⟩,⟨Z3810,(R Z7569 u85 85),Z3810,Z3810⟩⟩,⟨⟨(R u1 Z836 1),(R Z5443 u22 22),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z1986 101),Z6526,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z3175,(R Z7219 u85 85),Z3175,Z3175⟩,⟨Z4106,(R Z7702 u118 118),Z4106,Z4106⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4750 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1321,Z6034,Z1321,Z1321⟩,⟨Z2382,Z6923,Z2382,Z2382⟩,⟨Z3321,Z7364,Z3321,Z3321⟩⟩,⟨⟨(R u91 Z555 91),(R Z4899 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1521 u14 14) u22 22),Z6210,(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R u116 (R u114 Z2677 114) 116),(R Z7028 u118 118),(R u116 (R u114 Z2677 114) 116),(R u116 (R u114 Z2677 114) 116)⟩,⟨Z3574,Z7474,Z3574,Z3574⟩⟩,⟨⟨Z751,(R Z5165 u14 14),Z751,Z751⟩,⟨Z1651,(R Z6420 u85 85),Z1651,Z1651⟩,⟨Z2894,(R (R Z7125 u71 71) u118 118),Z2894,Z2894⟩,⟨Z3854,(R (R Z7602 u85 85) u118 118),Z3854,Z3854⟩⟩,⟨⟨(R u91 Z980 91),(R Z5493 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2061 u102 102),Z6594,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨Z3234,Z7243,Z3234,Z3234⟩,⟨(R Z4178 u14 14),(R Z7731 u118 118),(R Z4178 u14 14),(R Z4178 u14 14)⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z4776 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1384 91),Z6078,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2431,Z6945,Z2431,Z2431⟩,⟨Z3390,Z7391,Z3390,Z3390⟩⟩,⟨⟨Z630,(R Z4955 u22 22),Z630,Z630⟩,⟨Z1547,Z6264,Z1547,Z1547⟩,⟨Z2755,(R Z7053 u71 71),Z2755,Z2755⟩,⟨Z3620,(R Z7506 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z796,(R Z5219 u22 22),Z796,Z796⟩,⟨(R (R Z1814 u97 97) u100 100),Z6470,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u57 Z2953 57),(R Z7161 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨Z3886,(R Z7632 u85 85),Z3886,Z3886⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5571,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u44 Z2177 44),Z6626,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z3262,(R Z7280 u118 118),Z3262,Z3262⟩,⟨Z4250,Z7796,Z4250,Z4250⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4326 u22 22),(R Z7809 u118 118),(R u1 Z5 1)⟩,⟨Z1152,Z5601,Z1152,Z1152⟩,⟨(R Z2219 u108 108),Z6665,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3267,(R Z7290 u118 118),Z3267,Z3267⟩⟩,⟨⟨(R u68 Z391 68),(R Z4785 u8 8),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u91 Z1390 91),(R Z6090 u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2436 44),(R Z6954 u82 82),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3417,(R Z7399 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z642 u14 14),(R Z4964 u22 22),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1552,Z6286,Z1552,Z1552⟩,⟨Z2806,(R Z7063 u71 71),Z2806,Z2806⟩,⟨Z3658,(R Z7513 u82 82),Z3658,Z3658⟩⟩,⟨⟨(R Z802 u8 8),Z5235,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u37 Z1878 37),Z6476,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7170 u71 71) u118 118),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R Z3903 u14 14),(R Z7640 u118 118),(R Z3903 u14 14),(R Z3903 u14 14)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4538,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1201,Z5736,Z1201,Z1201⟩,⟨(R u37 Z2278 37),(R Z6886 u71 71),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3291,(R Z7314 u82 82),Z3291,Z3291⟩⟩,⟨⟨(R u65 Z443 65),(R Z4821 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1424 91),(R Z6133 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2452 44),Z6976,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3475,(R Z7422 u85 85),Z3475,Z3475⟩⟩,⟨⟨Z707,(R Z5062 u14 14),Z707,Z707⟩,⟨(R u91 Z1592 91),Z6329,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2839,(R (R Z7086 u71 71) u82 82),Z2839,Z2839⟩,⟨Z3745,(R Z7544 u82 82),Z3745,Z3745⟩⟩,⟨⟨Z819,(R Z5423 u22 22),Z819,Z819⟩,⟨(R u37 Z1959 37),Z6501,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z3138 121),(R Z7199 u118 118),(R u121 Z3138 121),(R u121 Z3138 121)⟩,⟨(R Z4042 u8 8),Z7676,(R Z4042 u8 8),(R Z4042 u8 8)⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z4718,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1252,Z5848,Z1252,Z1252⟩,⟨(R (R Z2350 u38 38) u42 42),Z6908,(R (R Z2350 u38 38) u42 42),(R (R Z2350 u38 38) u42 42)⟩,⟨Z3308,Z7338,Z3308,Z3308⟩⟩,⟨⟨(R Z506 u66 66),(R Z4857 u8 8),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1489,(R Z6163 u71 71),Z1489,Z1489⟩,⟨(R Z2484 u108 108),Z7007,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3525,Z7453,Z3525,Z3525⟩⟩,⟨⟨Z724,(R Z5108 u14 14),Z724,Z724⟩,⟨Z1634,(R Z6382 u82 82),Z1634,Z1634⟩,⟨Z2867,(R Z7109 u71 71),Z2867,Z2867⟩,⟨Z3817,(R Z7576 u85 85),Z3817,Z3817⟩⟩,⟨⟨(R (R Z906 u22 22) u50 50),(R Z5460 u22 22),(R (R Z906 u22 22) u50 50),(R (R Z906 u22 22) u50 50)⟩,⟨(R Z2009 u71 71),Z6570,(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨Z3188,(R Z7226 u85 85),Z3188,Z3188⟩,⟨(R Z4122 u14 14),(R Z7709 u118 118),(R Z4122 u14 14),(R Z4122 u14 14)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R Z4755 u8 8) u14 14),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨(R Z1354 u82 82),(R Z6050 u85 85),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨Z2401,Z6930,Z2401,Z2401⟩,⟨Z3372,Z7371,Z3372,Z3372⟩⟩,⟨⟨(R u44 Z572 44),(R Z4908 u14 14),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1529,Z6234,Z1529,Z1529⟩,⟨(R u116 Z2691 116),Z7036,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3595,Z7482,Z3595,Z3595⟩⟩,⟨⟨Z763,(R Z5176 u14 14),Z763,Z763⟩,⟨Z1656,(R Z6443 u85 85),Z1656,Z1656⟩,⟨Z2905,(R Z7140 u71 71),Z2905,Z2905⟩,⟨Z3863,(R (R Z7609 u85 85) u118 118),Z3863,Z3863⟩⟩,⟨⟨(R u116 Z1033 116),(R Z5508 u22 22),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u121 (R u106 Z2096 106) 121),Z6605,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩,⟨Z3241,Z7259,Z3241,Z3241⟩,⟨Z4190,Z7774,Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4355 u22 22),(R Z7816 u118 118),(R u1 Z9 1)⟩,⟨Z1161,Z5629,Z1161,Z1161⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6680 u118 118),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨Z3271,(R Z7294 u85 85),Z3271,Z3271⟩⟩,⟨⟨Z395,(R (R Z4800 u8 8) u22 22),Z395,Z395⟩,⟨(R u27 Z1395 27),Z6095,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2440 44),(R Z6959 u85 85),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3441,(R Z7405 u82 82),Z3441,Z3441⟩⟩,⟨⟨Z668,Z5011,Z668,Z668⟩,⟨(R u27 Z1559 27),(R Z6297 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2815,(R (R Z7068 u71 71) u82 82),Z2815,Z2815⟩,⟨Z3668,(R (R Z7519 u82 82) u118 118),Z3668,Z3668⟩⟩,⟨⟨Z806,Z5285,Z806,Z806⟩,⟨(R u37 Z1882 37),(R Z6484 u118 118),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u44 Z3064 44),(R Z7175 u85 85),(R u44 Z3064 44),(R u44 Z3064 44)⟩,⟨(R Z3982 u8 8),Z7654,(R Z3982 u8 8),(R Z3982 u8 8)⟩⟩⟩,⟨⟨⟨Z88,Z4622,Z88,Z88⟩,⟨Z1219,Z5749,Z1219,Z1219⟩,⟨(R u37 Z2291 37),(R Z6890 u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3295,(R Z7320 u85 85),Z3295,Z3295⟩⟩,⟨⟨Z459,(R Z4825 u8 8),Z459,Z459⟩,⟨(R u91 Z1428 91),(R Z6137 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2463,Z6981,Z2463,Z2463⟩,⟨Z3493,Z7428,Z3493,Z3493⟩⟩,⟨⟨Z711,(R Z5074 u14 14),Z711,Z711⟩,⟨Z1603,(R Z6340 u118 118),Z1603,Z1603⟩,⟨Z2850,(R (R (R Z7092 u71 71) u82 82) u118 118),Z2850,Z2850⟩,⟨Z3750,(R Z7555 u82 82),Z3750,Z3750⟩⟩,⟨⟨Z823,(R Z5430 u22 22),Z823,Z823⟩,⟨(R u37 Z1969 37),Z6510,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z3149 121),(R Z7204 u82 82),(R u121 Z3149 121),(R u121 Z3149 121)⟩,⟨Z4054,Z7681,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R Z4733 u8 8) u14 14),(R (R u68 (R Z191 u66 66) 68) u100 100),(R (R u68 (R Z191 u66 66) 68) u100 100)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5852,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R (R Z2355 u14 14) u38 38) u42 42),(R Z6914 u118 118),(R (R (R Z2355 u14 14) u38 38) u42 42),(R (R (R Z2355 u14 14) u38 38) u42 42)⟩,⟨Z3312,Z7344,Z3312,Z3312⟩⟩,⟨⟨(R u27 Z524 27),(R Z4880 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1498 u85 85),Z6174,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2594,(R Z7013 u118 118),Z2594,Z2594⟩,⟨Z3550,Z7459,Z3550,Z3550⟩⟩,⟨⟨Z731,(R Z5125 u14 14),Z731,Z731⟩,⟨Z1642,(R Z6394 u82 82),Z1642,Z1642⟩,⟨Z2874,(R (R Z7115 u71 71) u118 118),Z2874,Z2874⟩,⟨Z3824,(R Z7583 u85 85),Z3824,Z3824⟩⟩,⟨⟨(R u27 Z941 27),(R Z5481 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2045,Z6582,Z2045,Z2045⟩,⟨(R (R Z3206 u118 118) u122 122),Z7232,(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩,⟨(R Z4142 u14 14),(R Z7720 u118 118),(R Z4142 u14 14),(R Z4142 u14 14)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z4761 u8 8) u14 14),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u27 Z1377 27),Z6058,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2414,Z6934,Z2414,Z2414⟩,⟨Z3378,Z7376,Z3378,Z3378⟩⟩,⟨⟨(R u68 Z593 68),(R Z4917 u14 14),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1535,Z6246,Z1535,Z1535⟩,⟨(R u37 Z2706 37),(R Z7044 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3601,(R (R Z7493 u82 82) u85 85),Z3601,Z3601⟩⟩,⟨⟨(R Z774 u71 71),(R Z5191 u14 14),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6452,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2937 121),(R Z7146 u71 71),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3874,(R (R Z7620 u85 85) u118 118),Z3874,Z3874⟩⟩,⟨⟨(R Z1063 u22 22),Z5538,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u106 Z2150 106),Z6610,(R u106 Z2150 106),(R u106 Z2150 106)⟩,⟨Z3251,Z7264,Z3251,Z3251⟩,⟨Z4206,Z7785,Z4206,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4394,Z7836,(R u1 Z16 1)⟩,⟨Z1167,Z5647,Z1167,Z1167⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6701 u118 118),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨Z3276,Z7299,Z3276,Z3276⟩⟩,⟨⟨Z399,(R (R Z4809 u8 8) u22 22),Z399,Z399⟩,⟨(R u27 Z1399 27),(R Z6104 u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2444,(R Z6965 u85 85),Z2444,Z2444⟩,⟨Z3447,(R Z7410 u82 82),Z3447,Z3447⟩⟩,⟨⟨Z699,Z5035,Z699,Z699⟩,⟨(R u27 Z1566 27),Z6313,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2827,(R Z7073 u71 71),Z2827,Z2827⟩,⟨Z3692,(R Z7533 u82 82),Z3692,Z3692⟩⟩,⟨⟨Z810,Z5294,Z810,Z810⟩,⟨(R u101 Z1895 101),Z6488,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z3105,(R Z7185 u118 118),Z3105,Z3105⟩,⟨(R Z3994 u8 8),Z7659,(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4654,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1231,Z5819,Z1231,Z1231⟩,⟨(R u101 Z2311 101),(R Z6896 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3299,(R Z7327 u85 85),Z3299,Z3299⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),(R Z4831 u8 8),(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1455,(R Z6146 u71 71),Z1455,Z1455⟩,⟨Z2470,Z6987,Z2470,Z2470⟩,⟨Z3509,Z7433,Z3509,Z3509⟩⟩,⟨⟨Z715,(R (R Z5088 u14 14) u22 22),Z715,Z715⟩,⟨Z1620,(R (R Z6350 u82 82) u85 85),Z1620,Z1620⟩,⟨Z2855,(R (R Z7098 u71 71) u85 85),Z2855,Z2855⟩,⟨Z3756,(R (R Z7565 u82 82) u118 118),Z3756,Z3756⟩⟩,⟨⟨Z828,(R Z5436 u22 22),Z828,Z828⟩,⟨(R u37 Z1973 37),(R Z6522 u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z3172,(R (R Z7212 u82 82) u118 118),Z3172,Z3172⟩,⟨Z4078,Z7697,Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4744 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5872,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2371,(R Z6918 u82 82),Z2371,Z2371⟩,⟨Z3316,Z7351,Z3316,Z3316⟩⟩,⟨⟨(R u91 Z548 91),(R Z4887 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1504,Z6190,Z1504,Z1504⟩,⟨(R Z2646 u113 113),(R Z7024 u118 118),(R Z2646 u113 113),(R Z2646 u113 113)⟩,⟨Z3566,(R Z7465 u118 118),Z3566,Z3566⟩⟩,⟨⟨Z738,(R Z5144 u14 14),Z738,Z738⟩,⟨Z1648,(R Z6414 u85 85),Z1648,Z1648⟩,⟨(R u116 Z2891 116),(R Z7120 u71 71),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3835,(R Z7597 u85 85),Z3835,Z3835⟩⟩,⟨⟨(R u91 Z970 91),(R Z5489 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z2058 u100 100) u102 102),(R Z6590 u118 118),(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨Z3219,Z7237,Z3219,Z3219⟩,⟨(R Z4163 u14 14),Z7725,(R Z4163 u14 14),(R Z4163 u14 14)⟩⟩⟩,⟨⟨⟨Z318,(R Z4771 u8 8),Z318,Z318⟩,⟨(R u91 Z1381 91),Z6068,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2427,Z6941,Z2427,Z2427⟩,⟨Z3385,Z7387,Z3385,Z3385⟩⟩,⟨⟨(R u68 Z608 68),(R Z4937 u22 22),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1542,Z6261,Z1542,Z1542⟩,⟨(R u37 Z2720 37),(R (R Z7050 u71 71) u118 118),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3613,(R Z7501 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z783,(R Z5208 u22 22),Z783,Z783⟩,⟨Z1791,Z6462,Z1791,Z1791⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z7151 u71 71),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨Z3881,(R Z7625 u85 85),Z3881,Z3881⟩⟩,⟨⟨Z1135,Z5568,Z1135,Z1135⟩,⟨Z2170,Z6621,Z2170,Z2170⟩,⟨Z3258,Z7270,Z3258,Z3258⟩,⟨Z4238,Z7790,Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4470,(R Z7846 u118 118),(R u65 Z25 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5729,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 Z2242 44),(R Z6708 u118 118),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3282,Z7305,Z3282,Z3282⟩⟩,⟨⟨(R u1 Z411 1),(R Z4814 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1404 27),(R (R Z6118 u71 71) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2448 44),(R Z6970 u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3470,(R Z7417 u85 85),Z3470,Z3470⟩⟩,⟨⟨Z703,(R Z5057 u14 14),Z703,Z703⟩,⟨(R u91 Z1585 91),Z6320,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2832,(R (R Z7079 u71 71) u118 118),Z2832,Z2832⟩,⟨Z3725,(R Z7538 u82 82),Z3725,Z3725⟩⟩,⟨⟨Z815,Z5365,Z815,Z815⟩,⟨(R u101 Z1902 101),Z6492,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z3118 57),Z7190,(R u57 Z3118 57),(R u57 Z3118 57)⟩,⟨(R Z4018 u8 8),Z7665,(R Z4018 u8 8),(R Z4018 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1243,Z5832,Z1243,Z1243⟩,⟨(R u101 Z2320 101),Z6901,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3304,Z7332,Z3304,Z3304⟩⟩,⟨⟨(R u106 Z495 106),(R Z4842 u8 8),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1470,(R (R Z6158 u71 71) u118 118),Z1470,Z1470⟩,⟨Z2477,Z7001,Z2477,Z2477⟩,⟨Z3519,Z7439,Z3519,Z3519⟩⟩,⟨⟨Z719,(R (R Z5095 u14 14) u22 22),Z719,Z719⟩,⟨Z1626,(R Z6368 u82 82),Z1626,Z1626⟩,⟨Z2859,(R (R (R Z7104 u71 71) u85 85) u118 118),Z2859,Z2859⟩,⟨Z3811,(R Z7570 u85 85),Z3811,Z3811⟩⟩,⟨⟨(R u1 Z842 1),(R Z5450 u22 22),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 Z1987 101),Z6529,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z3178,(R Z7221 u85 85),Z3178,Z3178⟩,⟨Z4107,Z7703,Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4751 u8 8) u14 14),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1324,Z6038,Z1324,Z1324⟩,⟨Z2388,Z6924,Z2388,Z2388⟩,⟨Z3325,Z7365,Z3325,Z3325⟩⟩,⟨⟨(R u91 Z557 91),(R Z4900 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1524 u14 14) u22 22),(R Z6222 u118 118),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R u116 Z2680 116),Z7029,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3575,(R Z7476 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z753,(R Z5168 u14 14),Z753,Z753⟩,⟨Z1652,(R Z6426 u85 85),Z1652,Z1652⟩,⟨Z2895,(R Z7126 u71 71),Z2895,Z2895⟩,⟨Z3858,(R Z7603 u85 85),Z3858,Z3858⟩⟩,⟨⟨Z989,(R Z5503 u22 22),Z989,Z989⟩,⟨(R (R Z2063 u100 100) u102 102),Z6596,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨Z3236,(R Z7245 u118 118),Z3236,Z3236⟩,⟨(R Z4181 u14 14),Z7732,(R Z4181 u14 14),(R Z4181 u14 14)⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4777 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1385 91),Z6080,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2432,(R Z6947 u82 82),Z2432,Z2432⟩,⟨Z3403,(R Z7395 u118 118),Z3403,Z3403⟩⟩,⟨⟨Z631,(R Z4958 u22 22),Z631,Z631⟩,⟨Z1548,Z6270,Z1548,Z1548⟩,⟨(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R Z7055 u71 71) u85 85),(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R (R Z2776 u22 22) u38 38) u50 50)⟩,⟨Z3642,(R Z7507 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z5221 u22 22),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6472,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7162 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,⟨Z3888,Z7634,Z3888,Z3888⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z5581,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2207,Z6628,Z2207,Z2207⟩,⟨Z3263,Z7281,Z3263,Z3263⟩,⟨(R Z4254 u22 22),Z7803,(R Z4254 u22 22),(R Z4254 u22 22)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4342 u22 22),Z7810,(R u1 Z6 1)⟩,⟨Z1156,Z5606,Z1156,Z1156⟩,⟨(R Z2220 u108 108),Z6666,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3268,(R Z7291 u118 118),Z3268,Z3268⟩⟩,⟨⟨(R u68 Z392 68),(R Z4788 u8 8),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u91 Z1391 91),(R Z6092 u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2437,(R (R Z6956 u82 82) u118 118),Z2437,Z2437⟩,⟨Z3418,(R Z7400 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R Z643 u14 14),(R Z4965 u22 22),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1553,Z6290,Z1553,Z1553⟩,⟨Z2808,(R (R Z7065 u71 71) u118 118),Z2808,Z2808⟩,⟨Z3661,(R Z7514 u82 82),Z3661,Z3661⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z5239,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u37 Z1879 37),(R Z6481 u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7171 u71 71) u118 118),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z3931,Z7641,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4542,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1206,Z5737,Z1206,Z1206⟩,⟨(R u37 Z2281 37),(R (R Z6887 u71 71) u82 82),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3292,(R (R Z7317 u82 82) u118 118),Z3292,Z3292⟩⟩,⟨⟨(R u65 Z447 65),(R Z4822 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1425 91),(R Z6134 u71 71),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2453 44),Z6977,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3488,Z7423,Z3488,Z3488⟩⟩,⟨⟨Z708,(R Z5066 u14 14),Z708,Z708⟩,⟨(R u91 Z1596 91),Z6330,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2840,(R (R Z7087 u71 71) u82 82),Z2840,Z2840⟩,⟨Z3746,(R Z7545 u82 82),Z3746,Z3746⟩⟩,⟨⟨Z820,(R Z5424 u22 22),Z820,Z820⟩,⟨(R u37 Z1960 37),Z6502,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z3142 121),Z7200,(R u121 Z3142 121),(R u121 Z3142 121)⟩,⟨(R Z4043 u8 8),Z7677,(R Z4043 u8 8),(R Z4043 u8 8)⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z4722,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨Z1253,Z5849,Z1253,Z1253⟩,⟨(R (R (R Z2351 u14 14) u38 38) u42 42),Z6909,(R (R (R Z2351 u14 14) u38 38) u42 42),(R (R (R Z2351 u14 14) u38 38) u42 42)⟩,⟨Z3309,(R Z7340 u118 118),Z3309,Z3309⟩⟩,⟨⟨Z512,(R Z4858 u8 8),Z512,Z512⟩,⟨(R Z1494 u85 85),(R Z6164 u71 71),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2485,Z7008,Z2485,Z2485⟩,⟨Z3545,Z7455,Z3545,Z3545⟩⟩,⟨⟨Z726,(R Z5111 u14 14),Z726,Z726⟩,⟨Z1635,(R (R Z6390 u82 82) u118 118),Z1635,Z1635⟩,⟨Z2868,(R Z7110 u71 71),Z2868,Z2868⟩,⟨Z3818,(R Z7577 u85 85),Z3818,Z3818⟩⟩,⟨⟨(R (R Z908 u22 22) u50 50),(R Z5461 u22 22),(R (R Z908 u22 22) u50 50),(R (R Z908 u22 22) u50 50)⟩,⟨Z2011,Z6572,Z2011,Z2011⟩,⟨Z3194,Z7227,Z3194,Z3194⟩,⟨(R (R Z4130 u14 14) u22 22),Z7710,(R (R Z4130 u14 14) u22 22),(R (R Z4130 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R (R Z4756 u8 8) u14 14),(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R (R Z1355 u82 82) u122 122),(R Z6052 u85 85),(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2403,Z6931,Z2403,Z2403⟩,⟨Z3373,Z7372,Z3373,Z3373⟩⟩,⟨⟨(R u44 Z578 44),(R Z4910 u14 14),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1530,Z6236,Z1530,Z1530⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z7038 u71 71),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3596,(R Z7486 u118 118),Z3596,Z3596⟩⟩,⟨⟨Z766,(R Z5177 u14 14),Z766,Z766⟩,⟨Z1657,(R Z6444 u85 85),Z1657,Z1657⟩,⟨(R Z2909 u118 118),(R (R Z7142 u71 71) u118 118),(R Z2909 u118 118),(R Z2909 u118 118)⟩,⟨Z3866,(R Z7610 u85 85),Z3866,Z3866⟩⟩,⟨⟨(R u116 (R u68 Z1034 68) 116),Z5517,(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u121 (R u106 Z2100 106) 121),Z6606,(R u121 (R u106 Z2100 106) 121),(R u121 (R u106 Z2100 106) 121)⟩,⟨Z3245,Z7260,Z3245,Z3245⟩,⟨(R Z4194 u22 22),Z7775,(R Z4194 u22 22),(R Z4194 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4362 u22 22),Z7817,(R u1 Z10 1)⟩,⟨Z1162,Z5630,Z1162,Z1162⟩,⟨(R u44 Z2229 44),Z6682,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3273,Z7295,Z3273,Z3273⟩⟩,⟨⟨(R u68 Z396 68),(R (R Z4802 u8 8) u22 22),(R u68 Z396 68),(R u68 Z396 68)⟩,⟨(R u27 Z1396 27),Z6096,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2441 44),(R Z6960 u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3443,(R Z7406 u82 82),Z3443,Z3443⟩⟩,⟨⟨Z669,Z5029,Z669,Z669⟩,⟨(R u27 Z1560 27),(R Z6298 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2817,(R (R Z7069 u71 71) u85 85),Z2817,Z2817⟩,⟨Z3670,(R Z7520 u82 82),Z3670,Z3670⟩⟩,⟨⟨Z807,Z5287,Z807,Z807⟩,⟨(R u37 Z1883 37),Z6485,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z3074 u52 52),Z7176,(R Z3074 u52 52),(R Z3074 u52 52)⟩,⟨(R Z3983 u8 8),Z7655,(R Z3983 u8 8),(R Z3983 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4633,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5750,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z2304 101),(R Z6892 u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3296,(R Z7323 u85 85),Z3296,Z3296⟩⟩,⟨⟨Z462,(R Z4826 u8 8),Z462,Z462⟩,⟨(R u91 Z1429 91),(R Z6138 u71 71),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2464,Z6983,Z2464,Z2464⟩,⟨Z3495,Z7429,Z3495,Z3495⟩⟩,⟨⟨Z712,(R Z5077 u14 14),Z712,Z712⟩,⟨Z1606,Z6341,Z1606,Z1606⟩,⟨Z2851,(R (R Z7093 u71 71) u82 82),Z2851,Z2851⟩,⟨Z3752,(R (R Z7558 u82 82) u118 118),Z3752,Z3752⟩⟩,⟨⟨Z825,(R Z5431 u22 22),Z825,Z825⟩,⟨(R u37 Z1970 37),Z6512,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z3155,(R Z7206 u82 82),Z3155,Z3155⟩,⟨(R Z4062 u22 22),(R Z7685 u118 118),(R Z4062 u22 22),(R Z4062 u22 22)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u100 100),(R (R Z4736 u8 8) u22 22),(R (R u68 (R Z193 u66 66) 68) u100 100),(R (R u68 (R Z193 u66 66) 68) u100 100)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5869,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u106 Z2356 106),Z6915,(R u106 Z2356 106),(R u106 Z2356 106)⟩,⟨Z3313,Z7345,Z3313,Z3313⟩⟩,⟨⟨(R u91 Z541 91),(R Z4881 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1499 u85 85),(R Z6178 u82 82),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u116 Z2626 116),Z7014,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3551,Z7460,Z3551,Z3551⟩⟩,⟨⟨Z732,(R Z5127 u14 14),Z732,Z732⟩,⟨Z1644,(R Z6398 u82 82),Z1644,Z1644⟩,⟨Z2875,(R Z7116 u71 71),Z2875,Z2875⟩,⟨Z3825,(R (R Z7585 u85 85) u118 118),Z3825,Z3825⟩⟩,⟨⟨(R u27 Z945 27),(R Z5484 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2046,Z6583,Z2046,Z2046⟩,⟨(R (R Z3209 u118 118) u122 122),Z7233,(R (R Z3209 u118 118) u122 122),(R (R Z3209 u118 118) u122 122)⟩,⟨(R Z4146 u14 14),Z7721,(R Z4146 u14 14),(R Z4146 u14 14)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),(R (R Z4766 u8 8) u14 14),(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨(R u91 Z1378 91),Z6065,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2415,Z6937,Z2415,Z2415⟩,⟨Z3380,Z7383,Z3380,Z3380⟩⟩,⟨⟨(R u68 Z596 68),(R Z4918 u14 14),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1537,Z6248,Z1537,Z1537⟩,⟨(R u37 Z2708 37),(R Z7045 u71 71),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3602,(R (R Z7495 u82 82) u85 85),Z3602,Z3602⟩⟩,⟨⟨(R Z775 u71 71),Z5194,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6458,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2940 121),(R Z7147 u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3875,(R Z7621 u85 85),Z3875,Z3875⟩⟩,⟨⟨(R Z1065 u22 22),Z5540,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u106 (R u98 Z2152 98) 106),Z6612,(R u106 (R u98 Z2152 98) 106),(R u106 (R u98 Z2152 98) 106)⟩,⟨Z3252,Z7266,Z3252,Z3252⟩,⟨Z4210,Z7786,Z4210,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4406,(R Z7840 u118 118),(R u1 Z17 1)⟩,⟨Z1181,Z5656,Z1181,Z1181⟩,⟨(R u44 Z2233 44),(R Z6702 u118 118),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3277,Z7301,Z3277,Z3277⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z4810 u8 8) u22 22),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u27 Z1400 27),(R Z6106 u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2445,(R Z6966 u85 85),Z2445,Z2445⟩,⟨Z3449,(R Z7411 u85 85),Z3449,Z3449⟩⟩,⟨⟨Z700,Z5038,Z700,Z700⟩,⟨(R u27 Z1571 27),Z6314,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2829,(R Z7074 u71 71),Z2829,Z2829⟩,⟨Z3694,(R Z7534 u82 82),Z3694,Z3694⟩⟩,⟨⟨Z811,Z5295,Z811,Z811⟩,⟨(R u101 Z1896 101),Z6489,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z3106 57),Z7186,(R u57 Z3106 57),(R u57 Z3106 57)⟩,⟨(R Z3998 u8 8),Z7661,(R Z3998 u8 8),(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4657,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1239,Z5820,Z1239,Z1239⟩,⟨(R u101 Z2313 101),(R (R Z6898 u71 71) u118 118),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3301,(R (R Z7329 u85 85) u118 118),Z3301,Z3301⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),(R Z4834 u8 8),(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1461,(R Z6148 u71 71),Z1461,Z1461⟩,⟨Z2471,(R Z6989 u118 118),Z2471,Z2471⟩,⟨Z3510,Z7435,Z3510,Z3510⟩⟩,⟨⟨Z716,(R (R Z5089 u14 14) u22 22),Z716,Z716⟩,⟨Z1621,(R Z6354 u82 82),Z1621,Z1621⟩,⟨Z2856,(R (R Z7099 u71 71) u85 85),Z2856,Z2856⟩,⟨Z3757,(R Z7566 u82 82),Z3757,Z3757⟩⟩,⟨⟨Z829,(R Z5440 u22 22),Z829,Z829⟩,⟨(R u37 Z1974 37),(R Z6524 u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3173,(R Z7213 u82 82),Z3173,Z3173⟩,⟨Z4090,Z7699,Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4747 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6030 u71 71),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u106 Z2374 106),(R Z6919 u85 85),(R u106 Z2374 106),(R u106 Z2374 106)⟩,⟨Z3317,Z7352,Z3317,Z3317⟩⟩,⟨⟨(R u91 Z550 91),(R Z4888 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1507,Z6202,Z1507,Z1507⟩,⟨(R u116 (R u114 Z2674 114) 116),Z7025,(R u116 (R u114 Z2674 114) 116),(R u116 (R u114 Z2674 114) 116)⟩,⟨Z3568,Z7466,Z3568,Z3568⟩⟩,⟨⟨Z739,(R Z5145 u14 14),Z739,Z739⟩,⟨Z1649,(R Z6416 u85 85),Z1649,Z1649⟩,⟨(R u116 Z2892 116),(R Z7122 u71 71),(R u116 Z2892 116),(R u116 Z2892 116)⟩,⟨Z3837,(R Z7599 u85 85),Z3837,Z3837⟩⟩,⟨⟨(R u91 Z971 91),(R Z5490 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z2059 u100 100) u102 102),(R Z6591 u118 118),(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨Z3232,Z7239,Z3232,Z3232⟩,⟨(R Z4174 u14 14),Z7726,(R Z4174 u14 14),(R Z4174 u14 14)⟩⟩⟩,⟨⟨⟨Z320,(R Z4772 u8 8),Z320,Z320⟩,⟨(R u91 Z1382 91),Z6070,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2429,(R Z6943 u118 118),Z2429,Z2429⟩,⟨Z3386,(R Z7389 u118 118),Z3386,Z3386⟩⟩,⟨⟨(R Z614 u108 108),Z4945,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1543,Z6262,Z1543,Z1543⟩,⟨(R u101 Z2740 101),(R Z7051 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3614,(R Z7503 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z784,(R Z5214 u22 22),Z784,Z784⟩,⟨(R (R Z1812 u97 97) u100 100),Z6463,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u57 Z2947 57),(R Z7158 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3882,(R (R Z7630 u85 85) u118 118),Z3882,Z3882⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z5569,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u44 Z2171 44),Z6622,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z3259,Z7271,Z3259,Z3259⟩,⟨Z4242,(R Z7794 u118 118),Z4242,Z4242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4486,(R Z7847 u118 118),(R u65 Z26 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5731,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6712,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨Z3283,(R Z7308 u82 82),Z3283,Z3283⟩⟩,⟨⟨Z429,(R Z4815 u8 8),Z429,Z429⟩,⟨(R u91 Z1421 91),(R (R Z6120 u71 71) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2449,Z6971,Z2449,Z2449⟩,⟨Z3471,(R Z7418 u85 85),Z3471,Z3471⟩⟩,⟨⟨Z704,(R (R Z5058 u14 14) u22 22),Z704,Z704⟩,⟨(R u91 Z1586 91),Z6325,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2834,(R Z7080 u71 71),Z2834,Z2834⟩,⟨Z3727,(R Z7540 u82 82),Z3727,Z3727⟩⟩,⟨⟨Z816,Z5390,Z816,Z816⟩,⟨(R u101 Z1903 101),Z6497,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z3132 121),Z7193,(R u121 Z3132 121),(R u121 Z3132 121)⟩,⟨(R Z4022 u8 8),Z7666,(R Z4022 u8 8),(R Z4022 u8 8)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4670,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1248,Z5834,Z1248,Z1248⟩,⟨(R u101 Z2322 101),(R Z6903 u82 82),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3305,Z7334,Z3305,Z3305⟩⟩,⟨⟨Z497,(R Z4847 u8 8),Z497,Z497⟩,⟨Z1476,(R (R Z6160 u71 71) u118 118),Z1476,Z1476⟩,⟨Z2481,Z7003,Z2481,Z2481⟩,⟨Z3521,(R Z7441 u118 118),Z3521,Z3521⟩⟩,⟨⟨Z720,(R (R Z5098 u14 14) u22 22),Z720,Z720⟩,⟨Z1628,(R Z6370 u82 82),Z1628,Z1628⟩,⟨Z2861,(R (R Z7105 u71 71) u85 85),Z2861,Z2861⟩,⟨Z3813,(R Z7572 u85 85),Z3813,Z3813⟩⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u113 113),(R Z5452 u22 22),(R (R (R Z878 u82 82) u85 85) u113 113),(R (R (R Z878 u82 82) u85 85) u113 113)⟩,⟨(R u101 Z1995 101),Z6530,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z3180,(R Z7222 u85 85),Z3180,Z3180⟩,⟨Z4110,Z7704,Z4110,Z4110⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4752 u8 8) u14 14),Z247,Z247⟩,⟨Z1327,Z6042,Z1327,Z1327⟩,⟨Z2389,Z6926,Z2389,Z2389⟩,⟨Z3326,(R Z7367 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u91 Z558 91),(R Z4904 u14 14),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z6224 u118 118),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u116 (R u114 Z2684 114) 116),Z7030,(R u116 (R u114 Z2684 114) 116),(R u116 (R u114 Z2684 114) 116)⟩,⟨Z3589,Z7477,Z3589,Z3589⟩⟩,⟨⟨Z754,(R Z5171 u14 14),Z754,Z754⟩,⟨Z1653,(R (R Z6438 u85 85) u118 118),Z1653,Z1653⟩,⟨(R u116 Z2902 116),(R Z7127 u71 71),(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3859,(R Z7604 u85 85),Z3859,Z3859⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),(R Z5504 u22 22),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u57 Z2083 57),Z6598,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z3237,Z7246,Z3237,Z3237⟩,⟨(R Z4182 u14 14),Z7770,(R Z4182 u14 14),(R Z4182 u14 14)⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),(R Z4781 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1387 91),Z6081,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2433,(R Z6948 u82 82),Z2433,Z2433⟩,⟨Z3412,(R Z7396 u118 118),Z3412,Z3412⟩⟩,⟨⟨Z634,(R Z4959 u22 22),Z634,Z634⟩,⟨Z1549,Z6274,Z1549,Z1549⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7056 u71 71),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3644,(R (R Z7509 u82 82) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z5224,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1817 u97 97),Z6473,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7164 u71 71) u118 118),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,⟨Z3891,Z7635,Z3891,Z3891⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z5582,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2211,Z6653,Z2211,Z2211⟩,⟨Z3264,Z7282,Z3264,Z3264⟩,⟨Z4286,(R Z7805 u118 118),Z4286,Z4286⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4353 u22 22),Z7811,(R u1 Z7 1)⟩,⟨Z1158,Z5625,Z1158,Z1158⟩,⟨(R Z2221 u108 108),Z6667,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3269,Z7292,Z3269,Z3269⟩⟩,⟨⟨Z393,(R Z4795 u8 8),Z393,Z393⟩,⟨(R u91 Z1392 91),Z6093,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2438,(R Z6957 u82 82),Z2438,Z2438⟩,⟨Z3420,(R Z7402 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z665,Z4983,Z665,Z665⟩,⟨(R u27 Z1554 27),(R Z6294 u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2810,(R Z7066 u71 71),Z2810,Z2810⟩,⟨Z3663,(R Z7516 u82 82),Z3663,Z3663⟩⟩,⟨⟨Z804,Z5261,Z804,Z804⟩,⟨(R u37 Z1880 37),(R Z6482 u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7172 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R Z3974 u8 8),Z7642,(R Z3974 u8 8),(R Z3974 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1208,Z5747,Z1208,Z1208⟩,⟨(R u37 Z2284 37),(R (R Z6888 u71 71) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3293,(R Z7318 u82 82),Z3293,Z3293⟩⟩,⟨⟨(R u65 Z450 65),(R Z4823 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1426 91),(R Z6135 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2454 44),(R Z6979 u118 118),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3489,Z7425,Z3489,Z3489⟩⟩,⟨⟨Z709,(R Z5069 u14 14),Z709,Z709⟩,⟨(R u91 Z1597 91),Z6332,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2841,(R (R Z7089 u71 71) u82 82),Z2841,Z2841⟩,⟨Z3747,(R Z7552 u82 82),Z3747,Z3747⟩⟩,⟨⟨Z821,(R Z5427 u22 22),Z821,Z821⟩,⟨(R u37 Z1961 37),Z6503,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z3143 121),Z7201,(R u121 Z3143 121),(R u121 Z3143 121)⟩,⟨(R Z4046 u8 8),(R Z7679 u118 118),(R Z4046 u8 8),(R Z4046 u8 8)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u100 100),Z4726,(R (R u68 (R Z189 u66 66) 68) u100 100),(R (R u68 (R Z189 u66 66) 68) u100 100)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5850,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2353 u14 14) u38 38),Z6911,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3310,Z7341,Z3310,Z3310⟩⟩,⟨⟨(R u27 Z518 27),(R Z4876 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1495 u85 85),(R Z6166 u71 71),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2486 u108 108),Z7010,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3546,Z7456,Z3546,Z3546⟩⟩,⟨⟨Z728,(R Z5112 u14 14),Z728,Z728⟩,⟨Z1640,(R (R Z6392 u82 82) u118 118),Z1640,Z1640⟩,⟨Z2869,(R Z7112 u71 71),Z2869,Z2869⟩,⟨Z3820,(R Z7579 u85 85),Z3820,Z3820⟩⟩,⟨⟨(R (R Z909 u22 22) u50 50),(R Z5462 u22 22),(R (R Z909 u22 22) u50 50),(R (R Z909 u22 22) u50 50)⟩,⟨(R u36 Z2028 36),Z6578,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨Z3200,Z7229,Z3200,Z3200⟩,⟨(R (R Z4131 u14 14) u22 22),Z7711,(R (R Z4131 u14 14) u22 22),(R (R Z4131 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4757 u8 8) u14 14),Z287,Z287⟩,⟨(R (R Z1357 u82 82) u122 122),Z6054,(R (R Z1357 u82 82) u122 122),(R (R Z1357 u82 82) u122 122)⟩,⟨Z2404,(R Z6932 u82 82),Z2404,Z2404⟩,⟨Z3375,(R Z7374 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u44 Z584 44),(R Z4913 u14 14),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1531,(R Z6238 u82 82),Z1531,Z1531⟩,⟨Z2700,(R (R Z7039 u71 71) u82 82),Z2700,Z2700⟩,⟨Z3598,Z7488,Z3598,Z3598⟩⟩,⟨⟨(R Z771 u71 71),(R Z5187 u14 14),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1658,(R Z6446 u85 85),Z1658,Z1658⟩,⟨(R u57 Z2929 57),(R Z7143 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3868,(R Z7611 u85 85),Z3868,Z3868⟩⟩,⟨⟨(R u116 (R u68 Z1035 68) 116),Z5519,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u121 Z2106 121),Z6607,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3246,(R Z7262 u118 118),Z3246,Z3246⟩,⟨Z4198,Z7782,Z4198,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4363 u22 22),(R Z7834 u118 118),(R u1 Z11 1)⟩,⟨Z1163,Z5634,Z1163,Z1163⟩,⟨(R u44 Z2230 44),Z6683,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3274,Z7296,Z3274,Z3274⟩⟩,⟨⟨(R u68 Z397 68),(R (R Z4805 u8 8) u22 22),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨(R u27 Z1397 27),Z6100,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2442 44),(R Z6962 u85 85),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3445,(R (R Z7408 u82 82) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z670,Z5032,Z670,Z670⟩,⟨(R u27 Z1564 27),Z6302,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2821,(R Z7070 u71 71),Z2821,Z2821⟩,⟨Z3689,(R Z7521 u82 82),Z3689,Z3689⟩⟩,⟨⟨Z808,Z5288,Z808,Z808⟩,⟨(R u37 Z1885 37),Z6486,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 Z3096 116),Z7180,(R u116 Z3096 116),(R u116 Z3096 116)⟩,⟨(R Z3986 u8 8),(R Z7657 u118 118),(R Z3986 u8 8),(R Z3986 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4634,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5751,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z2307 101),(R Z6893 u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3297,(R Z7324 u85 85),Z3297,Z3297⟩⟩,⟨⟨(R Z480 u14 14),(R Z4827 u8 8),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1430 91),(R Z6139 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2465,Z6984,Z2465,Z2465⟩,⟨Z3496,(R Z7431 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z713,(R Z5081 u14 14),Z713,Z713⟩,⟨Z1614,Z6342,Z1614,Z1614⟩,⟨Z2853,(R (R Z7094 u71 71) u82 82),Z2853,Z2853⟩,⟨Z3754,(R Z7559 u82 82),Z3754,Z3754⟩⟩,⟨⟨Z826,(R Z5432 u22 22),Z826,Z826⟩,⟨(R u37 Z1971 37),Z6514,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z3158,(R Z7207 u82 82),Z3158,Z3158⟩,⟨Z4066,(R Z7686 u118 118),Z4066,Z4066⟩⟩⟩,⟨⟨⟨Z194,(R Z4739 u8 8),Z194,Z194⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5870,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u106 Z2367 106),Z6916,(R u106 Z2367 106),(R u106 Z2367 106)⟩,⟨Z3314,Z7348,Z3314,Z3314⟩⟩,⟨⟨(R u91 Z544 91),(R Z4884 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1500,(R Z6182 u85 85),Z1500,Z1500⟩,⟨(R u116 Z2627 116),Z7015,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3563,Z7462,Z3563,Z3563⟩⟩,⟨⟨Z733,(R Z5140 u14 14),Z733,Z733⟩,⟨Z1646,(R Z6402 u85 85),Z1646,Z1646⟩,⟨Z2879,(R Z7117 u71 71),Z2879,Z2879⟩,⟨Z3830,(R Z7586 u85 85),Z3830,Z3830⟩⟩,⟨⟨(R u91 Z964 91),(R Z5485 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z2047,Z6584,Z2047,Z2047⟩,⟨(R (R Z3210 u118 118) u122 122),(R Z7235 u118 118),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩,⟨(R Z4158 u14 14),Z7722,(R Z4158 u14 14),(R Z4158 u14 14)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R (R Z4767 u8 8) u14 14),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨(R u91 Z1379 91),Z6066,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2417,Z6938,Z2417,Z2417⟩,⟨Z3382,(R Z7385 u118 118),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z602 68),(R Z4922 u22 22),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1540,Z6250,Z1540,Z1540⟩,⟨(R u37 Z2710 37),(R Z7047 u71 71),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3603,(R (R (R Z7498 u82 82) u85 85) u118 118),Z3603,Z3603⟩⟩,⟨⟨(R Z776 u71 71),Z5197,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1765,Z6460,Z1765,Z1765⟩,⟨(R u121 Z2941 121),(R (R Z7149 u71 71) u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3876,(R Z7622 u85 85),Z3876,Z3876⟩⟩,⟨⟨(R Z1066 u22 22),Z5559,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R u106 (R u98 Z2161 98) 106),(R Z6618 u118 118),(R u106 (R u98 Z2161 98) 106),(R u106 (R u98 Z2161 98) 106)⟩,⟨Z3253,Z7267,Z3253,Z3253⟩,⟨Z4222,(R Z7788 u118 118),Z4222,Z4222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4407,(R Z7841 u118 118),(R u1 Z18 1)⟩,⟨Z1183,Z5691,Z1183,Z1183⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6704 u118 118),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z3279,Z7302,Z3279,Z3279⟩⟩,⟨⟨Z406,(R (R Z4811 u8 8) u22 22),Z406,Z406⟩,⟨(R u27 Z1401 27),(R Z6110 u71 71),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2446 44),(R (R Z6968 u85 85) u118 118),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3465,(R Z7414 u85 85),Z3465,Z3465⟩⟩,⟨⟨Z701,Z5039,Z701,Z701⟩,⟨(R u91 Z1580 91),Z6316,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2830,(R Z7076 u71 71),Z2830,Z2830⟩,⟨Z3696,(R (R Z7536 u82 82) u118 118),Z3696,Z3696⟩⟩,⟨⟨Z812,(R Z5319 u22 22),Z812,Z812⟩,⟨(R u101 Z1897 101),Z6490,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z3112 57),(R Z7188 u82 82),(R u57 Z3112 57),(R u57 Z3112 57)⟩,⟨(R Z4002 u8 8),Z7662,(R Z4002 u8 8),(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4659,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1241,Z5821,Z1241,Z1241⟩,⟨(R u101 Z2316 101),(R Z6899 u71 71),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3302,(R Z7330 u85 85),Z3302,Z3302⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),(R Z4836 u8 8),(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1467,(R Z6150 u71 71),Z1467,Z1467⟩,⟨Z2475,Z6990,Z2475,Z2475⟩,⟨Z3512,Z7436,Z3512,Z3512⟩⟩,⟨⟨Z717,(R (R Z5090 u14 14) u22 22),Z717,Z717⟩,⟨Z1622,(R Z6358 u82 82),Z1622,Z1622⟩,⟨Z2857,(R (R Z7101 u71 71) u85 85),Z2857,Z2857⟩,⟨Z3763,(R Z7567 u85 85),Z3763,Z3763⟩⟩,⟨⟨Z830,(R Z5441 u22 22),Z830,Z830⟩,⟨(R u101 Z1985 101),Z6525,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z3174,(R Z7218 u85 85),Z3174,Z3174⟩,⟨Z4094,Z7700,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R Z4748 u8 8),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1307,(R Z6032 u71 71),Z1307,Z1307⟩,⟨(R Z2379 u102 102),Z6920,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3319,Z7362,Z3319,Z3319⟩⟩,⟨⟨(R u91 Z554 91),(R Z4898 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1513,Z6204,Z1513,Z1513⟩,⟨(R u116 (R u114 Z2675 114) 116),Z7026,(R u116 (R u114 Z2675 114) 116),(R u116 (R u114 Z2675 114) 116)⟩,⟨Z3572,Z7467,Z3572,Z3572⟩⟩,⟨⟨Z747,(R Z5146 u14 14),Z747,Z747⟩,⟨Z1650,(R Z6418 u85 85),Z1650,Z1650⟩,⟨Z2893,(R Z7123 u71 71),Z2893,Z2893⟩,⟨Z3841,(R Z7600 u85 85),Z3841,Z3841⟩⟩,⟨⟨(R u91 Z977 91),(R Z5492 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2060 u100 100) u102 102),(R Z6592 u118 118),(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩,⟨Z3233,Z7240,Z3233,Z3233⟩,⟨(R Z4175 u14 14),(R Z7730 u118 118),(R Z4175 u14 14),(R Z4175 u14 14)⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4773 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u91 Z1383 91),Z6072,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2430,Z6944,Z2430,Z2430⟩,⟨Z3388,Z7390,Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z4952 u22 22),Z618,Z618⟩,⟨Z1546,Z6263,Z1546,Z1546⟩,⟨(R (R (R Z2748 u85 85) u113 113) u118 118),(R Z7052 u71 71),(R (R (R Z2748 u85 85) u113 113) u118 118),(R (R (R Z2748 u85 85) u113 113) u118 118)⟩,⟨Z3616,(R Z7504 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z787,(R Z5215 u22 22),Z787,Z787⟩,⟨(R (R Z1813 u97 97) u100 100),Z6464,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u57 Z2950 57),(R (R Z7160 u71 71) u118 118),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3883,(R (R Z7631 u85 85) u118 118),Z3883,Z3883⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z5570,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u44 Z2175 44),Z6624,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z3260,Z7278,Z3260,Z3260⟩,⟨Z4246,(R Z7795 u118 118),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4522,Z7848,(R u65 Z28 65)⟩,⟨(R Z1199 u71 71),Z5734,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 (R Z2246 u42 42) 44),(R Z6884 u71 71),(R u44 (R Z2246 u42 42) 44),(R u44 (R Z2246 u42 42) 44)⟩,⟨Z3288,(R Z7311 u82 82),Z3288,Z3288⟩⟩,⟨⟨(R u65 Z434 65),(R Z4818 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1422 91),(R Z6122 u71 71),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2450,Z6973,Z2450,Z2450⟩,⟨Z3472,(R (R Z7420 u85 85) u118 118),Z3472,Z3472⟩⟩,⟨⟨Z705,(R Z5059 u14 14),Z705,Z705⟩,⟨(R u91 Z1590 91),Z6326,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2836,(R Z7081 u71 71),Z2836,Z2836⟩,⟨Z3742,(R Z7541 u82 82),Z3742,Z3742⟩⟩,⟨⟨Z817,(R Z5418 u22 22),Z817,Z817⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6498,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R u121 Z3136 121),Z7194,(R u121 Z3136 121),(R u121 Z3136 121)⟩,⟨(R Z4034 u8 8),Z7673,(R Z4034 u8 8),(R Z4034 u8 8)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4710,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1249,Z5837,Z1249,Z1249⟩,⟨Z2329,(R Z6904 u85 85),Z2329,Z2329⟩,⟨Z3306,Z7335,Z3306,Z3306⟩⟩,⟨⟨(R u106 Z498 106),(R Z4855 u8 8),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1477,(R Z6161 u71 71),Z1477,Z1477⟩,⟨(R Z2482 u108 108),Z7004,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3522,Z7442,Z3522,Z3522⟩⟩,⟨⟨Z721,(R (R Z5100 u14 14) u22 22),Z721,Z721⟩,⟨Z1629,(R Z6372 u82 82),Z1629,Z1629⟩,⟨Z2862,(R (R Z7106 u71 71) u85 85),Z2862,Z2862⟩,⟨Z3814,(R Z7573 u85 85),Z3814,Z3814⟩⟩,⟨⟨(R Z904 u22 22),(R Z5456 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1996 101),Z6531,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z3181,(R (R Z7224 u85 85) u118 118),Z3181,Z3181⟩,⟨Z4114,Z7706,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z4753 u8 8) u14 14) u22 22),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1330,(R Z6046 u82 82),Z1330,Z1330⟩,⟨Z2392,Z6927,Z2392,Z2392⟩,⟨Z3327,Z7368,Z3327,Z3327⟩⟩,⟨⟨Z560,(R Z4905 u14 14),Z560,Z560⟩,⟨(R (R Z1526 u14 14) u22 22),Z6225,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u116 (R u114 Z2686 114) 116),(R Z7034 u118 118),(R u116 (R u114 Z2686 114) 116),(R u116 (R u114 Z2686 114) 116)⟩,⟨Z3591,(R Z7480 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z757,(R Z5174 u14 14),Z757,Z757⟩,⟨Z1654,(R Z6441 u85 85),Z1654,Z1654⟩,⟨(R u116 Z2903 116),(R Z7137 u71 71),(R u116 Z2903 116),(R u116 Z2903 116)⟩,⟨Z3860,(R Z7606 u85 85),Z3860,Z3860⟩⟩,⟨⟨(R u116 Z1022 116),(R Z5506 u22 22),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z2086 u42 42),Z6599,(R Z2086 u42 42),(R Z2086 u42 42)⟩,⟨Z3239,Z7247,Z3239,Z3239⟩,⟨(R Z4183 u14 14),Z7771,(R Z4183 u14 14),(R Z4183 u14 14)⟩⟩⟩,⟨⟨⟨Z326,(R Z4782 u8 8),Z326,Z326⟩,⟨(R u91 Z1388 91),Z6082,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2434,(R Z6950 u82 82),Z2434,Z2434⟩,⟨Z3413,Z7397,Z3413,Z3413⟩⟩,⟨⟨(R Z639 u14 14),(R Z4962 u22 22),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1550,(R Z6282 u118 118),Z1550,Z1550⟩,⟨(R (R (R Z2778 u22 22) u38 38) u50 50),(R Z7059 u71 71),(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R (R Z2778 u22 22) u38 38) u50 50)⟩,⟨Z3653,(R Z7510 u82 82),Z3653,Z3653⟩⟩,⟨⟨(R Z800 u14 14),Z5228,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6474,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7165 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,⟨(R Z3895 u8 8),Z7637,(R Z3895 u8 8),(R Z3895 u8 8)⟩⟩,⟨⟨Z1148,Z5591,Z1148,Z1148⟩,⟨Z2214,Z6654,Z2214,Z2214⟩,⟨Z3265,(R Z7284 u118 118),Z3265,Z3265⟩,⟨(R Z4314 u22 22),Z7806,(R Z4314 u22 22),(R Z4314 u22 22)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37966 ok37966)
