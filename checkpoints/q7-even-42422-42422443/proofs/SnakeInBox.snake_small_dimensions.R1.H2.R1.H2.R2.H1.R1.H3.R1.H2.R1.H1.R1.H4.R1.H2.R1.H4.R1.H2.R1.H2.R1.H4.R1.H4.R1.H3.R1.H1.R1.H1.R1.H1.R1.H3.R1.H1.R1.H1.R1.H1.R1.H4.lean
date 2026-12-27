import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s34931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 57349) (lf 57349)) (node (lf 6912548903) (lf 1080973871933161496) (lf 6912548903) (lf 6912548903)) (node (lf 127008023060679) (lf 84671925010446) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726115) (lf 108864268189756) (lf 15906726115) (lf 15906726115))) (node (node (lf 900803497552822404) (lf 3539321) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060943) (lf 5239505895649074839560) (lf 61026184060943) (lf 61026184060943)) (node (lf 6241820741) (lf 129752707727386) (lf 6241820741) (lf 6241820741)) (node (lf 16175194321) (lf 8781641079862801956934) (lf 16175194321) (lf 16175194321))) (node (node (lf 50029859676187) (lf 1026927929504596020) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825639465) (lf 120955406614536) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441811996) (lf 130856782774366) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16846119099)) (node (node (lf 8191075032088930599054) (lf 116559775957036) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592303) (lf 6493974566855176880140) (lf 4362592303) (lf 4362592303)) (node (lf 1876069) (lf 8781496943784004911136) (lf 1876069) (lf 1876069)) (lf 3227913))) (node (node (node (lf 1204359) (lf 3260753) (lf 1204359) (lf 1204359)) (node (lf 10920724715757726105608) (lf 7822176178857304195102) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027399305) (lf 7674584203072756809742) (lf 14027399305) (lf 14027399305)) (node (lf 13429788193594314358828) (lf 122059750096976) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 95118293049477) (lf 10604339230) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 6051171642093026263048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122060220809414) (lf 107763145932836) (lf 122060220809414) (lf 122060220809414)) (lf 1007715)) (node (node (lf 51129505521691) (lf 1117015865977405536) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622825) (lf 8117450172732132589576) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451415) (lf 108861986488346) (lf 69825364451415) (lf 69825364451415)) (lf 16980549869)) (node (node (lf 10625756950164884652056) (lf 105565599039546) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114325167) (lf 8707601870102859120652) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 103365099356196) (lf 15369543845) (lf 15369543845)) (lf 3358995))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 12416524425) (lf 9298023798844391161900) (lf 12416524425) (lf 12416524425)) (node (lf 6375989319) (lf 8191147080333092323342) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 8117459201921619902512) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 783713206178758790) (lf 15033171979) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524526761) (lf 108860778528776) (lf 97318524526761) (lf 97318524526761)) (node (lf 1549304248956272664) (lf 103365904662576) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 8389566517)) (node (node (lf 121508719763613) (lf 123155503644696) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 5903597691702104670220) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144037465621446814) (lf 8781532969282489057306) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 17114718431)) (node (node (lf 1008911880453079192) (lf 15302459492) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953559217) (lf 7231970430594467725324) (lf 12953559217) (lf 12953559217)) (node (lf 1071983720075411622) (lf 7305757420083579682852) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3408169))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577765) (lf 8265096213702441074752) (lf 130304007577765) (lf 130304007577765)) (node (lf 15034097864) (lf 8781587005880947834894) (lf 15034097864) (lf 15034097864)) (node (lf 1144046262788341934) (lf 8117459212916736180292) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14429642887) (lf 1080971123154092056) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675520925860) (lf 8117288043145546956808) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14698569883) (lf 114362363281476) (lf 14698569883) (lf 14698569883)) (lf 16712114361)) (node (node (lf 52231030431759) (lf 105563719991326) (lf 52231030431759) (lf 52231030431759)) (node (lf 103916399599773) (lf 107761535320076) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321425) (lf 107762877497376) (lf 15101321425) (lf 15101321425)) (lf 16980517089)) (node (node (lf 99517413499043) (lf 136355548954736) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021381) (lf 8707863078881247084556) (lf 55531042021381) (lf 55531042021381)) (node (lf 16712081609) (lf 8781587017975575740452) (lf 16712081609) (lf 16712081609)) (lf 3359031)))) (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 11745419427) (lf 8855392002071987912728) (lf 11745419427) (lf 11745419427)) (node (lf 1035937878814244998) (lf 8707556835206096961550) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1126030764565946594) (lf 108864805060676) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 900812294652502148) (lf 3391869) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11142328850567662002214) (lf 6493884492663606050824) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1098999269653364932) (lf 96767761055776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507191877809) (lf 8781650092559614853200) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85232590957988797898440714) (lf 1144021520219095098) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120705081) (lf 7231916385199915925512) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 7231844337501482516506) (lf 123709890928797) (lf 123709890928797)) (lf 68727329366109)) (node (node (lf 8191210140077751713934) (lf 136350985551916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341883) (lf 8117288045344570212364) (lf 8523341883) (lf 8523341883)) (node (lf 59930162274341) (lf 8707745996286051516448) (lf 59930162274341) (lf 59930162274341)) (lf 3178765))) (node (node (node (lf 1335435) (lf 3227993) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 8412724190796216795166) (lf 92919941079177) (lf 92919941079177)) (node (lf 876635) (lf 96766553096206) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 130856648556636) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 94568470126730) (lf 11543863340) (lf 94568470126730) (lf 94568470126730)) (node (lf 62125695688749) (lf 7231763262812585050120) (lf 62125695688749) (lf 62125695688749)) (node (lf 999917328870719638) (lf 122056797306916) (lf 999917328870719638) (lf 999917328870719638)) (lf 2007251)) (node (node (lf 33537319477261) (lf 1117019164512288870) (lf 33537319477261) (lf 33537319477261)) (node (lf 11585104751533025091610) (lf 8117459179931387346952) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 105785658228184424664121374) (lf 129752707727386) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16980484285)) (node (node (lf 88521357631641) (lf 136351925076026) (lf 88521357631641) (lf 88521357631641)) (node (lf 35738222010401) (lf 107761535320076) (lf 35738222010401) (lf 35738222010401)) (node (lf 134705543946405) (lf 120957285662756) (lf 134705543946405) (lf 134705543946405)) (lf 3277083))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 9150539918246993887276) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989263) (lf 7305757407988951777294) (lf 6375989263) (lf 6375989263)) (node (lf 69826438324271) (lf 8781587024572645507120) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 115459056910483) (lf 15302418532) (lf 115459056910483) (lf 115459056910483)) (node (lf 864788446912544936) (lf 129751499767816) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6241869851) (lf 120958090969136) (lf 6241869851) (lf 6241869851)) (lf 16712114389)) (node (node (lf 8117414157133615939724) (lf 92369446043676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860061) (lf 7231763265011608305676) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051153) (lf 8191345245313766752282) (lf 53332690051153) (lf 53332690051153)) (lf 140203773386943)) (node (node (lf 15235063971) (lf 117661971955796) (lf 15235063971) (lf 15235063971)) (node (lf 12953526433) (lf 8117450174931155845132) (lf 12953526433) (lf 12953526433)) (node (lf 15504023721) (lf 7305793448880598712356) (lf 15504023721) (lf 15504023721)) (lf 3391789))) (node (node (node (lf 11208351879) (lf 3441009) (lf 11208351879) (lf 11208351879)) (node (lf 103915460010125) (lf 1080980472224153684) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 8707863079980758712334) (lf 6107603027) (lf 6107603027)) (node (lf 62129856946225) (lf 8781587035567761784900) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 31338296188937) (lf 878300894658461736) (lf 31338296188937) (lf 31338296188937)) (node (lf 466983) (lf 6936714436824497684488) (lf 466983) (lf 466983)) (node (lf 53332555817045) (lf 130855037943876) (lf 53332555817045) (lf 53332555817045)) (lf 8389615707)) (node (node (lf 105014166282395) (lf 94569274638376) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557138589) (lf 122055186694156) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709890896033) (lf 129753110380576) (lf 123709890896033) (lf 123709890896033)) (lf 1144052860462170336)) (node (node (lf 125905692598437) (lf 900805697581842456) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 87970459942926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117024664420122824) (lf 8707863092075386617892) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3522871)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 9150593950447406153752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490512069) (lf 7231844330904412749838) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478821) (lf 129755526299716) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1155211) (lf 3539325) (lf 1155211) (lf 1155211)) (node (lf 131404458762415) (lf 7674476113383164837896) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653364932) (lf 114359947362336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175177937) (lf 8781713149551467921500) (lf 16175177937) (lf 16175177937))) (node (node (lf 6862900449933387776138) (lf 1116999922857476160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 8707655911099364409352) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232520860) (lf 6936714446720102334490) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 14020088513050675216444)) (node (node (lf 53328528793629) (lf 116559910174766) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575611) (lf 90169349013516) (lf 12953575611) (lf 12953575611)) (node (lf 15369789637) (lf 8781541979780278698016) (lf 15369789637) (lf 15369789637)) (lf 3293453))) (node (node (node (lf 7158066364012550996100) (lf 3244381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716705222821) (lf 7896161319033439420456) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925315) (lf 114358739402766) (lf 1925315) (lf 1925315)) (node (lf 1135039063399415980) (lf 7305757426680649449520) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9961593097067773902854) (lf 12483387450) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35737416605737) (lf 8781289765007005958152) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967255) (lf 1540156) (lf 8120967255) (lf 8120967255)) (lf 137455329886418)) (node (node (lf 88521223397517) (lf 92369177608216) (lf 88521223397517) (lf 88521223397517)) (node (lf 104466222637210) (lf 8191345235418162102280) (lf 104466222637210) (lf 104466222637210)) (node (lf 123710025162911) (lf 8117360110635189665818) (lf 123710025162911) (lf 123710025162911)) (lf 139104127525053)) (node (node (lf 123705863954585) (lf 117660629778496) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421857) (lf 129751768203276) (lf 106115691421857) (lf 106115691421857)) (node (lf 1612345298024710182) (lf 6936768495413189017636) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3211553))) (node (node (node (lf 1006706695) (lf 3457383) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 1080973873409556526) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513271053890756686) (lf 8191237152325639897102) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192090799) (lf 8707863098672456384560) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10268893331) (lf 16107724912) (lf 10268893331) (lf 10268893331)) (node (lf 1080969475564880040) (lf 6493947543058389352456) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 8255135771) (lf 107764756545596) (lf 8255135771) (lf 8255135771)) (lf 16980549813)) (node (node (lf 18144022454287) (lf 105563585773596) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723839311917) (lf 8707502790911056789516) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332689952801) (lf 90170691190816) (lf 53332689952801) (lf 53332689952801)) (lf 17114833089)) (node (node (lf 55528088969251) (lf 138552693194836) (lf 55528088969251) (lf 55528088969251)) (node (lf 581699) (lf 8117459182130410602508) (lf 581699) (lf 581699)) (node (lf 16711999689) (lf 8781532974780047196196) (lf 16711999689) (lf 16711999689)) (lf 3522863))) (node (node (node (lf 1122313) (lf 3473779) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 1080987069293920352) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916691) (lf 90170288537626) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171696) (lf 8707863109667572662340) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 101715631349897) (lf 109962706640940) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515687) (lf 8191093033839028895752) (lf 1515687) (lf 1515687)) (node (lf 68725987057749) (lf 130855172161606) (lf 68725987057749) (lf 68725987057749)) (lf 17114833147)) (node (node (lf 122606352326799) (lf 13423149096) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971885) (lf 84671790792716) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 7674638256163890004000) (lf 6913040483) (lf 6913040483)) (lf 1144050660901912768)) (node (node (lf 6641602578041397330052) (lf 7822194189957278826520) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026930679425286276) (lf 103363622961166) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117024664285675688) (lf 107763951239216) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 900818891990007836) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 90169483231246) (lf 13490512009) (lf 13490512009)) (node (lf 68726792429613) (lf 122059079008326) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1206980094170578948) (lf 3473791) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 855780697969049742) (lf 8781280757807751200776) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376054855) (lf 130852622024736) (lf 6376054855) (lf 6376054855)) (lf 1974449)) (node (node (lf 8043618172539877081226) (lf 1080980471888609364) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 8117414143935113560072) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034719) (lf 8707601877799440515098) (lf 53332690034719) (lf 53332690034719)) (lf 16980599005)) (node (node (lf 35736342732825) (lf 105565196386356) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325103) (lf 7305649320498383061004) (lf 12819325103) (lf 12819325103)) (node (lf 16443613413) (lf 8781641058972081029152) (lf 16443613413) (lf 16443613413)) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3162463) (lf 4630585349) (lf 4630585349)) (node (lf 12416524453) (lf 7084360466799689891884) (lf 12416524453) (lf 12416524453)) (node (lf 5436465223) (lf 130851414065166) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 8117450194722365145136) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 96217938911367) (lf 1638539) (lf 96217938911367) (lf 96217938911367)) (node (lf 11215908654132681343016) (lf 1114120) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510256153) (lf 1802332) (lf 6510256153) (lf 6510256153)) (lf 8121131093)) (node (node (lf 121506572230797) (lf 105563317338136) (lf 121506572230797) (lf 121506572230797)) (node (lf 137451705688218) (lf 8781650052977196253192) (lf 137451705688218) (lf 137451705688218)) (node (lf 140202699579551) (lf 8117414153830718210074) (lf 140202699579551) (lf 140202699579551)) (lf 1720444884831944766)) (node (node (lf 864779649745649816) (lf 138551351017536) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115557171377) (lf 8117360102938608271372) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911047) (lf 8191147092427720228900) (lf 16040911047) (lf 16040911047)) (lf 3195173))) (node (node (node (lf 1543626759) (lf 3244397) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723149) (lf 1080973873812209716) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271053890756686) (lf 8191246159524894654478) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140203773452463) (lf 8781532987974186729532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 17047249022) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447589) (lf 8117261021547782684680) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 122058407919676) (lf 14832853147) (lf 14832853147)) (lf 9298276040562678857908)) (node (node (lf 52229017165839) (lf 131951865233436) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 90169349013516) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510223393) (lf 8191093047033168429088) (lf 6510223393) (lf 6510223393)) (lf 17114603713)) (node (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 8707800028486463782924) (lf 1630403) (lf 1630403)) (node (lf 16175112361) (lf 8707755005684329529380) (lf 16175112361) (lf 16175112361)) (lf 3309873))) (node (node (node (lf 1188972293469052934) (lf 3408249) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1062952877763625100) (lf 9150548947436481200212) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8043744303020015894674) (lf 107762474844186) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194349) (lf 8707800060372300988486) (lf 16175194349) (lf 16175194349))) (node (node (lf 828750302635278472) (lf 1135014320024813612) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1368215) (lf 103363220307976) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441861204) (lf 122060555403356) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17114816747)) (node (node (lf 122606218076303) (lf 95669054717996) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697948) (lf 8117261023746805940236) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772475619) (lf 8781442900588476366880) (lf 15772475619) (lf 15772475619)) (lf 3547567)) (node (node (lf 8412526040113556504708) (lf 9150395792063801491480) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736550504854511682) (lf 120955809267726) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255283307) (lf 122057602613296) (lf 8255283307) (lf 8255283307)) (lf 3178821))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 6912598055) (lf 1135017067461705752) (lf 6912598055) (lf 6912598055)) (node (lf 127008023044231) (lf 6936669404126758780942) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846266603) (lf 120958896275516) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812293645844612) (lf 3187075) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026049777679) (lf 76974940848136) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433477) (lf 130852219371546) (lf 7852433477) (lf 7852433477)) (node (lf 16175194289) (lf 8707863110767084290118) (lf 16175194289) (lf 16175194289))) (node (node (lf 50031738740763) (lf 1035935128759353396) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120639541) (lf 122054918258696) (lf 8120639541) (lf 8120639541)) (node (lf 123709890977949) (lf 130857722298476) (lf 123709890977949) (lf 123709890977949)) (lf 9372081034554964132026)) (node (node (lf 8191210140627843104918) (lf 123156845821996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592287) (lf 6936696424625011425292) (lf 4362592287) (lf 4362592287)) (node (lf 59930162520133) (lf 7305793446681575456800) (lf 59930162520133) (lf 59930162520133)) (lf 3260681))) (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145800) (lf 8264898036627138740254) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 936859236700815496) (lf 8191093037137563779086) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057873125) (lf 130855843250256) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 774704907278172292) (lf 13087522846) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 78074452492296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122060220809366) (lf 108862657576996) (lf 122060220809366) (lf 122060220809366)) (lf 1666398940121808978)) (node (node (lf 33537051025421) (lf 1080989267981631588) (lf 33537051025421) (lf 33537051025421)) (node (lf 16711622809) (lf 8191237149027105013768) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 114359544709146) (lf 69825364451359) (lf 69825364451359)) (lf 16980549853)) (node (node (lf 10625756967207516225564) (lf 13423296570) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325151) (lf 8781388846397831544844) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079493) (lf 107763145932836) (lf 134706081079493) (lf 134706081079493)) (lf 3391763))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 1008916279237279788) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731143) (lf 8707655914397899292686) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 8191246178216592326704) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1234031379621265427) (lf 15033524320) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 132503030849709) (lf 114358336749576) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549304248956256280) (lf 107763951239216) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 7852564565)) (node (node (lf 121508719730829) (lf 125354526933016) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311931) (lf 6051171644292049518604) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144036915530088606) (lf 8117459189826991996954) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 17114718399)) (node (node (lf 1008911880453062808) (lf 16107765872) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953559201) (lf 7305757406889440149516) (lf 12953559201) (lf 12953559201)) (node (lf 16175128805) (lf 8117414159328276348964) (lf 16175128805) (lf 16175128805)) (lf 3424553))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511117) (lf 8265105220901695832128) (lf 103915728511117) (lf 103915728511117)) (node (lf 16107839688) (lf 8191345238716696985614) (lf 16107839688) (lf 16107839688)) (node (lf 1144045712696983726) (lf 8191246189211708604484) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7895918115861830975622) (lf 1116999920173121560) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134153036562613) (lf 8191075019440519381000) (lf 134153036562613) (lf 134153036562613)) (node (lf 16846119067) (lf 120959433146436) (lf 16846119067) (lf 16846119067)) (lf 2039993)) (node (node (lf 86441664369572614550798358) (lf 13423067166) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021037) (lf 108861046964236) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025113761) (lf 108862389141536) (lf 123710025113761) (lf 123710025113761)) (lf 16980385985)) (node (node (lf 125905692565667) (lf 138554572243056) (lf 125905692565667) (lf 125905692565667)) (node (lf 1459221260487139394) (lf 8781650055176219508748) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712081577) (lf 8191345250811324891172) (lf 16712081577) (lf 16712081577)) (lf 3408183)))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 9150539907251877609496) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 6051252710184853962766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 114362363281476) (lf 1941613) (lf 1941613))) (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 97318524477583) (lf 6936606350433440595976) (lf 97318524477583) (lf 97318524477583)) (node (lf 120960574963908) (lf 103364830920736) (lf 120960574963908) (lf 120960574963908)) (node (lf 1974509) (lf 8781713142954398154832) (lf 1974509) (lf 1974509))) (node (node (lf 87421711769747) (lf 1026927930309902400) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825541145) (lf 7305703361494888349704) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 8117288053041151606810) (lf 139103053717661) (lf 139103053717661)) (lf 68726792364093)) (node (node (lf 1318945) (lf 138550008840236) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 8191075021639542636556) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418382426148) (lf 8781532972581023940640) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195149))) (node (node (node (lf 1335443) (lf 3277145) (lf 1335443) (lf 1335443)) (node (lf 11342766245) (lf 7822257249148155150376) (lf 11342766245) (lf 11342766245)) (node (lf 876555) (lf 103363622961166) (lf 876555) (lf 876555)) (node (lf 139104127590573) (lf 129757271130206) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 774704907278172292) (lf 13087637548) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416622121) (lf 8117206978352254140424) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272597) (lf 129753378816036) (lf 6510272597) (lf 6510272597)) (lf 2056419)) (node (node (lf 51129505521677) (lf 1117024662070427760) (lf 51129505521677) (lf 51129505521677)) (node (lf 105016045559963) (lf 8191246156226359771144) (lf 105016045559963) (lf 105016045559963)) (node (lf 105785658228184424395685918) (lf 130852219371546) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 16980353213)) (node (node (lf 106113677910173) (lf 138550948364346) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221944865) (lf 108861046964236) (lf 35738221944865) (lf 35738221944865)) (node (lf 9003074083391570215076) (lf 122056797306916) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3359079) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 8855446056262632734764) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731087) (lf 8117414147233648443406) (lf 7449731087) (lf 7449731087)) (node (lf 110621361578709332567834702) (lf 8191345257408394657840) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 2080579607) (lf 15436177510) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827497320616) (lf 130851011411976) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6376087635) (lf 122057602613296) (lf 6376087635) (lf 6376087635)) (lf 16712114357)) (node (node (lf 990895282651873420) (lf 94568469331996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738221977645) (lf 7305550241306580729868) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690051105) (lf 8707854079378573721626) (lf 53332690051105) (lf 53332690051105)) (lf 1148555359906676926)) (node (node (lf 15235080355) (lf 123159530176596) (lf 15235080355) (lf 15235080355)) (node (lf 12953460897) (lf 8191237151226128269324) (lf 12953460897) (lf 12953460897)) (node (lf 16712081639) (lf 8117450188125295378468) (lf 16712081639) (lf 16712081639)) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 130304812884133) (lf 1117009269243183188) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839151123) (lf 8781650056275731136526) (lf 5839151123) (lf 5839151123)) (node (lf 62129856716849) (lf 8191345268403510935620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797321) (lf 1026927928699289640) (lf 2214797321) (lf 2214797321)) (node (lf 516135) (lf 7231862342004387381256) (lf 516135) (lf 516135)) (node (lf 68725987057755) (lf 120959567364166) (lf 68725987057755) (lf 68725987057755)) (lf 8389615675)) (node (node (lf 122606352326811) (lf 95668786282536) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472885) (lf 129751768203276) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101304993) (lf 130852622024736) (lf 15101304993) (lf 15101304993)) (lf 1144052860462170304)) (node (node (lf 125906229469349) (lf 7822176175558769311768) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 90169483231246) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117024664420122792) (lf 8781650068370359042084) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 7822131141761518780444) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 8117288046444081840142) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930661) (lf 130855037943876) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171595) (lf 3359103) (lf 1171595) (lf 1171595)) (node (lf 131403519221903) (lf 8117197971152999383048) (lf 131403519221903) (lf 131403519221903)) (node (lf 134155184283844) (lf 120957017227296) (lf 134155184283844) (lf 134155184283844)) (node (lf 16175177905) (lf 8781713150650979549278) (lf 16175177905) (lf 16175177905))) (node (node (lf 8043492070650799079562) (lf 131954818023491) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 8781442887394336833544) (lf 12416622761) (lf 12416622761)) (node (lf 1135028616763703452) (lf 7231862351899992031258) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 14020088513050138345532)) (node (node (lf 35736342749209) (lf 123156980039726) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575599) (lf 6493992581253686394892) (lf 12953575599) (lf 12953575599)) (node (lf 15369789605) (lf 8781587015776552484896) (lf 15369789605) (lf 15369789605)) (lf 3326221))) (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 8265096200508301541416) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925339) (lf 120955809267726) (lf 1925339) (lf 1925339)) (node (lf 1135037413930598572) (lf 8707709976285125509168) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961593105863866925062) (lf 13087752250) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62125695672361) (lf 84671522357256) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510272537) (lf 1605700) (lf 6510272537) (lf 6510272537)) (lf 2007157)) (node (node (lf 103914654638235) (lf 94568200896536) (lf 103914654638235) (lf 103914654638235)) (node (lf 137451705696443) (lf 8707854069482969071624) (lf 137451705696443) (lf 137451705696443)) (node (lf 140202833862815) (lf 8191147086930162090010) (lf 140202833862815) (lf 140202833862815)) (lf 9335178535360133824700)) (node (node (lf 106113677893785) (lf 125357211287616) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691323553) (lf 130851279847436) (lf 106115691323553) (lf 106115691323553)) (node (lf 1612349146650951718) (lf 7231916400593078714404) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3244321))) (node (node (node (lf 1543577607) (lf 3539303) (lf 1543577607) (lf 1543577607)) (node (lf 33538124849165) (lf 8265096203806836424750) (lf 33538124849165) (lf 33538124849165)) (node (lf 184724396580942) (lf 8707745986390446866446) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735727) (lf 8781650074967428808752) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671562903) (lf 16644595832) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564863656) (lf 6936669400828223897608) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967087323) (lf 108864268189756) (lf 14967087323) (lf 14967087323)) (lf 16443547861)) (node (node (lf 34636831121435) (lf 13423050780) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723839311901) (lf 8781289767206029213708) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321745) (lf 7231862355198526914592) (lf 6510321745) (lf 6510321745)) (lf 17114800353)) (node (node (lf 29140078370853) (lf 123159664394326) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 8191246158425383026700) (lf 680003) (lf 680003)) (node (lf 16711999657) (lf 7674737337554715590692) (lf 16711999657) (lf 16711999657)) (lf 3178801))) (node (node (node (lf 9740061028098481635332) (lf 3539315) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062952877965025444) (lf 1135030264822464608) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698602707) (lf 1261594) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792661942320) (lf 8781650085962545086532) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 87971199107208) (lf 1026927928967725100) (lf 87971199107208) (lf 87971199107208)) (node (lf 1515671) (lf 8707601867903835865096) (lf 1515671) (lf 1515671)) (node (lf 53332555767837) (lf 120960238452816) (lf 53332555767837) (lf 53332555767837)) (lf 16980599019)) (node (node (lf 122608365609119) (lf 123156577386536) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100905971869) (lf 6936669403027247153164) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181492323) (lf 8117360113933724549152) (lf 7181492323) (lf 7181492323)) (lf 1135043461647171776)) (node (node (lf 8412526040113757855906) (lf 8264916047727113371672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 107761669537806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 108863462883376) (lf 1925227) (lf 1925227)) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 900825489059872796) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399365) (lf 6493992582353198022670) (lf 14027399365) (lf 14027399365)) (node (lf 13429734148749317144620) (lf 129755660517446) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1206988890263601156) (lf 3539327) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1071961176731410598) (lf 78074452492296) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976631495) (lf 1343524) (lf 122609976631495) (lf 122609976631495)) (lf 16174948529)) (node (node (lf 1286173) (lf 1117009268907638868) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 8781496930589865377800) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 8781388854094412939290) (lf 69825498701911) (lf 69825498701911)) (lf 16980598973)) (node (node (lf 53328528777241) (lf 13423247412) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325087) (lf 7674584201973245181964) (lf 12819325087) (lf 12819325087)) (node (lf 15906676933) (lf 8707863089876363362336) (lf 15906676933) (lf 15906676933)) (lf 3260687))) (node (node (node (lf 2483134469) (lf 3211615) (lf 2483134469) (lf 2483134469)) (node (lf 11342749833) (lf 9297969755648862617644) (lf 11342749833) (lf 11342749833)) (node (lf 6376005711) (lf 7231916388498450808846) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574827) (lf 8191237171017337569328) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 86871016292486) (lf 1638595) (lf 86871016292486) (lf 86871016292486)) (node (lf 11216124826914795126824) (lf 96766150443016) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120868889) (lf 1818718) (lf 8120868889) (lf 8120868889)) (lf 8121131061)) (node (node (lf 121508719730843) (lf 13423018008) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 8781713103371979554824) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479638) (lf 7305793443383040573466) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 17114816751)) (node (node (lf 1008894837821505688) (lf 14228717652) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557171361) (lf 8191147079233580695564) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 8707655926492527198244) (lf 16040911015) (lf 16040911015)) (lf 3227941))) (node (node (node (lf 2617368583) (lf 3260781) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865974057410596) (lf 9150539925943575281722) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 184725470445649) (lf 8707754993589701623822) (lf 184725470445649) (lf 184725470445649)) (node (lf 1144046262788374758) (lf 8117459208518689669180) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14429642899) (lf 954870333587488792) (lf 14429642899) (lf 14429642899)) (node (lf 134702591025317) (lf 8191047997842755108872) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070931) (lf 129754989428796) (lf 14967070931) (lf 14967070931)) (lf 2039929)) (node (node (lf 34636696870927) (lf 136349911810076) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557187757) (lf 1146892) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025212113) (lf 8781388857392947822624) (lf 123710025212113) (lf 123710025212113)) (lf 16980582641)) (node (node (lf 88255274378863047984037892) (lf 136354475212896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 8191345237617185357836) (lf 1728707) (lf 1728707)) (node (lf 16711983305) (lf 8781541981979301953572) (lf 16711983305) (lf 16711983305)) (lf 3326257))) (node (node (node (lf 1188972293469052932) (lf 3424633) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8707709976289488437388) (lf 8855446078252865290324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 108861986488346) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 8781587036667273412678) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101165808427144) (lf 954858784151855150) (lf 101165808427144) (lf 101165808427144)) (node (lf 104465954029718) (lf 107761266884616) (lf 104465954029718) (lf 104465954029718)) (node (lf 12839366271999406669852) (lf 129757136912476) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114816731)) (node (node (lf 122606218043535) (lf 102266124582956) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401632412) (lf 8191048000041778364428) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504007331) (lf 7231970441589584003104) (lf 15504007331) (lf 15504007331)) (lf 3383707)) (node (node (lf 8412526040113757855876) (lf 900822190256504856) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027664488512300269574) (lf 122055320911886) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449960547) (lf 129754184122416) (lf 7449960547) (lf 7449960547)) (lf 3195205))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 7896161310237346398232) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575462789314) (lf 7231817309306648477710) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943843) (lf 129754989428796) (lf 16040943843) (lf 16040943843))) (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61027123585039) (lf 6051162634893771505672) (lf 61027123585039) (lf 61027123585039)) (node (lf 121510330785989) (lf 90170691190816) (lf 121510330785989) (lf 121510330785989)) (node (lf 16175194321) (lf 8781650087062056714310) (lf 16175194321) (lf 16175194321))) (node (node (lf 85232590831888008332066826) (lf 1080971125033140276) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543145) (lf 129751499767816) (lf 4362543145) (lf 4362543145)) (node (lf 121510733455517) (lf 87971265249306) (lf 121510733455517) (lf 121510733455517)) (lf 2072701)) (node (node (lf 8191210140627843104910) (lf 125355869110316) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523358271) (lf 7231844329804901122060) (lf 8523358271) (lf 8523358271)) (node (lf 55531981545509) (lf 8117450185926272122912) (lf 55531981545509) (lf 55531981545509)) (lf 3293449))) (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 10920724719606218129416) (lf 954873082769211422) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 745551) (lf 8707601871202370748430) (lf 745551) (lf 745551)) (node (lf 139104396091627) (lf 122060555403356) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85771370446980) (lf 11275427880) (lf 85771370446980) (lf 85771370446980)) (node (lf 1450033) (lf 6493893499862860808200) (lf 1450033) (lf 1450033)) (node (lf 118211594469526) (lf 114360215797796) (lf 118211594469526) (lf 118211594469526)) (lf 2056437)) (node (node (lf 51129237069837) (lf 1117018065000661092) (lf 51129237069837) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 8707745983091911983112) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664186958) (lf 120956614574106) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16980549821)) (node (node (lf 10625756967207516225560) (lf 116560715481146) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 96766418878476) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 108862657576996) (lf 134706081079461) (lf 134706081079461)) (lf 3162395))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1080973873275338796) (lf 1417261) (lf 1417261)) (node (lf 5302181903) (lf 8781442890692871716878) (lf 5302181903) (lf 5302181903)) (node (lf 69826438324327) (lf 8707755012281399296048) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783081) (lf 120955406614536) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794139) (lf 108863462883376) (lf 1794139) (lf 1794139)) (lf 16980582645)) (node (node (lf 990879889489084556) (lf 131951596797976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570860085) (lf 78074720927756) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 8707755000186771390490) (lf 1843297) (lf 1843297)) (lf 17114587327)) (node (node (lf 1335331) (lf 16644636792) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 8117414146134136815628) (lf 106115288670369) (lf 106115288670369)) (node (lf 16711999717) (lf 8707709969688055742500) (lf 16711999717) (lf 16711999717)) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (node (lf 130304812916909) (lf 963886881912307796) (lf 130304812916909) (lf 130304812916909)) (node (lf 16107962577) (lf 8707854072781503954958) (lf 16107962577) (lf 16107962577)) (node (lf 1974385) (lf 8707755023276515573828) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 878296495940796446) (lf 1253401) (lf 1253401)) (node (lf 134152768102564) (lf 90169080578056) (lf 134152768102564) (lf 134152768102564)) (node (lf 9224371956933029675162) (lf 122058944790596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056315)) (node (node (lf 88521357615255) (lf 131951999451166) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100906021021) (lf 114358605185036) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101321377) (lf 120957017227296) (lf 15101321377) (lf 15101321377)) (lf 16711950529)) (node (node (lf 99517413531813) (lf 138555109113976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463387459588) (lf 8781713105571002810380) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16174882985) (lf 8707854084876131860516) (lf 16174882985) (lf 16174882985)) (lf 3424567)))) (node (node (node (node (lf 286727) (lf 3342663) (lf 286727) (lf 286727)) (node (lf 11745419399) (lf 8265105198911463276568) (lf 11745419399) (lf 11745419399)) (node (lf 1035945575395639430) (lf 87970459942926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129722712165) (lf 120959433146436) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 122891) (lf 3441021) (lf 122891) (lf 122891)) (node (lf 131403519221927) (lf 7231754255613330292744) (lf 131403519221927) (lf 131403519221927)) (node (lf 134155184283858) (lf 107762877497376) (lf 134155184283858) (lf 134155184283858)) (node (lf 16175177937) (lf 8707863122861712195676) (lf 16175177937) (lf 16175177937))) (node (node (lf 102815008792731) (lf 1035935129564659776) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 8117360100739585015816) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520916) (lf 8707583863400931000346) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 14020088513050675347548)) (node (node (lf 18144022470681) (lf 105564793733166) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341871) (lf 8707583855704349605900) (lf 8523341871) (lf 8523341871)) (node (lf 13134604253569890156580) (lf 8117459193125526880288) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244301))) (node (node (node (lf 1597587) (lf 3178845) (lf 1597587) (lf 1597587)) (node (lf 11879653543) (lf 1008916278968844328) (lf 11879653543) (lf 11879653543)) (node (lf 12175328519692063621130) (lf 107761669537806) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1135039063399416036) (lf 130856782774366) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 13087653934) (lf 1171471) (lf 1171471)) (node (lf 62125695688745) (lf 8190993954647226564616) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120885333) (lf 130852890460196) (lf 8120885333) (lf 8120885333)) (lf 2056403)) (node (node (lf 51131384602653) (lf 1135039060579942512) (lf 51131384602653) (lf 51131384602653)) (node (lf 138001394393243) (lf 8781541966586139164680) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025195679) (lf 6936768489915630878746) (lf 123710025195679) (lf 123710025195679)) (lf 139104664527069)) (node (node (lf 123705863954589) (lf 13423345728) (lf 123705863954589) (lf 123705863954589)) (node (lf 11806208975238779568176) (lf 120955675049996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 129753378816036) (lf 1892455) (lf 1892455)) (lf 3490079))) (node (node (node (lf 882795696314450053) (lf 3408231) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 33538393350157) (lf 9150593961442522431532) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712209) (lf 7305793436785970806798) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 8707854091473201627184) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5838675991) (lf 15436636262) (lf 5838675991) (lf 5838675991)) (node (lf 1080961229026328744) (lf 6051225685288554807304) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8255168603) (lf 129754184122416) (lf 8255168603) (lf 8255168603)) (lf 16980549861)) (node (node (lf 990895282853224588) (lf 98966515908636) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723839311925) (lf 8117206980551277395980) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338129) (lf 8781641055673546145818) (lf 6510338129) (lf 6510338129)) (lf 17114833145)) (node (node (lf 124255955353763) (lf 131955623329876) (lf 124255955353763) (lf 124255955353763)) (node (lf 7121298999747529801888) (lf 8707745985290935238668) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175128777) (lf 8191237164420267802660) (lf 16175128777) (lf 16175128777)) (lf 3440943))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 1008923977697722454) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 8781713106670514438158) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 8707854102468317904964) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3825410057) (lf 878300894926897196) (lf 3825410057) (lf 3825410057)) (node (lf 1396149973103722518) (lf 7305649318299359805448) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 51133398294557) (lf 122059079008326) (lf 51133398294557) (lf 51133398294557)) (lf 8523833435)) (node (node (lf 88521357582479) (lf 98967321215016) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557073053) (lf 130851279847436) (lf 106115557073053) (lf 106115557073053)) (node (lf 15101206689) (lf 7231916398394055458848) (lf 15101206689) (lf 15101206689)) (lf 1144052860462039232)) (node (node (lf 99517413499013) (lf 7895963151853741735960) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276696404162) (lf 1163278) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1080990369708572840) (lf 8781713118765142343716) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 7895918118056491204636) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 8707583856803861233678) (lf 14027399367) (lf 14027399367)) (node (lf 62129722662957) (lf 114362497499206) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 131403384938639) (lf 8190984947447971807240) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 122056528871456) (lf 1761367) (lf 1761367)) (lf 132507057660081)) (node (node (lf 8043618172539944263818) (lf 963886881576763476) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 7231970428395444469768) (lf 12416622745) (lf 12416622745)) (node (lf 1135030266232471708) (lf 8117306067439661121562) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 14020088509751603462204)) (node (node (lf 53328528793625) (lf 131953073193006) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575583) (lf 6936714439023520940044) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 8191345248612301635616) (lf 130307497681093) (lf 130307497681093)) (lf 3162383))) (node (node (node (lf 872488965) (lf 3293533) (lf 872488965) (lf 872488965)) (node (lf 11879653541) (lf 8265105207707556298792) (lf 11879653541) (lf 11879653541)) (node (lf 1794187) (lf 122055320911886) (lf 1794187) (lf 1794187)) (node (lf 1135039063399366828) (lf 7305793455477668479024) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9961593105864873598986) (lf 13087801408) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 62126769446957) (lf 87970057289736) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120885273) (lf 1622086) (lf 8120885273) (lf 8120885273)) (lf 8389599349)) (node (node (lf 121506840682651) (lf 95667712540696) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004373065261210) (lf 8781641045777941495816) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140202699612375) (lf 8707655920994969059354) (lf 140202699612375) (lf 140202699612375)) (lf 2089087)) (node (node (lf 123708011454621) (lf 131954281152576) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575601) (lf 7231916387398939181068) (lf 12953575601) (lf 12953575601)) (node (lf 16040911075) (lf 7305703376888051138596) (lf 16040911075) (lf 16040911075)) (lf 3277089))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 9297996781644673400884) (lf 59927477723173) (lf 59927477723173)) (node (lf 184725470322766) (lf 8781532962685419290638) (lf 184725470322766) (lf 184725470322766)) (node (lf 131407411994799) (lf 7305793462074738245692) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10268893319) (lf 16912572540) (lf 10268893319) (lf 10268893319)) (node (lf 11363716799950966136868) (lf 7231817306008113594376) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832853203) (lf 114361826410556) (lf 14832853203) (lf 14832853203)) (lf 16443547829)) (node (node (lf 52229017165851) (lf 116558702215196) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570810925) (lf 84671790792716) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321697) (lf 7305649331493499338784) (lf 6510321697) (lf 6510321697)) (lf 17114800321)) (node (node (lf 55528357437477) (lf 136353804124246) (lf 55528357437477) (lf 55528357437477)) (node (lf 811075) (lf 8707754992490189996044) (lf 811075) (lf 811075)) (node (lf 15503794345) (lf 8117459195324550135844) (lf 15503794345) (lf 15503794345)) (lf 3211569))) (node (node (node (lf 1188963496369373188) (lf 3252619) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062946280693858444) (lf 1117024662405972080) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430134419) (lf 96767358402586) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527724592) (lf 8781713136357328388164) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 101165808427158) (lf 1080971124496269356) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564839) (lf 8781388844198808289288) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 129756331606096) (lf 68725987057693) (lf 68725987057693)) (lf 16980599003)) (node (node (lf 87421577519247) (lf 131952670539816) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905906333) (lf 7231817308207136849932) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 8191147090228696973344) (lf 15504023779) (lf 15504023779)) (lf 3195139)) (node (node (lf 8412490009117514285188) (lf 9150359763266782461976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 108861181181966) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449976939) (lf 114361021104176) (lf 7449976939) (lf 7449976939)) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 10920724719606218145828) (lf 954873082634993692) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 114912455598217) (lf 7231862345302922264590) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788193594314407980) (lf 130855172161606) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1206988891270258698) (lf 13087473688) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1071953480082833550) (lf 5682236760618164142088) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 118211661586583) (lf 96768029491236) (lf 118211661586583) (lf 118211661586583)) (lf 16174948529)) (node (node (lf 18143888236557) (lf 1008923970718318603) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711688377) (lf 7305793433487435923464) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 96767358402586) (lf 53332690001951) (lf 53332690001951)) (lf 139105067180253)) (node (node (lf 53330676293657) (lf 131953475846196) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114325179) (lf 8117306059743079727116) (lf 17114325179) (lf 17114325179)) (node (lf 15906676901) (lf 8781650066171335786528) (lf 15906676901) (lf 15906676901)) (lf 3293455))) (node (node (node (lf 4630618117) (lf 3244383) (lf 4630618117) (lf 4630618117)) (node (lf 12416589993) (lf 7084387488397454164012) (lf 12416589993) (lf 12416589993)) (node (lf 7449747535) (lf 7305703364793423233038) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929839) (lf 8707746005082144538672) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95667109314694) (lf 14228676692) (lf 95667109314694) (lf 95667109314694)) (node (lf 11216124835161333678124) (lf 103363220307976) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120967193) (lf 1933420) (lf 8120967193) (lf 8120967193)) (lf 8389566565)) (node (node (lf 103914654638221) (lf 116558433779736) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026805) (lf 78074720927756) (lf 35738222026805) (lf 35738222026805)) (node (lf 1008928926708973726) (lf 8117450182627737239578) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 17114816735)) (node (node (lf 8265006124671624773784) (lf 14362935382) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953559225) (lf 8707655913298387664908) (lf 12953559225) (lf 12953559225)) (node (lf 15503777959) (lf 8781442902787499622436) (lf 15503777959) (lf 15503777959)) (lf 3309861))) (node (node (node (lf 4764852231) (lf 3309933) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511141) (lf 954873085050912832) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353737) (lf 8781541969884674048014) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080995317913796782) (lf 8191246184813662093372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10671546503) (lf 963877532842246168) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460773) (lf 87970057289736) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846151899) (lf 130854501072956) (lf 16846151899) (lf 16846151899)) (lf 206716307144760)) (node (node (lf 52228882915343) (lf 138548935098396) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 96766418878476) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101321437) (lf 96767761055776) (lf 15101321437) (lf 15101321437)) (lf 16980582625)) (node (node (lf 88255274414894044026257412) (lf 138553498501216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1859779) (lf 8707854071681992327180) (lf 1859779) (lf 1859779)) (node (lf 16711983273) (lf 8117504231320823922724) (lf 16711983273) (lf 16711983273)) (lf 3391797))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 9150593983432754987092) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 120956614574106) (lf 5704933445) (lf 5704933445)) (node (lf 132507192107185) (lf 8191345269503022563398) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 1035935128356700206) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 108860778528776) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 130856648556636) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17114816699)) (node (node (lf 122608365592719) (lf 105564659515436) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808193998979228) (lf 6051252709085342334988) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15772442787) (lf 7305757417884556427296) (lf 15772442787) (lf 15772442787)) (lf 3178761)) (node (node (lf 1368103) (lf 954873082366558232) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 129751902421006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255299691) (lf 130853695766576) (lf 8255299691) (lf 8255299691)) (lf 3227973))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 15503532199) (lf 8265096191712208519192) (lf 15503532199) (lf 15503532199)) (node (lf 963880284776317062) (lf 7305604285601620901902) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16846282987) (lf 130854501072956) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502150) (lf 3375485) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142112670088899641358) (lf 76974940848136) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 134705007206597) (lf 1310752) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194289) (lf 8781713137456840015942) (lf 16175194289) (lf 16175194289))) (node (node (lf 85232590957989897477251082) (lf 1116999922052169780) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543129) (lf 130851011411976) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 6936696432321592819738) (lf 139103322218709) (lf 139103322218709)) (lf 68727732019293)) (node (node (lf 8191210140627843072142) (lf 131952938975276) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228341791) (lf 7305631306099873546252) (lf 4228341791) (lf 4228341791)) (node (lf 64328745918533) (lf 8191237162221244547104) (lf 64328745918533) (lf 64328745918533)) (lf 3326217))) (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 97318121824421) (lf 9150539910550412492830) (lf 97318121824421) (lf 97318121824421)) (node (lf 876623) (lf 8781388847497343172622) (lf 876623) (lf 876623)) (node (lf 130307900350637) (lf 129757136912476) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 94567463469188) (lf 13087604776) (lf 94567463469188) (lf 94567463469188)) (node (lf 26941189365801) (lf 6936615357632695353352) (lf 26941189365801) (lf 26941189365801)) (node (lf 122060220711062) (lf 120957285662756) (lf 122060220711062) (lf 122060220711062)) (lf 2007267)) (node (node (lf 51131384569883) (lf 1135032463510175844) (lf 51131384569883) (lf 51131384569883)) (node (lf 1414197357364871227) (lf 8781532959386884407304) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 105784551419033653416149022) (lf 122056126218266) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980484317)) (node (node (lf 10625756967207516209176) (lf 123157785346106) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738356260897) (lf 103363488743436) (lf 35738356260897) (lf 35738356260897)) (node (lf 130307497435301) (lf 114360215797796) (lf 130307497435301) (lf 130307497435301)) (lf 3195163))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 8265096202707324796972) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449862223) (lf 7231970431693979353102) (lf 7449862223) (lf 7449862223)) (node (lf 61030076833839) (lf 8781541988576371720240) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 15301959780) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 122054918258696) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376104027) (lf 114361021104176) (lf 6376104027) (lf 6376104027)) (lf 16712114405)) (node (node (lf 990895282853224602) (lf 136349643374616) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064438813) (lf 6493893502061884063756) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338141) (lf 8707800036183045177370) (lf 6510338141) (lf 6510338141)) (lf 140204578824415)) (node (node (lf 11208532131) (lf 16913072252) (lf 11208532131) (lf 11208532131)) (node (lf 12953526449) (lf 7305793435686459179020) (lf 12953526449) (lf 12953526449)) (node (lf 15504023753) (lf 8781496945983028166692) (lf 15504023753) (lf 15504023753)) (lf 3522857))) (node (node (node (lf 10134610055) (lf 3342703) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 1008922878186094676) (lf 130304007577741) (lf 130304007577741)) (node (lf 131956429430984) (lf 8781641049076476379150) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946257) (lf 8781541999571487998020) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677910025) (lf 878296496611885096) (lf 1677910025) (lf 1677910025)) (node (lf 134153036538020) (lf 6493992579054663139336) (lf 134153036538020) (lf 134153036538020)) (node (lf 1810525) (lf 129755526299716) (lf 1810525) (lf 1810525)) (lf 8523849851)) (node (node (lf 88521357615247) (lf 136350046027806) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557138605) (lf 120955675049996) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101305041) (lf 122056528871456) (lf 15101305041) (lf 15101305041)) (lf 16175079617)) (node (node (lf 95119098552453) (lf 5829873772398985314328) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459221259480481796) (lf 84671925010446) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16711753897) (lf 8781641061171104284708) (lf 16711753897) (lf 16711753897)) (lf 3473719)))) (node (node (node (node (lf 548871) (lf 3162443) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 9150548914451132366872) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614661) (lf 6936696425724523053070) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930667) (lf 122058944790596) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 221195) (lf 3473789) (lf 221195) (lf 221195)) (node (lf 105015240155279) (lf 7305541231908302716936) (lf 105015240155279) (lf 105015240155279)) (node (lf 134154714497220) (lf 108862389141536) (lf 134154714497220) (lf 134154714497220)) (node (lf 16175177905) (lf 8781650099156684619868) (lf 16175177905) (lf 16175177905))) (node (node (lf 120407194837147) (lf 1080971125838446656) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 8191147077034557440008) (lf 8120639513) (lf 8120639513)) (node (lf 1008927827197329564) (lf 90170288537626) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 14020088513050675347516)) (node (node (lf 35736342749213) (lf 13423198254) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341855) (lf 8781370831999322030092) (lf 8523341855) (lf 8523341855)) (node (lf 15906676963) (lf 8191246169420499304480) (lf 15906676963) (lf 15906676963)) (lf 3260685))) (node (node (node (lf 1597603) (lf 3195229) (lf 1597603) (lf 1597603)) (node (lf 11342766217) (lf 1080973873006903336) (lf 11342766217) (lf 11342766217)) (node (lf 1794243) (lf 108861181181966) (lf 1794243) (lf 1794243)) (node (lf 1080994218402152620) (lf 7231970450385677025328) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9961448981879698046982) (lf 13087703092) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62126769446959) (lf 8707502788712033533960) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167513) (lf 1441840) (lf 5839167513) (lf 5839167513)) (lf 1859795)) (node (node (lf 51131384569869) (lf 85772107743256) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001528610971) (lf 8117504215927661133832) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202833862871) (lf 7305703371390492999706) (lf 140202833862871) (lf 140202833862871)) (lf 139104664527037)) (node (node (lf 106113677910169) (lf 116561118134336) (lf 106113677910169) (lf 106113677910169)) (node (lf 11806208975238511067168) (lf 122055186694156) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1612349146651181094) (lf 130852890460196) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3178785))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 954873083842953262) (lf 59927477755949) (lf 59927477755949)) (node (lf 62128917192783) (lf 8117450176030667472910) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567638062) (lf 8781641067768174051376) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5838725143) (lf 16107044931) (lf 5838725143) (lf 5838725143)) (node (lf 1080969475564880044) (lf 84671522357256) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376087579) (lf 130853695766576) (lf 6376087579) (lf 6376087579)) (lf 16980549845)) (node (node (lf 1302559) (lf 102265050841116) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 8190993956846249820172) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510338081) (lf 8707863086577828479002) (lf 6510338081) (lf 6510338081)) (lf 17114833121)) (node (node (lf 1351717) (lf 136353669906516) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 8781532961585907662860) (lf 565315) (lf 565315)) (node (lf 16175128745) (lf 8707745998485074772004) (lf 16175128745) (lf 16175128745)) (lf 3506479))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884109) (lf 1080981571735781462) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698586323) (lf 87971265249306) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792662171728) (lf 8781641078763290329156) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 88520954929289) (lf 878304193461829676) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564857) (lf 8117306057544056471560) (lf 1564857) (lf 1564857)) (node (lf 68725718605853) (lf 129755660517446) (lf 68725718605853) (lf 68725718605853)) (lf 8523833403)) (node (node (lf 105014166282383) (lf 105564391079976) (lf 105014166282383) (lf 105014166282383)) (node (lf 103915996946589) (lf 5903651734897633214476) (lf 103915996946589) (lf 103915996946589)) (node (lf 1013431976714698912) (lf 7305703374689027883040) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1144052859925168320)) (node (node (lf 125906229502117) (lf 8264898033328603856920) (lf 125906229502117) (lf 125906229502117)) (node (lf 954873085387358340) (lf 96766553096206) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1117024664419893416) (lf 103365904662576) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3293515) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 9150296715071022415900) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 8781370833098833657870) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930605) (lf 120959567364166) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 8707493781512778776584) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839151175) (lf 129753110380576) (lf 5839151175) (lf 5839151175)) (lf 1974481)) (node (node (lf 8043618171440365453450) (lf 1008922877850550356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 7305757404690416893960) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 8191093043734633545754) (lf 1826911) (lf 1826911)) (lf 16980599021)) (node (node (lf 53330676293663) (lf 102266661453876) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114341567) (lf 7231862344203410636812) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681061) (lf 8707854082677108604960) (lf 130307497681061) (lf 130307497681061)) (lf 3211535))) (node (node (node (lf 2483101701) (lf 3342685) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 6862999537914772619308) (lf 101716168319113) (lf 101716168319113)) (node (lf 128657491771530) (lf 129751902421006) (lf 128657491771530) (lf 128657491771530)) (node (lf 1957999) (lf 7674728336952530599984) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044522893318) (lf 1638411) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 62126769446953) (lf 90169080578056) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967253) (lf 1704016) (lf 8120967253) (lf 8120967253)) (lf 8121131109)) (node (node (lf 103914386186381) (lf 98966247473176) (lf 103914386186381) (lf 103914386186381)) (node (lf 137451571470490) (lf 8707863076682223829000) (lf 137451571470490) (lf 137451571470490)) (node (lf 122610245099679) (lf 7231970438291049119770) (lf 122610245099679) (lf 122610245099679)) (lf 1720444884832075838)) (node (node (lf 123708011454617) (lf 136352327729216) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575585) (lf 7305703363693911605260) (lf 12953575585) (lf 12953575585)) (node (lf 15504007367) (lf 8117360116132747804708) (lf 15504007367) (lf 15504007367)) (lf 3326241))) (node (node (node (lf 4764803079) (lf 3195245) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 1008916279774150708) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271053890756686) (lf 8117459183229922230286) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140203773485231) (lf 8117450201319434911804) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429659287) (lf 16913031292) (lf 14429659287) (lf 14429659287)) (node (lf 1387172460931514421) (lf 7305604282303086018568) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16846135515) (lf 120958896275516) (lf 16846135515) (lf 16846135515)) (lf 16443416757)) (node (node (lf 18144022421519) (lf 123155772080156) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 87970325725196) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555735073) (lf 8117306070738196004896) (lf 53332555735073) (lf 53332555735073)) (lf 17114734817)) (node (node (lf 55528894308389) (lf 125359358771296) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 8781541968785162420236) (lf 1614019) (lf 1614019)) (node (lf 16175112393) (lf 8191246171619522560036) (lf 16175112393) (lf 16175112393)) (lf 3244337))) (node (node (node (lf 1188972292462395396) (lf 3375481) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1062952877965025420) (lf 8265105231896812109908) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698569875) (lf 103364428267546) (lf 14698569875) (lf 14698569875)) (node (lf 16175194349) (lf 8191291226307494019142) (lf 16175194349) (lf 16175194349))) (node (node (lf 101165338640520) (lf 1116999921515298860) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564823) (lf 96766150443016) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 130855843250256) (lf 68725718556701) (lf 68725718556701)) (lf 16980598971)) (node (node (lf 105014032031887) (lf 136350717116456) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697964) (lf 7305604284502109274124) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789603) (lf 8707655924293503942688) (lf 15369789603) (lf 15369789603)) (lf 3252619)) (node (node (lf 8412526037914533249156) (lf 900818891721572376) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 114358739402766) (lf 1630279) (lf 1630279)) (node (lf 7315742819) (lf 120958090969136) (lf 7315742819) (lf 7315742819)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 10920688686960707141640) (lf 1135017067730141212) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 13490495625) (lf 7305649321597894688782) (lf 13490495625) (lf 13490495625)) (node (lf 13429788191944845590572) (lf 120960238452816) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997285959254020) (lf 13087506460) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176731410574) (lf 5903597689503081414664) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609976533143) (lf 103365099356196) (lf 122609976533143) (lf 122609976533143)) (lf 1007733)) (node (node (lf 33537319477275) (lf 1080981571400237142) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416524441) (lf 7674728314962298044424) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 107762474844186) (lf 69825498701855) (lf 69825498701855)) (lf 139105067180221)) (node (node (lf 10625612834976808796184) (lf 138550545711156) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819226783) (lf 8191093036038052151308) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 96768029491236) (lf 16443547845) (lf 16443547845)) (lf 3326223))) (node (node (node (lf 4630814725) (lf 3277151) (lf 4630814725) (lf 4630814725)) (node (lf 11879653513) (lf 9297996777246626889772) (lf 11879653513) (lf 11879653513)) (node (lf 5436465167) (lf 8117360104038119899150) (lf 5436465167) (lf 5436465167)) (node (lf 69826572574823) (lf 8781532981377116962864) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 95668115988618) (lf 14362894422) (lf 95668115988618) (lf 95668115988618)) (node (lf 11216124835161333661736) (lf 107761266884616) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1549291054145634328) (lf 1949806) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 8389566549)) (node (node (lf 121506840682637) (lf 117657945423896) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026797) (lf 5682236762817187397644) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144037465621479582) (lf 8191237158922709663770) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 17114816703)) (node (node (lf 1008911880453079196) (lf 15034024032) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557105825) (lf 8781442889593360089100) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143526599) (lf 7231970443788607258660) (lf 131407143526599) (lf 131407143526599)) (lf 3375401))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 97318390243469) (lf 1080973874617516096) (lf 97318390243469) (lf 97318390243469)) (node (lf 131956429430984) (lf 8707800029585975410702) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788374702) (lf 8781541995173441486908) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14429708439) (lf 1008913529116033048) (lf 14429708439) (lf 14429708439)) (node (lf 103366442524836) (lf 6936696422425988169736) (lf 103366442524836) (lf 103366442524836)) (node (lf 14967070875) (lf 108864805060676) (lf 14967070875) (lf 14967070875)) (lf 2040053)) (node (node (lf 52228882882575) (lf 92369580261406) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021045) (lf 103363488743436) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212065) (lf 103364830920736) (lf 123710025212065) (lf 123710025212065)) (lf 16980582593)) (node (node (lf 95119098552483) (lf 131956831289446) (lf 95119098552483) (lf 95119098552483)) (node (lf 1613893) (lf 8781641047976964751372) (lf 1613893) (lf 1613893)) (node (lf 15369576617) (lf 8707800041680603316260) (lf 15369576617) (lf 15369576617)) (lf 3473717))) (node (node (node (lf 756688309476966532) (lf 3473785) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189316623) (lf 9150593984532266614870) (lf 26941189316623) (lf 26941189316623)) (node (lf 51132995625029) (lf 122056126218266) (lf 51132995625029) (lf 51132995625029)) (node (lf 1974511) (lf 8707854103567829532742) (lf 1974511) (lf 1974511))) (node (node (lf 32437673631771) (lf 878307492533633076) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 114358336749576) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 129757271130206) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16846250171)) (node (node (lf 7010483411371519295630) (lf 13423181868) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362592315) (lf 87970325725196) (lf 4362592315) (lf 4362592315)) (node (lf 8634112179769926238370) (lf 8117414157129253093408) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211529)) (node (node (lf 3154452519) (lf 1008916277895102488) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 130851414065166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 107764756545596) (lf 16040960235) (lf 16040960235)) (lf 3260741))))))
set_option maxRecDepth 524288 in
private def p34931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40342b38fc4a04f1e2c442877f1a153f1665a900d203e11042218f691a01342e075807496f302447e24b6f96de04a408f812d16f12dbe685812f024e2dba685cb890246342a73dce7b1f5d216e21384250e16216a812c0bf0ca614fa811c5611ed140863da819ea03f403480ec5610d2e119280dc3ab0579213e43e884e8fb71fbc3ed501988da1ac280bc0eb034940562dd90138dc60bea42dc85b0c39404633f82fb0dc61daa437c86f0d45211601181f48f5b21143d6500f84fa053c7eb500d996a10e465b500b89162732804c55509f5401e0698f7aa00b03ac03c500382aa40062a78fff81d606827fec4fb1f4b3ee440e485790ae221440e4781807a3e9404d407b90ea1e0403cc07b000201e27fdc04f00ed3fe620d8fe49fef120479e4ff585ee0f323ebc2bf0f0221d43eb4ff3890e12147ee4ff18f1e3fbe3da81a69cf71d0473d4fed8d02117a7f5c0df09493fa6102829a9fcf1fec3d84fe58d2e117a7f1c05f1de13d962698f649fc3017c02080829fbf20943dbc7ef0f6d3f7630386050d613f6e02780749fb305c47c74fd7812602fa7eac3ab03453cee7c482fb0dc61dca73dcf3b0a7539de7428e7b088e39da742c43d08763a127c7c5651f1d1d263a4853e9fa71d0432f4fd18dee0cca7e7c3dd0d613f3602080a49f970c6c1e64fc98ada3da27e3c56d08c93f1605280a9008e09ca7e1c6ff06653f062b084649f7f1fbc3c94fbd887e2fd27ddc67f0e76197a3dac8630f693ee6442882e8fcb1f941764fb781263e8c00a80ba9f6b156422d485b90b63ece77084fc9f63134c29f4faf89a61d042ae853e9f4f02447d34fad87ae01242d083f09f57024c7d34fa9806a3e6a7d3c05f01753e963c987ef104a116a7d1c0931f4304fc0524f9f806a026a7cec7d910453e6e2138f868f4b02643c4878b110622143d2877f020a002c03b4f998dc21ac27cbc03500ed1ea643187a89f2b15645c24f938aa63e462ac8d849f1f1d0429f471b8e361c943584f8d80ca104c2044f879f0e026a7c5c85d10693e261db83c905f53e1e755861c9f0b154c2ac8d949f0716e420884089f031dcc329876c9eff154c62747d990821f627bec1710a7902ae013801901553dee0418081063e03d27bcc16d02de0bea7bbc20103cd3dd62ab845a90bb210442e4f7380960fca7b8c4330a793dbe06d84a29edb1b9c32187369ed70c541714f698d0a11927b3c0750f2b1e54441877c9ecb157c2884f6380a23d8604d878b110a1dfc03a4819903210b27afc3cf007a114c1f28f5d8ff620727adc03d1eb3026c7abc4531eab1e4c3f788249ea70e6c1984f5180ee3c7e43a878091273c7c4494f4f910a215a798c09501263cc27a6c0d301e93d2e07f83289e930bcc177817e9e8f22544494f45899e05740824f438f2e1fee44287fa9e831b247824f3f9d5a1e2279ec3cf1e6b00f479a80989e77037c79cc46d09493cde1e7809b1e6b0f94799c7930fde200a798c39f05320be40bf4f2f901221d43cc4f2d9072220c40d47f58fea1fdc44847eb912a1faa795c12518f13ca62c786b085af061416b4f278b6a1ac2792c3a10cb93afe10e82ed1d7e1efa78ec39d1e390dae1b583111e471b441714f2182ba31ba78fc89510ed1f1643687c49e3b025437e833896e32dfc5d6812116e13c6e3f9887b90fa21ea78cc7c510da21fa78bc31105c506163ee88788303060417b81849e2b0684789c78b1e1722143d848518746214263bcc77024a335a3bcc7790fe9214604a809301be3c2a3f0c86d10a11f7644587dc8ef71dec3f082ec8f8721f43e1484b912a212a435c86d10d53c460958c6e9e1f1b541724f0d824a04746494f0b8a720622784c6fd0d613c1e6fd825717493a9e375832693eb1bf4753429f909622543df429d853a0bd414f49f193ea12dc4f84211838e0842782c46d091d3c0e26c81129e03035c77fc46d09453bf636787329df70e041d78ef985da3afc3f84ef78d4a1ab424640fb89022fe2079c0fb05e603ca77ac13f00920292779c0471dc90ed61e383b505f5029e048826d008e029a42cc8590ffb21d43fe48278ff622144134a1180920fc2204c3d90811124e0488049014d122e24586a90925283e35286ad0911283612f80a6941728345058a0f09562842506ca05141a12b45034a05896212dc5024ef1812602f2777c5630a813bb601d824901363bae15d8ee98f1622143ea4ee7812602ec05e80830102037c1cf831f1d513b9604880a68eef026c3c687770ffa0f9a771c78f1dc3218c4194edf879e16241f34edd879e162401f83e69db717fc21b4ed98d2a119276bc8010f7b21043de4ed589b61ac2769c2811d8d3b4626f84368f7700ec3dd809a9d9f1a04231409b8116026a766c68d0c5d3b2e01f8ec98432015c03b4ec7811a02ca762c02300363b0e11f8082900b220c4024ec18cd2186a75fc8950fc13af613e866505993aee11980829d7301740594eb78476020a75ac67b08c53ace3c48eb191061e52757c0ef05f53ab644187a49d57217442087908f77076c3c688750f753aa610382fa9d4f0e7419c4ea5873a1bf419a4ea3863606cc07a4ea18706065c1d74e9f8cb23a7610785c09d37190410182889d3315c42c54e97847a08b417d4e9580da103217fc2ff067a0eb20f3c5710b5d077e0ef81e7006127e617f830713f1) (ReplayFast.packedGroup 6 0x438e2c5884910210bb63f082eca1c33de405d8fd700ce0a3c17d50df8176437603382faa1b717fc86cc67d0c5d428e22590a2a1af17fc33b862ea0cf419c1f250d58dae3daa869c4c709f53abe0788eaea15f131c85750d19f7e0262867c3e5219b20143fc50cb807a41040ea83e6a193149c863c83f10154316402877ca1871a3c2cd862ea18300e43fe9090a17f011c12f80a2a17b08ec03f50bb88e203227c7c67f1f1e1d0485050b98e8214ea85bc0d901ba00c285aceb101611ea63d4879b016142ce10982d082d305a408b83331fa21ab4352848f0a2542c62dc8404a15f151c27d50ad88f60fd2855d06707cd42a63be880507f5415e82b807ea14f1a6412f823505a5429602480a4a147014476950a18866196a84fc27905a542763a5876aa0e30724838509b879606e284cc3cb0381425e423884ca12b08fc16843ff892a0ffa849c03d212312041f2508f87961a1c168508d8fda226a845c61d085213f2844c4df1f1d421e3a0876ea10b011403284130105420e75684c921060412084cead09920424841c0110f4542060288074a0bb0ecc82e507f806a026283ec2931de141ee01e83e4a0f3126473b50778b72197283ac051016141ce1288f9ea0e3164c2da857ea0df0a4c7eb505380a23b1a825c06b01813fde04d80011d8d3eee37e839d06653ea61408eb890df05744378f45801602c279ec5f50502193a79ac24505a53b9e2dc84089d0b01ac7c14e7780ba0fea506c06b0175281602887891d623b1a44ac03520a5222e02f8ee69113022c79a48858872412a441c43908a921f60458ff690eb09447d4487381163cf23bbc3cf0eed21c63038fba90df023c7a2486d8dae123a431c0911419218625e8a0487cb0f3c1f243e9879e0fa21f1c3cf07c50f9e1e783e687ff0f441ff4109811e0422083c08f020d0fe61e883f887fb0f441fe4105811e041205ac08d016902be04680ae816f023405b40b1811a02c21fdc3d107f50bfe1bf82fe8133022c04c409d8116027204fc08b013d1fde73b87ef88723a123f6c7f70fd91f463fb87d08f8f1fdc3e347e590fa1f923cfc7ef0f3d1f9e44287e68027221400947b9910a1ee2424c86d1091211e445886e8eeb222c3ba483991162222415c88b108d1f2644587c88187225406147cb912a1f2a414c8631055205e43a8828901321d440447a391061e8a40ac88310c1204e44188388d4721cc351481190e21a8a216c8150859203e409842c8fcf204421647e3902e10b23d1c80f08590bb63f382ec8f431f8c17640c38f42030a3bac7a30185004e3ba8012a0db04c40524eb9888a023475c506b808a0fc27b6c38d1ed93dbe23a8f6e9ee70f5c7b94f03812a3c0a08ac0950229044604a8110822f025408b4119812a0462206c3d9081910161ec84048183024c0604e9587b23a524fcc30913f1044e04a811288f30f6c23c40a9812202a2051c0910145102e1ec840a880f0f64203457f87ba15fa1f6c3d707d90fd61eb83f487e70f5c1f943f187ae0fc205dc0930175029604880a48b530f5c2d44a1187ae2842834c47b0a1d20fe431883ea0cf1fec3bf50658b6e1ac22d4c04b090e16a41fa503789ae40da831c499085a0fec4088885100d4186145821090cb0a2c17d48419082219282fc5910b3e1ac27bec4d30abe3df282ec3c520ad02ce02e808d07a21dfc3cb880700ea01dc05880b307f603341c581ff20a51dde01e82570b121dda0ddc08d0efe1e5c03a80b101ca053c0dd505780c2415a82dc3b305220b4282cc5ad0bd9412e045904aa0af018c17d4fa181223e8282ac5f50c9d414e7cb807506163afa828c4d30abe14f214fc29f0439413e42c861a9f9b024409f8fcca09b12bc03a5049807a4122825c03520911e1e3f787869deb024477a504981321e4e3c987ef104a1152823c2571b41022611f8087810e005404450458ace1192821c70b09f9410602b8f96a07f03ac2aa81a6a07b015c68541fb84720bea0f9c1fb003607ca05ec09300d20a5405e503b8d9a1cca81cc17505f540de26a86b09d1300f43bb4e779cee11042218e88a06b3a742f550339fba196a7c5cf8b0c3d3c2e12082fa817f02fc65b47e985da1fdc3f440bf817e10e468347a7910a1e9a417c1a71e1620ba7e2c5f10bde15d42e04d7f8dbe1dca69cc4230bd9341e3368cee87df0f5c1f74b798126137c0bc8b7896e7341c5c18b7302422f12683cd07023a04ac69c4d079afe049468340bf817e32d42208fc519b140c63bf878b910a1e2a817c31f05f540b61ed8436a0570944702502587ae012c1f84fc5817e403465a90230886337205fccb5088a110405f8fc517f520ce41988630ffd407e269850e9f8b32d42228443201a02fc8118bfe96f3044c01080ba817f40345bc8cb5017e11042218fc91a013bbe385861c8f4b00d43d240bfa01a2de4049856302e202fc05d806708ca3f14812865309b612947774fc596f2024c0b880bb00ce01a405f8fab201a2de42b182a51f12070407b82ef05353da62c081f69b3b158c2324b799f8a407c65a8441054a367408d8f69025204b45bc8bda9ed3046c6ca812f16f22e2a6ced01f196a1104715900d196a1104221901f1f8a093c6ce854510b638926cecd9d08ca093c3428f691d1d40a63a182970cbd3da62aa885a9b3b36546ce8d9b049e216c2a28f689f8b)) (q (ReplayFast.packedGroup 6 0xf490952799dc2140293bc041230149d60a18263015149ce26f816b0a7949c641984fea2d3110424c9168a4df1204936c3e5106613ea935c3bf037149a60b380baa4cf059c7d5526585163aba931cf5508ad05a60b48112912b00d4028905301623e5c03a838b01960a9c0ff8894a4c30004058525f80ae0fea92ec5530902114c92dcf5d07c9496601e8098a4af080411052558062082417d46f58de61bd421b438d871a1cda14bc29702de3f5a929c41900ca3b9a928c13f0a1d3a261e78e888ad315a4232524f8d7e13dc388524d80d63bc2925c6e70e6d49261b98f6aa48f3cb42925245884e207c22a52438cda220a920c43f08aa47a4763523f8bfe18c28e3c68d08bd454e046815d099e471c0584edf8f1a1e2c3fe8edf22a60f9a91ec4d3086d48ee01d8257013548e60008098a46f19f432e5235a3b6220a8ecc12b23b2478a919c3a30e9548c623c911c90c7011c431515380ae1dfc403807500ee0ff41859152a44b0874912858aa45f05c40e050fb8d0643ea916c4d30a7948ae219862ea453136428752279d32489641587c0a44710cc287522180ce0ed290fc6dd1e360eb290ec55d2171486e8f48452a40b1a3c02482670b36481290cc5592412342a90bd2151eaa478a90ac035242704ac04c52119e3e40f28fac03523e9483e21c920d8ab2482e81e9209a3be114a903c13f2269481605183f50a1618d2901c4d9022d42d685a877ca40310b477084f8a23b18d431786f3223947fe2cd90d6a3fb05c405d517ba15e131c8bd51fb879605c40df51f98e4e15ac28884330c5947de3578608a3eb026c8f7c78b23de207422951f38c06180424391f1890a1ac28f7c0570f121e344028f1f00ea12cc1fd51ed87960b4a8f5d0b51035479621f91e508a547a63cf8824a3cf1e8c40d51e590363ac483a51e38aae114a8f0c81b08a1477e3c388248eeb004c3ba87a0a3bb1c9c2864c49887e31228edc809103d47667aa8098a3af3e9428051d5910639767aa809a9c6313243f34c49887210ec21e8d7d1cbe38c46248e5d23a705c483747d39d621f4a8e8c55d0a21473e18a80f4a39b3ac48d451cb807242428e4c5ff0cbd471e3cf8818a38b3d0c1f3519b8daa466a8e1c3e71002200c3de878703b647060068076a37f10447d6518d890246328dec7050c650cd637b8334a37700dc85451b98932149a76bced703b546de01c91b5890215ec41983e4a367084c16651b190ca46be0bd80baa35b15d435851ab807e16241f451a980ba111405851a79012203a8d2c82d0af5468e770857aa34315ec41688311d5a1ff4082800507c9467e2a781590892017424c8527108646763cf9142a33707bc170500981d64022898c41f226146663a0865aa32f3e9c1cf8fe2a32b05f47d351938a4e12542035191850202d27e8c1171fa2044a8c6d18d07c9222e03284091116101a769c44b1da5463e09c80a4a31b20cc869518b86061b728c4c2f9053545768ae8f02a30f144428786cf0de61ac28c2c1791f4d460e41c870ea303099c772465585a20c8c32a85ee9df33be41d6517f88da12328becef70c11165627184e10b293f0e1eb809102f2137c05d8fd7086e00841478fc3023116562ca85a30d6145ee770842ca2f3434c8a191778f3e20da8bac151089602d432688410f39401e8038080a2e712ac1fd517182a241d2804c051229515ee24090088417082c2bd81cca2df1624760516d81be129a760c5f51d81209e1f28827097d3c2e1178f0aa2d7111c3d15169823a133c0aa8527107620f43d38809020a002c1fd4865817621947785167a246027a896c12b22590a5614a829705f5459625781a0a2c705ec0be82fa90cb0e7c4324ebb8086017c75d516188ea1292869c54b21a5457e8ad903ca15340f402b8441093242a28aec177086e3f0c08b515b8efe1e2c83f5159893611e2351c7ed0d45455e0aa84cf0209455603482faa07305dc81c515384020a7c7bb51519f76150a813c051204d1ea626481510f520412896c3d12259453e01181f6a29b0f6476d514b82b2153c8a1914983421ed43cd51478efa3ac48a1514580de0bea8a1c44902b202c2759c05d088a054408e80b11d6602628a0c5ff1da302547684fd187363f4286cc5a721b144fe0759080a27b448c04c513b8082029289cc26d226f011c051513584ce02a2205c5bd081544ce124809aa263166c8355121a2423ae285ec043217944be36582e2a25b1204444512b82e23eaa894c0bd1ef23eaa893c56b0a21449604d91239e660f9a890c7970f16026a88fc603223b1804358511b87fa09f42d6865ca2331c1427c5117901220c288ac49907f5444e81b86b10c0610da888c58107cd443e1eb8436a21b084c03b50778bfe19dc83b510ba1461e5403950f3889243ca883d1070d6144260e491078b6e15fa015c02b03e944162d39024a1eb092410c90f52081440e18b82e2a2030ff47978eb8a0cf419c03a50ff84920864818cf9f20623e5a87ec4e10d6143ee8378293017a05bc0b68f791d2e0f1416850f9909a20ac2c5502d8c5a1cb438e9037205a1ac287bc3991fa143662ff826121b143d68188f9ea197432c7cf50f382ba02c2878c499137943be7598eb8a1db1c8435850eb8e4e18b2874c2670925439e02585a707e943963b987710de21d2a1cec39d0dfa1d2a794c5991e51) (q (ReplayFast.packedGroup 6 0x478a9fcc47b20f54fde34d8466a7eb11b425053e780be3eac022841d08c206c4040516b898e45aa87bc689083a118a846c05f20f90d8e1b190f6864f0e243778327211a1cda0c2d3e7030a462a88ac4412229195e32b843696e71bac388470f8d7a1bac309870e96df2dbc5b941e7840619040f353f38d6e4fc618686dc8313037c0c453ef860a4fb635d921ea7d70e6414c53e98d6a1b729f3c6bb05a94f9636882e0a7c7095c6d353e182824f5a9efc39906714f767a38736a7b73d7422b53d98a26160423d83e8a7af1cac28853d58dde1ce28adc03500a2456c03b53d38dae3c129e8c3130daa07ac17253cf8b0244f29e6c05900b61f929e5c3170d960b8288dc44522351f363f287cd05113c5e36b8f16a7931a4c9e3c7290c614f163988630a7871ff440753c187b20f6c97848c3918a230c01853bf8cd6116a9dec02101750a8610782a0a7771d140b9853ea6f34de429348438f3e210a9dccfb909f91f4e05a87d3057946e626391b8a76f04ac04e53b585760c1415e53b3848e406a9d8c14327294ebe09c80a2a75b154c22b53ab8102179403f5133807644ca9d4c5bd04214e9e04d878b103a4b9a9d1c4d327454e9608e8098857f086412482be8f4b022c3d253a38ab614fa9d0c24726894e7e851828127394b5622492d4a73b1f4c15d5395808e4e529cdc55708ad4e6602382691dc94e5e1d5812d207d4e5613480a2a6e7015c9b953938ac611829b9d37311053ede0b88fb6a7230c5416f538f839a00c29c6c06501054e2e7d284fca7130a4c926415780b2055c05853878d963daa85ad0b500e94e16028803508aa207440d881f0f163ac478f907f016201d408d814f01ca06f29c1c14f074a068a422c01510894e062219332a6ff105c9bec06508114dee22e89daa6f3210c3cf80b0a653053c3c5932903714dde0a780e50a8a07029bac43f00a211549b9d1df00ed4dc640e8456a6df11548ef8f96a6db220c8ef9040a6d701047725369827a098c0515367827244ea057c15103461ec43d787a71d6202d40578425001604120b2c0c502ca044a9b2c31305bd4d8e09e80a2a6c33b8c04e535f84660b4a2d2c5a50b2e1ac29aec1ad14194d6e2a48458a6b310f421d8e7287e701141f95357870e1fa29aac2010b6315c42d85353887a199c22b4e77888a39da9a8c55901d64bb29a7c68d08c54d362fa85fd21c54d2e44b8738a693167413690d6a2370174758880522363b1a16ec1f503e6072416e86b0a68f09bc054534587560afa9a1c05f200f401c7d5519da0f201748ce880ca683015c24c90c907f54cfe264812102094cf6096854b098e410a99dc129013d4ce601c83e4a66f401c7d35335883e41aa948c40f07d9464e26388131d62152c8a18159009e464a73bc8051d62017473b80b1092a4a42312c4330c4a144a999c05707f94cc610c8076a65f094404d5069823641a2996c55b08c14cae1288f9aa653046c04c5327806a04ac8af532587ca20cc27c532381e603ac49d532181be128a98fc59d0c694c760b38a0ca637105c040840701ae3dea868c4fd21a220da98cc0c708f1471e2b091c6a62f1b3c24652f58ab203ac97a845a906320c498ac7fd07c53cfe79f8098a6271ca431a5311877208c416951dd89a615748ee530f941a14c44df528fa51e0272986c17114194c2e21e8cbea61300d4976440b80de102a8a2c06d228948a609c9228a60f1a6c2f8530589a614ea981c12310dd293602483f4948f293425d8a46a60300e489f52ff88a6091472e52fd9042114a97dc3d9086d4be6028843f20ea1e5496252f7823a496297ad1df00f14bce0358406a5e3035c25252ef905621e2976c051087e4bae9048074a29f00548a752e98ab20682973c43d25cb19ac22a4f6180a200d47b052e3829e0302970c43925bf156422952dd8aa2114a96dc4451ced4b662a292d7887e114a03dc07b0f194b560ae9074a5a704fc05452d18286028a967c4a314154b3602583f49473096451c4d7f80a242d403b4a41887628fe2a68452947b37145de4a3b8e4635fa1bdc14106f528e61298dac946f28dc5208a3b067a28fa51bca37147a0d1451c4a3786860d3451b52cb849e092c6d052c9807242ac96247d18fa2214a068c0d501a200c2963c3e71eba114a962c03900e94b0e01e809aa58310fc76352bf887e3d9e0288f671d8d4af60a0872b0a294aee40d845490df3ab4758844910dd4ae633c923ea56f3ccc04f52b58b1e40da959c05100ba2a3a89ec03d22794ac6219867f0b6a1972719c6d705c936c612c82571b6137166e28e3304a636ea6e2c24d04923712957c24717414ab639186d30a294aae02880aea55310fc05a52a780ba111405b52a58a9a116621d8458a54710fc22a52a19eba115294fc4330cf218b28c5c6bb23154a7643d8868a5371fac4434f37807a3cda94cc03714ff014403b4a7d80da102253cceb11d71282e505886114ef29dc25984af14f929de53c84b914fd218625d8861096a29da94bc5f5087a1e8a94ac66d08ad479e8f38456a52705e47d55291829e14f28d1d1a30f1d4a3e77184faa51b120427c528b903a49f2944c4c708761f9a943c4c9024215ea942c78d0f161ff440e83e508a611ec2a28514a50701741fe5281912a3e7a93fc39f053549f62a98452a2eb0a048ba52618f163ac49308098a4f7) (ReplayFast.packedGroup 6 0x17c8ca91af266e276c03e92e9084e10e405f899d1946278601f85890496413a4cec33b039e09a407a8315064607cc2eb89e1030a2672974c05f008246548d789db01ca3e9c0a7866d08aa25de41287b712ed276e785807e92db325ca888b5b25d208ec117824112da3e9c8cb93372a5201f42f3950b0ade276ca4f9418a5d354445ad896d1f4e017c020807f029e03944bb87b510424b7467f496d92da33324bbd13b02364ba24b6d1af232a3c2c7d3814f235e010402f807f2a5a073ca8480f52a5e039418a83230ab2114c41287b7034a0adc1d58977030a25b2a96d5292a5a54be21c8ceeaa5b32ac67d952b807e4972a94c04122763b94a93c14304e554267d3814f230a54227cec4551f3a0aeaa06c7fd2819549617c82f101e9548e76e87fd103e4b82a90c49929f1547e06982faa037093c80d551d9dba10e4950550582aa5412445c0410832222aa8dc2451dc954663fd8edd19353d767ae8edca48b3b7401f858904961ff4922904eaa2f17d48275515903a1feca89cedd16b15446a888b5aa343120426481212341544620c9336aa1315647da881d104a32047dc87b72a124a1c67d550f8902272aa84d3b12276542466d550d93b2542e2a88f84aa13046c7ea550787320a6aa82c11f1fa93bbe1278eeea77b05e49de8118aa031324a80550384fa4932a80c12109f553fe04784c9273608ae94b881a83f708ac0fd54fd8272136428942118b760842a7dc85d0c3d53e60aa84cf0a4d52de04794b6a9ef1624125861aa4ff283493f924ca9eb3d3c8b754f3872a0f3299bc05f00824cdaa4cc5ff293153c60948c909e230a3c7eb8395059d3c367868f1118f953be0f9836b05a500ae00c802aa9db013c8868844a9d7105474e54e7a9ce045aa74c11929cf031c88f54e584a6369a771cee3013d46be03391aea9c7132409284fca9c304a4a6a54df877e0df2a6ec4330c614386870886585f201a443254db80d628340b68864a9b3098434794ca8c4b18d43128632a9af04a466b54d5992604bc6454f33813e3ccc1f254d3851e05bc06054d1887a10ec74754cf9d5e021a596c43d08722cb2a65d4cb05160a3ca66cea9047b0f1411e82d2a9973bc47eb82cd00ce05bc74b40dd8cfa0372a64c265298f1cc431a54c5807a397672e8454a94f1cc4a5394c384ca4f12869c12b21a5530631684330a1952fe221925ea97b1a4c14985ff1fa552eea3c92dca97310eca5bc4cf0f4552d6347931e85b308c416c4107899e055408354b38aae154471254b1817605d443254af89023cdaa56c179017552ae09a8167277a3c0aa54c23700fd43f627190fca94f10cc28844598aa21162a52c3e51eba116aa51c43b24b9528640e935aa87710f4a1d5485a4c602623c9c09b087a1e4a86fc1711fad07c600e802f03e10b6616c81f29d533de486f40dd852617fca42907d0cbe0b341678fd701ba0e8c18c8ea8a93f037c17d549d86ee04341be549b8bbe0b4aa4cc5b92909525e40a881aa92b0ee4169549388424d3aa48c03d28f2220aa47c12b22795046a08881aa91b0f9c7ae942c8c93109c3244ed7807e3b5a8a9c44922a51ea609087a88213023c0845083811e420a9f7c2b727dd3fde21f8ff6a68311049a0519d888a4672a45c43923c5522601c8d0a9e7b19a479e547584c251d2761c4211d8506161818184a77715949dd5079888a41e299dc035267536c61288db090c30394430504784b2411aa43c69d208952161499236a507111494153d587124f5295ec56b257942260b59088a09f413c1f34f1786d23c5aa41c04907dd38ce18a8e32a4931b4492450718c0a41c2a40c5450a2151fea3c8454a8fb0efc169547b85c607ca447c7c5111d51e67ae83e6a8ef10549a754758d1e1674a39c7270c6951c62b18ed8a8df105c231546d89b204d4288546b903a51a62ac92d6a8a71cc4a2954678476021aa32c4c70a4d518e09591a3a34649ea796c6430a51192626385490c7a19249ad8f2d0a5151863fc90929e4b3c9432d545f887e49727b9c5a11ee541a683d906924b1517602480a2a8b7104c8355459883a41aaa2bc56708bd4b1602b92c4a8ab10e4999516f849645baa29c4d90276144aa28c16b09be04cc089544f84de3b92a26c54f09321104293544b8ab61192a24c69508c5511e2ec8462a88b3eac93f8fe2a887011420f8ec2a8832074a1e543f84e2435aa1ec43f24f950ee01e925ca87318343d1543784e6124a98dc04100ca4c6aa1ac66728674a5c8f05431a09a0fea193c3270a5142be24090ae837701440dd542f9d2e0b4a860d0c10f1950b621d854908a54b7621d92dca857130410986db0be150a60289142a84f013c6855425898e13f2a11c12b10f93f3e1ed8fcea28f01448a38d0aa84346240c1515d8272136404880a5003200748ae541f807249728dec4fd0be646f2a0ec42508a5506e2078462a833250425a89d2a82f446c3be5415887a199c22a5413883640928fac43923e946ce13e91b2a04b1684812541187a2131c22087a2a81f3c7c40f927ca81b207c96f540b80ae4452a04c41b0b360fc2a03c0570f12201488a52fd89f610ec77092fca80b10fc0929403a0fe4a2e3c5928aa803011420983eea7ff1fe440187fd1d621e1c40f8ec700ee0ab422a4ed79dae0f9a9fec21926e94de60ac84490a96131c9bc53fb887e)))) (q (q (ReplayFast.packedGroup 6 0x3b9c2f78a7d00de1b8c17d95a385221d0c33045758be217bc2ba85aa889f568c22755a784f20b2aad1c3cb0d3215ac01e809b0f123ac43c68f1f00a201d4072807704260704168814f04fa4aaa9a6c14f0379427e25c92d69dbf00f49a64bf788823b7a227cf3708f64af43bb803d01361e3478f86990796182c04b8bf7089e427c1098077208201e40278c1f1dce179c25d82791311113e5fb86371d12160401e809b0ad6567c34c83cb054a08d482d82d1051a568c61889c3137e17b422785b91dbe30baad2c6530ee1568e744858100e20f7c21185b90bd61b8c61895a1a28a0becac89531093e30d25fbd59f007a026c3c5881d17ee50545ff555baab61fe2834c78b0ff641a2acfc6991f8d567601e850d0a2211ec08d8f32ab371a5c82255998902324aacbc4d902761442a18c057286156562b38fe4817f02fc65755178cce545a950c667087a4a823c9c6670f25548610c807b22654136a5f8057209950962a79520a2cb12ac8b25129823a068205fc0bf196d40462a594248f4305c47c740bf8f4202fc1288cbc817f1e8480880bf007a026c3c5881d25ce44a43368d02817f00f465e866d04a24cbc72e878b08764cac40e870508b6151465d8171017e16e47c740bf817e564e33f874107861dba894c03d26163972078c05f01e244a2808c7a1007a32f4997878b103a19b4973845b0ab232643d08cbd04a200f4997878b103a19b422d85591cba4cac382843b23aa1e443ec8c8f00d654c4926827d057a0e9464a8a0d249a0e7c06f80bd0a724042ac8c43b0a9a3d6aac7c55908723d6aac6c7c50439455e3bb8ca49e7f047479f91568bfb17f426687a2a2af04748ab489391261cda775ceeb265d278621e89e0a98b10f4a62534d88723b7a6ecc2491bb117ee2fd934cab170c4417d558984ae367aac3c27512fd55ee21d8e92aaf316047444eb780863adaab9c2491b594d8e0239362aa2301ac2049435a49a083c93f4ad195a241b2a0cc48128311e863d08cb6a83349c48e54b2d888e52da3a4c55f09a61d2232cc1710181194e32986590bd527862fa864c8f431e845ad8b2d13c12676333899c965b32bc65e8b2d008e4f6e9228c9a965b32f433680392a9a3e8c65c4b13829e2832568c01524d127863d08b5b079e278465e9435165a4f6c589866715a2005402391fd15ce55e45874ad18cce41b47d18ad128322c329edc9e1197a50d43369511002a011c8fe957b27b5544665e89e1286a55cc8368b2d0cda5442ab9cfa3197a27845809435879e44ac0208fcd20da55cca1a95872aca199c6fe55879a66394cac2c5532866560e3339582a86b392ca688d311c9e153404784cf286955ce020906d2ae619b489583cf2aca154c6938e2d2866560e21e91e0ab03132463f5573808241b47e695730cda0f3c952881b18fa023c26792971c5155ce7e6912b19f155c62a98481007e496c22849e193c255c457b49e1aae619b4ab889e1002a011c8fe8b032af72b94abccf5d25492786ab8957900d62784abd557fa54a55f68ed9114aaf741b4336957b2a230f3c56785530902023c2648451103a54443f3556f90ae11424f0c66d084e10e44f0956eaaf73e8c56255799f4619b4abc9565160155e68fe8ac6aaef1fec76e8da8a6e3154c9b8557580be02f414b8eaf010155ce564957180823e9c0b6805f017a0a5c75782fb048201fa596c43d08762cb49868b38aadf02fc576936384d24d8a9edcaf127b62ce20b7c409141a16f40b7816d299f3c2ca67556d82e23ebaab5c70b024e13f2ab4c5ad1f1d559e7be8baeaacb12042a983cf254a20743fd951107ca000c9445563863a17aaab0c81f254952a624c891492db15344ec40f1808603c4a54484787260a6a3d0c96d196d0ea642383a90f41557e1f3955d90b2187aaadc805281520be2a5933d025a20baaacc4072aaf171c2065555a39633caaa9c5f508861e8a8e0c5f508861f9a76bc0391dba1624125821910063b5c3c391c0aa6f048426491b692db25b4a9b8b5a9eef125492f429f8b123272074cf77040203a414f5537aa6e32baaa8d25d1bed553e92e8e40a4f349e43ff540da81a3b72905c559007210e4905554d8902154ca52554baa8e490aaa4d1cb192554dea9b8c86aa8f20743fd9339103e3c7c40d88050872497c25792c4aa8b1fec8e555438072550621c925caa7f472c6ea5537997a4914a9b8c9aaa7b00248b553458cda093c9a25537997a19b455c8fb52a6e20743fd91cb197154de3368fb50cda4ec401c88230fb232c41d59537203554ee2d68408aa73472c67d553784fa20943db881f1e3e03ac2ac8d0b034a4b8e02792e2a867023ca1955358aa6116a571c54915c5474626991d0aa67491455b55318b721032a97c5f50c3954b62408ac4a117093c385812d2115544621487fb1f7218461f1861109f11b8637085eaa1f315c487c85aea48b19b4922550d811e52e2908d211103d542e3fd933892db25b465b55098bea19a44f04977800a3ab499f496daa222d6c4bb896ca867132494b5419811e154c2649432a7b717d44f0497792ee321a8c4c2f723114eae2c48ed6a66f0e541b683cca5d34f6c76e504f8e8215743b8497792ee32ba4edc34d030926762c4951692ef19b44ce8fb501ca3e9c0a78976933b2674336804100be42f49d595290ade54324cec66d0082) (ReplayFast.packedGroup 6 0x206c40f878b1d623c7c83f9075031a4202558c5b90cc21d542f545ef87820b3a19cccb7067209f401e85ef15362ac404d87891d6240ca553c5591eb517be19c827d054a00f42f78aa70f26026c76f8bf4954f09f42f7824504b2449479d433986722b0c19c827d186201445538f9f0f121e347588f1f20a64aac2258449029e3cdc05b803d1b261bf47d78e20954f0ce43bb8da7048a0964aec83c119a90ce605b8339154e10fc5588f5b0ab22b72558c77715ca091412c95d907822be2553c0b70eee1a6401e8a9f154208d455387931d12026c55885810f160a4414685b9103a17ac37192dd05f657045564aa7848a0964aec83c1154d0ce619c823504fa17bc34c92651d121604a628291051a16e42f586e32b4153162f795a8a4cb091412c9125abb20f04615433984fa0ce42f7c03d087e17bc502809a9b27342c6c940b7a98a02dc84ac3cb0d32425285ed125212902dea6280b72b76017c93290bc837304cc0dc55bb816e53140d88cb7016e531484686992b76545e65f803d2a2e56fe2c48c9aab7708fc12295bb2b7d0a5e14b80bd1d51531605b90fb298a32faa66cb2d10355316acf94cd196e199ca6254cda99a0914ae795bb87965762a66c245299a0f2c34c82cea99b02dc147828b048a56ec34d94ccab770f2c05b8245079e56ecaec82571b4a369c57286990872015c33395bf04264dbaaddc3cb048a4c3450681672b76576611a869905a556ee12b8da71b5656ec68755d7a81638b2aeac7052b390b6612e82d8aba72784ae8c84110465052ae7c2571b5d556eaad91caab7f0914adf82d2ab9b1054ae5555f8b12557aae5c69b08c5572602f94d31d5e0a2c84a81af01814996a69926483631a6c2108fab011206c4233509ba13636baae3c25719355716aa39414ab77133cadd44ff8b12186a216c42d1dc213faae1c235008650e2ae0d145093e1032adfc3bf208d42d602890b4ab7b131c27c55bb811608ae115941486bf0d7c08b55b98efe1e5c44a55b784b232c2adac42909f1568e2408aeea7573b7465252a7890233aa92dc4d31ced471604d843f00ba1e247ad8f37100a45ca374c6e90599449616683bf04f1426e2c48e889c3f0efc8e24e158b024492447c43f1cb91ef60e180d3037d1c4634e8f348dd3199495185199036207c277ceb11e3e225219cc777183102de19c851924b6568cadb8e152b721624ada83cb0d3208fc1698245212a09f4152803d01160f3c76e88010ff2200c3de8eb11f7e027c08d84ef09ce15ac0df814f1c4617d4225955f0f4602dc374800d00b64eac0ee83010d820d5c111888f0e2113be1e58699047e0b4c12295b5007a0f3c67b85f5089613bc70f4e15ab7256d41e58699047e0b4c122909504fa00f4929905b051a3b743fc88031d623efc04f8e1502364a9c757814f213556e6ada8ca4ab6f496cada95a3186156d634c84211e69568e1e5925b0d3208fc1698245212a09f428c803d2b46026c3c48eb11d721ddcad5803d0f2632b2ad5d2531b49568eada95a30b120f2c92d8699047e0b4c122803d2b5556d6ad183cb24b61a6411f82d3048a425401e925320b60a3476e87f91006204c7df809f185e046c75784392136070c0a785450aca15ac61a91b91865568e28c8bea8c3f1cd43b744ef811620043fc880310ba1e8c7df861f09de027a037c6990b7201bc53e95a31d2d56ce2fa86670c3956be2fa86670c35496e28c83390eee2ada037c69900dd3cd62b684668a3308d434c83cb1e6a1462597c6ed212d2bfe92d84548a332cbc2b58bed0d322bfc28c842108cd146628c95af196d56c63cc880920f156be01e8793197d14661e58699212a09f411a80432872146465b55ad9d5e070a28cc03d01160f3c21f809b1eb6397474487890c1a3ac43d180b51d72053c28c8faf1c312bfe5978699208a2bfa819ceb915f92bfe19c8bed165e40cc57f803d0f262b2a819cfc9046a1a641e582d104fa2bfc01e843f013656443c48eb1016a053c7d78b02965f08d434c83cb1e6a2fb411a83390d320f2c597856d08ce0b4c16884150842097413e856d007a2c0424083e50ff2200c7588fbf013e046c09781bf162e053c9534b2f846a1a641e58b2f0086425413e9439295e40cc679543988324e32819c03d01160f3c21f809b1d123cdc7ad8e5d0f12183475887a31d7213a470b4b2fa0662cbc01e808b079e10fc04d8e891e6e1e4c7ad8e5d0f122cd42749438a0671a641e59033165f52bc5975033807a022c1e7843f01363d6c72e8e891e6e1e2430687a3098a13a401e809b0f12201421f8f5b0a8a3cdcac884ab16624b6c3a090b916521dc42dc849b0dbe40caaaac03d2aa956aea8b8c38ab5300f43c98bfeaaab12040978f32a38b0974169509f8aea1b342f84f3b84ae306219cc3392b3e1a641e58bed1e763b9c65b4f3b80a200f47cf878d1e3e01d43c5881d0ffa3cdc84f95548dfb120470f444f8902319a19cc44f04ae567c34c83cb06721bf46d38ee780a2091401e85ef04fa0b2c109937500ee185485546fd848a1a641e58235059609f465b85ef80a200f421f924120a618548e24339889e096412b82450bde30642b58699079628ec838823518560b2c0a0872b06f640dc14682910ede1bf419c81651e7517be22782592b3e00f46188c39282a20743fd83e508f64af4615406f8b72)) (q (ReplayFast.packedGroup 6 0x3b628f7c43923dd531e1329312a98b10cc28951c5887a31aa82cc58120b13d8e01e91c48dd33cdc01e8f63087e1ba296fc81d25bd529e8138098a90310fc894546b889242d29e7c11b279d407e2ad901ea84f04746a553ab848a1a6c8f653a9841e17aa682c1251a094e366cb81251a1948c69159230a69b1604a5d5157807a455c2c083e70ffa207c96b92a30a8a1994a5353118832101a8add13d0132456c3c581d52b714c1e21f803d031a0644229419b90061e1c68541918322066c85a52b78e2e1ac2955c7f910063ac43c39128a4cb4a8c3329128a367420421f92d7016203942a2934ca2af1cc4a64863317ee1994219847b29025292319c7310c6544a653f91b320a53af60288a7f087e4a8c76382131d79437675890529b271a3ca634bf78e621892422c15923510e9e1d380b7047e2fdc02188450d361084761808700c601846c982451e7655e49834f3b864603d26c9c3b505a5211679d8cb7074e423442295b72136364a79dccb722523cec8ab90dd22523cec8ab803d01361e2c40e83a724a64b845fa5157874e44a405b9253007a026c79b87890f16201440e8c0d25ae309c6474f3ba25200f479d809b0f162074a3491292b513cee79d9129908a56da892c3970cbd40ce1cd81869b1f1c643b74c2789564b6a5fbc845007a40cc5fb8c271dba200c7df809f025232c2613c0b7074e21148198c271b1e572c6528c27874e309c84690332a2d363e01e84212756449495b4c27984e0e9c34c91291b1e455a894c42122ad363e81983a7047e182c1ef8d8ea24b53c466a4c27a066309a6b1c28d1ac540ce8238845908a0e9c65b90158d3638862108462908b0e9c4229033007a1ddc3c98e2104ba4052710d08d19592116710825d074e08cc02190331b262fb47448581108a3b0c65b903321bb00f404d909f8f1651aa826c56108cd38861d3904d2066182c1ef869b084208fc6c7c4671c423a246c789c2a09b455c8198c27807a026c3c5881d0eee2fdc1d3879328d2309c929958f183d40ce12295c7202b0f04aec4edf882e4e32710c75d213d3876284848a9baf0f041694d6385220bea6aad3fb1a373d5493d4add9d72190494143a7833e2ae2108c4152b29067e68d8add1d120844152869b046a358cae68dd704ba067c34d803d01361e343fe8f37016e5524232855b0f1a3c7c3c48805016e0a9401e8d55192a0e9c6474dd78b02261ca7786131315364620a8462833f00f404d878f0f6a1e3478f8777207a342c02780bb029e067c7004d8f8c26271a6b1c21115ba364c6b18f37007a03ac7b1959501f5358e6c98415007a026c3c68f1f01d640f47b18bf49aab41346474d1b95ba084434d8463016e346c01e809b0f1a3c7c3bb8415207a369268dc77719092fde3bb80b71aa12b761088add1b26096412280b7012e1a6c11a8bf7059a0b4c1458d1b227a160430a884503e6256405d831106d240e4acd81489a3708d434d82cd05163c4408e8cb118e64c4486e94b097ef364c12c803d17ee02643c68f1f26022fb25fbc245007a046c08e812b17da32c46398cb900a22fdc2c083e710061e1ca444bf789b208d434d81f30056045c1ac82d28f971e1c84045bb882a117a0cac09b0f1620743c48eb1087e3d8c83a819525ad0e9e01e8bf6833f04a40759489200a067c0298055060a0e9c75f4211842232da19cc8050f110a1e34c87ca84232ae419c803d050e026c3c68f1f1a3635546b182931b220ce41438e890b020a9401e879301363b7c68d878b103a355496e87770b7608d46b182930d06084411a83df0846363c2f84d91a84e03026c7c03d01361e2c40e92dd1c321b8c8b14d63807a026c15287931dbe38722ddc03d01361e343fe8ddb1bae388434187410cc216ec6b18faf2a7d358e341817d02f60bec1da86e3209e54fa6aacd1b007a0a1c04d82a50f263b7c3bb8339016e35546c882350d06358a108c0690421358e01e87931b22026c3c687fd1d1216041ef95912396108c6c78d8d0bda17c47d7817d02f6405268dc2871d12160419c806b1ac6346c11a90332752412c84d86830b7254c433085eb01be0e8c809509b8ab24c2c7ad5033807a1e4c1498cbe9a3700f4143809b0f1620746b192dd067201ac3c787b50f1a205c3c98e890b021ddc710904b1a361a0c2dc95310cc2125406f83a301d6156474b84c10db617aa68dc14f1bd605e407585592252346a710c2932135358e19c806b050e3a242c0803d0f261ddc05b8d63046a38849d4904b1e761a0c2dc95310cc217ac06f83a30a72060c37190389e7700f43c980b71931388601e8793016e0a4c64c4d6380d6356c14986830b720304a9886612b2214e46ac428786722b741438d63241632d26b1c23504b2091405b8e211ac6357c6b586830f953b9eaa388829ac702dcae28d629c4302dc1498d632b8a35aa143cadd046a091419c806b1b2638849d4904b050e1a0c165953101be0ed2710c293050f32fc1fb80ad054a2c4c1434d93816e321a56ec77719351f2e1e082ca850f1ddc01e8667282a2074411881f104a1fec4208f1f0f6e0f9c685805501d640142ac81a5060a08743df884b0f9616c44f08381050d0ce665b8ab9007a2fb421f83391ec63cdc374c4b91eb50ce61228bed087e1ddc19c8add046a1ba256ec25917da1ddc34c8ee7078236820c6c43f103a) (q (ReplayFast.packedGroup 6 0x47469e50558f1a3c7ca44453b846a167481a44438886321a282d2892941110eaf58cb72bc606c428290550a76110c56490e9157d110e22191e1006e572490891e2ab93338ca5fd0e919f5478665090e9195514ee0d8853b157141560d88cb72bd62ae433380571106207c78f95ed193534e62ab91e08afb482c55c450583622ae4af18cb72bd6141429d8cbd240a32ca29dd20b196d14161fb81b10cce505440e881b1e9e2014a2a85ad0a0a429405480a5048a00ccad793730b02084c69c4505a82a206c40294bf092a110c33388231082207c78f881d1e9e182c02b8637012604e49058cb307ae012424982452b5e160452684850a121414a7c95ef235e48b429d910f019205f439a86f90c1241542be827d0d323a5cae48030abdf32a4af6c0371a1557ae43195e29a731a6469c43e987d21e32af1d5e3196d57a63499472abcf1cc431255e396b606c464395e3157157963828500abc7110c906c035241953062c094c0a9f353e4a0555e1a3de026a79fc5511e7d577e0d88ab8abbb47cc31655db8b360fb2aecc2650b36364a8d3c3d1098e469ca0555c985a201a41da55c784c604dc05455c5861a0872addc70b0a0156a62639340ab2f1b44173556183622afaaa4c0a719cd18ce88f8632a973000488a53e79fbe06829a1d3e726853cfe2678155023a022c2238f3f013200443c4878b102652e440e85290c76116231cc3f90c724a92a96d0831059546e846809aa687011420e9342a9f32024ab054959b46095c5d452df91da075c47940d781ae129a84dcdff04a6368a846c78b25bd386e132949490af2d8441ec03b194106c602f9443036232ca082c8572b5d002e24c815529f2133c08f883b107a1e9c404800b020906c670d88630361386e64d81b11c36010402f936b22763f8c7d582c1035201fa70dce1b211a32fa70dc3df1c36426c65b81b10082546c4ce509ba13632f2950d2a11db9267601f899c87d31ff41f454e589022d9aa4ed27716b5427621e843b17c5426e93b81b196b6426c0d8909ca84f04aca135307a93a051284ec3df2136386e2108e1aa137426cac741b982ce06e284dc68f2136572484d868f2a7e539c983828b047e017ca69912b211a0f2c75486e3064a0b9c35286d1213951261e5856b038531de63b8123025e31f2983d0952137563ca24909b048a4c1a312c03d0f161fec04c83e707ca046c3125449a9ca08fca2454e5ab72426e643908d213632daa24c2652891346e68d948aa9af04aca6b45ef84ca1a4c2f754e181a6060aa24c6931bad3aee39895969c373f8c14594491f563aec846823f0d36021c23380d31e763f142ba92f30d52381629884a29897386c12b8da49827498c04d4a39a08e28e2607cc0f182604a46254a3994723812a3ac48119f50d7e64b812919b500ae0f9802b06bd4cfe22290b4a557057467f51578462089c17d4f4582a23d1499f4d55882e512237ec065082e101a312c58108f618920b2d58f02ca1bf4444c42128911bf65f692ab22ae0f3c6aa8cf3192204ac37e88889aab00f4a3a8d55197151d6a2f8c92a2af563ca3a8bed0d1e455c65b803d01361e343fe83e70b021e2c40e8f3708f653928abd5b9048a1a3c8ab8cb6a5572fb40b2958f29c254fc9558f372b6e1bf2a73c261260d4aae1229307255600f4a73825328be335aa73d45f194d5386ac7816517da5384ad48cb6a9cb4b5c2a294eea9c308fc3479431848a47b2955d4e519a946ce21c8452a2b731ac9298c588017002c88a5129818e123a0b2d1b317da563c89481651e6e54b401e809b0f1a3c7c3c488051e6e50c43478d912a91059655c824523662fb4ac791290d1e00f40b2858107ce44f4401878714fe084c8ad92ab28fb5354a7093ab8256335a955c03d10061e1c53f82132755456ea3e8cb9065704ac6434165ab1e1a3c122862f21b618d49158cb9197e112c8ad811b025e04ac0928cb1190e31cc397947d02ca539c1958e96a3672fb4ac791290d1e46cc55c803d01361e3478f8789100a3cdca188d91196946ce55c803d2b1e46cc2c083e710061e1c1228bed255646cc2ce95b8a55701449558d0b190d46ce122868f299218d486d872d236656e66588253193544a665b91292b1e2fb4ad486e9007a517c56255a9807a026c3c5881d25ae15143c687fd07ce160479b847b0d1e53be39394c0a9bf1c9c2b594c0a79f2be41298ae4a36708d40f9836b23660b8a983c68f046a1674a7794b4a5570efc347873129920504a5a923f0b32537c9e882e523670b2c151c2f1054544a65f6958f236632dc34792ab22524f3c21f93071aaa53548ad52ab848a455c95593cf956a355456252ab848a10fc01e92ab07ce1604a635307887e324c983915aa2af53249e79156a2b700f48ad51b3ab5246ccadb8cd519e604bc43e55b7807a517c65c51b3ab521a3c65b83bf007a517c56294c70b020f9c89e811b236556a665b9129848a1a3c21f912925ae151439395a18c6a53749e78510a253091401e881b103e3ac478f9129157156560758c96a36701443fc88030ffa3ac43c3881f2365563e1d38cbc94330d3450c50358d1e18d431790db05a60b34300875f2069496e2ad925a85470bbc1515431807a1114a1855499f3e1e343fe91cb1c2d54fe11f868f04ca51f2a8bc2650c6a1cbc88e4c0f825604bc60754f18ab6) (ReplayFast.packedGroup 6 0x450aaf6d14323d21162ac4c66b26e53b2601b8ec8a98f01142098065010941861a295ec81ab092406a4227844e41826c9c2651b254cde128958894ef06ac99b486190c229da79ec44b1e7952d62af96b08b2f165cb4c483d807a20f23a4c693298d05ce0b98748a7d30984a5a5161861a4fa206dc0db22c102ce22280b2a30f10cc8c356bda6fe010471085cf1dbd25de0a88555090213242bd926d12ee20b2b5dcf1324b148e68139214a327464c9bc878924715ae6369848c947f206c51f56b782ba133c2a690c89a7310e469c8fa8ad6b00d4b59d1ef20fd5ac62699250984f2014613510180ba1d0432f865b04fa16b48805665887e5992b57c44100ae51362a6944ca7ef10549fb56ad8892023475887a3001e450a4f0c66713c1554e2b08cd89a5b0f44aa94c039a5a06c460154418f165102b55c47b1ff95aa613e9094ad4f00f48ea56a59fc217644e156a3847650e2b50c0651d6d5a7e20f8facad3b029cb0a5331806e4cc2addc58f2b7520ce1f3883309f95a6e024960ead3307242df90baad2f1c9ca6e9126ad2b1eac0b1529984324a62b49c21925e95a461409240a10311548ef9080ad1f1044037568d806a3972b45c81d09d64d4ab44c3a7017d5a1e01b9350a44341f405e9220ad0b3e0c00a960eac030864b0052eb88724baab41c4211d9d5a067928298acff0124a04567da14655143cb55e3890204acaf1927a8d4f1abc353848ca32310547f6502188964642062d0210f3501b603680c5080e037c7814eff94fa3bfab3dc4212ae71a5c79a4dd984a237624c5c2512ae526164c3898b0c262612b3cc24d2aa959de1288df29e5713242a3815d219137167958ce29b6336c46e25675849209446f25673ac620a6ab38d66b19cd59bea728b60acdb51d467343e9807a0fa404f566b84ae09446d9566999ce2ed41258b96a73b4e7476350938f1a1ff4849557da1a604ac8bc883700023efc909544daafa114a863d115218e5132b33c139214959962a684532cc7476c83c51278e4e449ab30ca4d0c5a11ec88c565f80724d42b2ec46d080d4bee26f809525f502be1408559015d596e13792d09a7319ac7588d38acb347cc887565780ca10242e48082acab1e5c403881d2ca94e4e20e9392a65b1074996565595ba4a8ab29c13716f15946a568179277a01a4a838fd6ac9f17d43348eeea10f159484351ad89b6137421987410cf24ae4317865b0e4246b2b26c47b23b9066e8e5803900a2066ab25c09129063fce7f99634a117155c336939b103a3ee47a7908aac9309bcb23c729257159162b08fecac8719ec2325641824a41fab1fc43d24f958f601a809eac7704dc9ca563982a246a2b1bc1b102c94326224849921924b6a717c6c922fd37be6f7824d049236fa6f7ce2f04a636ca06ac2531bdd034e06980d5017542ee300857e81b3036408590ba9cf7134c73d563587ae48f2b19c66b1da647a422d56319de20e7c05d562f8e4e4ae2932c125013125d602881510f52001485a4195806a4994122819492df10e490b496b92ea25bc157896aac5b17fc709562b8076223a91ad23528a958a60358408ac4f10fc8295625807e528ab11c261046a16740f9562187f216b43d0561f807a223ab0ec13d268d586e97391e921453bb610c8eecac3317fc91e5617893222fab0ac1b1017d584e098913aac23268c4cd833d13595836b069606ac1f166c20883f0ac1b1ca41384ff7903a206c3c58eb11fed582e9208001111d42368469132a50b00f489e809b02364a12b04c0eb1281581e2cd862cac0b10949365603a2e6114ab00c66d26e526664cc89a1068a26e2930c81d24c2206a932c43f006a06349328453032241faaffc035032957f6094809cabf7098c0a34ead9d5a206c9fd55f99f7210fc0468557024213249cd87e70c1e13f27a2c43f02a241d4758881b0f2e3ee4028808d0aae048426487a9273613f4008860f0fcd3ab67588ead1e8947368e68788abef206c93e55f58072517aaf9c4b308a5499601a843f0f121e343c58eb11e3e207493250cb8f161fec3c390caabe3476ca0555ef8822576a987d2f30ab24c3a906c439241948de14985ff246d3d5e7ab907ea77b137c9de55ed8d822dcaaf5c26f01450dce1b981f2a23b44743968634a71f01ac1ec809325e610247b785bd271d56ee2cc91129d57095c91d8eab2b5d0026004800f252d563612c8e5c96271a6424f849b0b6e16f45894ebf825a56ea6c7c14f1ffd2c7e3b9876f0dc61d1417d4b13876a157451d86b10e7a363a080c101088632d2325c41120490406aef8cb70cce04040d880f301d610442fec6991401148625180df141913460a2892e833f1e3c3da8b13034104060d88101157e06c41d38a8282032c7c221810119be06c40cf8b62820332cc333843d0bea06c401c819f2542115440e87fb07ce161c2c18039087a115440e87fb07ce208c4209339104a1edc40f88171e3e206c1e7806b054a1564075948908fa01e4004805500a61e8c75f852116d252b45aa810109a2069440883052b1914863d185fd10221f843e285b1043a192c186852109813afe0d381a1060a0e0c75f55e38f1e3b842aa8500963f06c4af18a91074e2c7aaf1c1b116ca067c67055c9807647523c9c0350f2551863d19460a3b300ec8ec52c78b024b1a95ac5992569528612b8792a3c3))))) (q (q (q (ReplayFast.packedGroup 6 0x472c2409278ae0b1b3c237848cae0710e424c854d0a4d5c062c090eaadff014453f87951da55bee334939eaceb19b440a55fb8cda4752aa2c5531eb1034606880f4a04b107c8125371aa8a4dc2afcc5ff0cfa530aa93c4932bf64292a8fc2571f3d533e34a8ed92bf2118aa3dc4e71e1a21f2a13c41b07e14fce38f86b08a77098429d4f4d9292256415b8950835f06bc7a653cd873e547a9c6c31728f5440e1b393909ea71b2c88147df821a3d4a172c6cb062e0b921b2c8490fbd0cd61b28334a70f1c2cad9528d847e50e28edc4932a4e429241fc143268d191621485472519117e20b845e8c73126421484270a9a18e441f85250c76191495291db07f118e624c84271016208431c422f845e018c03094ce845f0204041822f1d5d4d2e21f843d16a54a6e1e59086a1a31c1486851e18a0e122240cc5f508962062897c23503e5420675891709f0b059c8374f4b8b5a27826cbc55329c5352e2a990d0944f00e47b180b30ff6289a5b9c55f02e23ec2502ca051f3d2dc67a795ae89d713ac6964a5b85363f5a2a5c54b28c925e6140898e8f8f09d44bc42218d6a08843e3888127e12956140844b2739205621e8855102a217c3ed8eb105023cf476980b5057a4ed41c280090a464f34376934a905710f475882811e7a3b4c05a82bd276a1b9c1c280090a464f349a5458d8ae22134415858c85af0c0c16b440f881e2842515c13d214926ae26791e6933f267c19e89aa94533e0c00a84112162181c1f783f108da417a513c051087e3b741f3861508aa490435f9373103607fc1858eb1043a02c43df877b8716032c3bd4a2387ae0f7421885ab0d162772510c7031f9d2796639811d190d27761eb86310b5527465d68df7049236a24d4c12b1a0913d627a8bc8934f221c5b049a59e1a2dc24b3c6fb1da9071e02181c692b729541258b9081470104051488d9bee092c6d4488799c604ac64647eda84e4e323f5cd6904ae354235fc43f21011a9605f8e3c8c8759d45ee824b173913de02092d08453262c52a41c78452071a27ad1e11b090e1e01e954c81ff03fc18a83c301e90dae345863481ff0c546a580ff272208a407b40ff86d603fa194c8d1115a0ab445340ff862a44bc07f83290d4a26a418a96fb1a960bd41e681b70d4a12dc4d3432981fe0c54b7d8d4b05ea0f340db8643035e0ca427b86bf06921bac510888d110e21ec3f582e30daa0e1c27a84b714464fcc51444f5adf60c546a582f5079a06bc4b34387870e3d2a194c3152df6352c17a83cd036e27744f280ffa1aa274418a96fb1a960bd41e681b721aa272c32183152df6352c17a83cd035e1a9486a84f512b6289c52d838701fe0d2437583290fda224417186b31441256e32184f5062a5bec6a582f5079a06bc35290d50d6a256c27a86b527e221e441c89a514430d245b9495b944228ac1c380ff06921bac94d8b728c874e1cb7d8d4b062a0bd41e681b3036e43544ad8956871b190c1c6495b92b62552110c30d03fe08824adc4b712b5352e18a8f8901e934de26c850c9a1b34dc66d812d024e343269ec54d1f0934de66d8d97023e352a684cd371a12361408f8d3c9a6f395c69b81211af5342609681271a11279625b89e4adfb02ec14c41c7838e07d2a3dc6cb28f64f2ab7ccc772df22d7ab7bd6f719a15bee1e591ceadf331dc5aa812716cd5bde0978ce29f6704b412a870b1f6539a603480ba818301a414580c08d4b0c541c882e30d4a0cca71bce691c7e199c71b4e698cda19a4734440188021292b7ac0470149063601a818ca47300d491c50c982b2152c26390c8ade7181c21b56f180763d62796c03f28bd20ee0ac84c7087e155c3cb881d107602d4796939aaddf00048a156ed8ac23fe2b75c039215151ae0ac946aadd31a4466d56e7888a4b6c8808495086642e2b72d25b0ef95b8e09f91f8a24700e48918f9eabf317fc14992370b8e197c3a7862c9fe348540958ff0802310fc0a887a9016200443cb8eb1103657e2b70c159204140be02f80bd0102020cb1880d3205d5b7e21f87f90ffa3ac4402881f23524b6c28e84528e2b079438a56dd8a0e122a35bc6b70db95816240960524b95b36269872723ba144423d96ccadb719ec22f52b78d164ada76dc0931db5475e20d8ecea307155c8eb91e2894f283405d8067094d1aee35d918b230621e295bd2b7223e1c842cc8634a56f18bc31885990b1e4adab6cc03700e5431e2678155218d433683c90cd1db9002e220800a8aef15dc0e646ab8d5e1aac27256d79f161402b6ac69d1f815b4e24088310a013ece76e955f0ffe10a47d9555f807e557a8d3c441234d1fd63fa86dc913318fc44c56cf8c6e3a72201cf6f0062100c07084a691331cdc339886b113103e603880f8ad330bd417782429d5b10fc756487390e61e2cb4c96ceada346a48f491b2ad9f20748d956cd823621caac1c5ff221d464e224812b23254a5e94b9582a5ef055408e8f1525ed5b2e01a90a8ad9314244df56c78b0204160829352ad8b47cc52652eb80ae4baab1acfdd2c695b0e73b96c18866446ab5fc55b08bd3aae2c48eaaad6316dc85d5699984e1e229f2c84f10d11fd694e86728e1f0d0c1d687f50e1d4a6e94d83289e0f075c4ed471586264f92389c7130d3e1c5216bc6bb05ae462a52acf071b3d0d4619f8351069629528a1d2dd23d2) (ReplayFast.packedGroup 6 0x235c38788d303fe1a6446841ffa2c221dc7a381ff1e3201c43fa891a83ff0f741ec82eb03fe080474f88ad119a236474e863724951fd68b088810ef221fc43586650d6a0c34226846508c61fd433a85610c6e184c46485c72ede1d641ce88b5207622ca387c2a50d32234410f891b089a119423187650ea6174445a88d91132233210fc8a7003a009403880830bb6174446488cd0d7a184c10f81d503ae22ac457870f039e4f2a387c36706ba22d4459830506fe1c3a10fd227043d3a7e1ee83d903fe08044568e9f119916ae1ee83d70d661af435a85ab12493c661868f18a3c31b7c3584f1984463c648b0503b860a0dfc1a1903a91331b9c1c28898a093022c8244391872e0e42363c6c723c1236e25b88daae17180cbac5445836251129ebc14127ad5a261379720a5370f6cb8546878d0e4a6a9e4c26527914f862ae93e0a38311348e05425888250927e1d71f1f85442601e83e68b27164c88441af863606ba113c069044d570620e9752a64311cc99054ff812208a2059c035016544062229100a9d3199ca7f4ab18cfe2ac2a50c2f32b81412621c9048a383182cb444977824225da73dc55d1cf523ae01d94a08203062c08048e987a24702473c43329d1238625a88e083a7074c47588e903b2239ab38c1d706c923f60ff820111f9288610188ac8f9f5ddc0da889e872310c4217839114411eb63d687ceacd31b3c1eb83db091152561ed83d92ef14b7e36a85aaa3c30f741eb85ab0bba07c2892c431072644926e2c61311e524b6a4a8ce6924759c4b3442e99246186449642259b8a2d8210fc22505d2087a0e9d2df03a60754480491992321b3c8f045e38862178c2ee862caeab30b4baa8df08bcb179445d57798a5e12826f7c6f11f9d2f066f78bc1176a091c5cb52f1806a3e7c3c580b29dc73b8c27e5151892a454225ec3db07b2234c25e84b1113a4bc445f5777805e0074012802d11855dd61228f9eaee719ac72e4add9d62201456e4f67806a3d9abb8c2070b815dbe466863f11b123b619f833d11d95db600e8ee506da0292bb5c8af067a22cabb4d11b10351dee3bd87bf04395d9e222803d07ca3cdc57f87f9055229e2439c87324b15bce10980e500fd246e1eb83d9084622ea48bc9171236236e1ed83d9097a12c446d92f11229237625684bb11b907b604984dd2de507860f081ed00614c460329310ad73011426d906b2d720fbab31d66325495d9604a84d9229911e624584788017153c0054eeb8d223f1a5c1cfa923d24b9a252c4a325f6129231ecb830c7a04a40968b668f97502c3e5880c94ab19a41288a5505020004775574d882242c21cac31f2e9906ae1ca81ab07990c0e18186b6a49f1b9c9274f1b86121adc78d9760a9ab0adc10e82eb075d4eae1d28665056e25aa98ac26928b9205633488152b652e0ea6a8b5694931bdc39949f193e212e425e8a488c7b2e0c9d5863d17892e0ea6a8b82901f4c544075763872a0e4c7eb570f858a5c3a1b2c2d506ca3a6281dc2b70759381606f8e048e2b18ac81d439b8a163bf219ac47108de3f42086c10d07360cd21b8c3710e291f7e1b087dea6cb07949b24fcb83663f2a0c2c1d903095d861c083acaebf0c441b383cca7cb0c241d78f1b0d6d19ce32081e727ca19caa79c4d30a214d5e8a2840c9e93032c9ab4b5f807e2bfa41dcf4929e5083e32d820f0cbd18f60968b5e8c77131c21f808d0aae20ec944863d0c7602d44218528aebb17fc33b865aaeb71e5453f54738d1651cabacc68b0e2e18b2babc249175151167f18205288934ce2648d32aeab0a04709422992b608a45d8495b8452256aba9c04507dd5d4621a8edaae9f0924a575093807a424c997574d840a4f32ba5c26b0c6918ce1358632ae93154cba3c43f1eb1304e21f8c12ae8b15ac34c8772a7af15ac9eb51f9a24e1a2c8fc5743883e3b02931d26322653d562a68f54ae8319b41288e5c9eab4cbc7aa9294a3f34ad48fc573f81365cf63c5881d14815cee75885f50f46003c7695739816e336a2ddc68d0b755cde8f9960687db135426b905f07da121c21990370b6e15fc0118408ae6b20741228624ae6719f491f573180965cbe2d485a120e20fd4b96d037090a3f74887436b8e520daab95c2f305de061a21ac4d5086a56eab94c4d30aba39ec28645d98bb2020ab93c03928fd5c9638b87211f9d5c8e2e2865aa38700e48e156ff843200dcb7f572182862fdab8fc13704c65172419c6310c5e1c142c088329c2b00f439893c50c5a091470a53218a6e4c82ae2c1ff055a5712b8ec411090a0fb2b8dc395030d5c66263844724014f8626993e0a83b1ffc3fe8ee1103e507427c4ebd8ffa207c40187870ff23ac475e51eb800247aab8bc549098e479ab86c037241d5b0626f8112a5fb152426392fc9f7f1fe4b60970c9d831a0c11f905b045d14eea3b853a90bf1a6c20d846290ab0944760885510be3ac47df8ed300024cbab8ac2491eb55c4e294827d0e6a197a042c06508320212b2bc0452cad5c461258cc0adf7092c10c96faa6ef4ddcb6c53ff80a210fc01c93fe8a6b11cc29a84e4ae1f0c6410282428fd71fac5bf570d8ff21ff473b881f0a8a46cab85c4db086d4fce346859927e618c2b66c55d2d995c263429044880702440208402ae0f58c40c150ab807242ac53f50f9a5ce43e4a2a52798e16)) (q (ReplayFast.packedGroup 6 0xf48b341d991ae22bc1ab889e83a7074c2ed88ba83a7074c071802f003a07dc218862d058a07640f88dba83b3038c17e41d381c600bc00e81f7086218b40e9833b058a07a418e87550eca076413b80a514ee07ac17ec8a7115e075c46441eb886218b40f581f18a5e235a0f5c42f0a7e0094017801d005a37a446c88c303cb147c45141d981c600bc00e81f7086218b41628ee505d2162a0e9c0e3058a10c40ec863103e21b1c0f282e908ca074c6dd876503d1076621881d903ca118c2ed862d08ca038c16283dd07b61d4c3b281e9198247841628431085e00741b0870283d3229c46882b711690796071801d004a246c04185db11ae174445388af119214bc46683010d8259c20ecc0e3005e00740fb80250bb6020c231891a81c7179446b81d901c607940ec88d70bca0c0a0f2c1e90a5d06b6012867281c7038c0ec860b11ae179416281ad04f60c0a0d6c0e303b2182c162801d04e63b92071c1ad01c65c3c1628393003a00940f285df05fa02020f2c8d70bca14bc0ec41ad83b2235c2f281ad0bba14ba0d6c3130bca1dcc0f580e30ed60e840f28205058a00941bc81ad2df907ae0f582f3062607941bb80e30bca1dac1d0877303b2182c10282c5004a0a6405d8533061d0c4e2f288d703b2182c162864106070c0c46841eb81c617943b583a1040a0b1412181eb05f50c0e30b88aa83d71794071876b07420814162829911ae17940ec801d004a02ec80380d30c32177c38785e883cb17940ec81eb26ca0dbc30581e5058a00742f142eb87ba0f5c96f41eb88620f7417481eb0daa27720ecc2c50bca10c40ec862d0bba0e24071876b07420f6c7f4873b1e5107661c4830301c608142f282c5003a00942d582eb05e60bbc19083130ed61dccb7e8533061e3b940ec837c861f0b14320827506f204dc09e818283b3046c2f288d707120bac1908313058a22d41eb88d111560c3c45782b503b238f489e8bbc85d70c0c162801d0fea038c10282c50606090c2d58389003a009413a80a5028604f417585e701023dec17b82fc85d7179417580e3040a0b14012876b0ee60e8414c96fd22c615ba320c01d06c30d842f1c0a504e916ae18182c504e60074772858b86ca22aa1c4c0e3058a0c0cb8788d70bca10c400e8025071218b431885e30bbe234c0409103115e162c19d835b0d761bac459458b872600740128081113209c21c4c3192e1e0e4c00e802507120294bb6889902360f3404087cf0bce12f21c4c2750ce90d9666d8db1255e28f2187c8b511a6276c45742fd840a009417e430385d608ec48d42eb81c608142f282c5004a118c18785e70ed60e8417582fd872a5bf2175c5e511ae118c2ea830f0bbe179c17e8389039e0bac0f2858b0d7a0d94486891111fe3a64977830286cb1af44fc85ab1252241c1a683648b571af436e89db10fe240c4248e988713073c17481e50712184c2c542fd8bca23442f284630bce234c0718205058a190412182fd11ae179423183d70bce10c42ef862d0b560c3c3b583a1208a11942b0844d0dba21fc435873f141e1d2c31b870f0cdd1cfe0718205058a190412183130bca118c2f385df061e1dac1d083dd07b61b64358873b053519062f28e208bd324ac470891e8a5f232430988d08713243c49589db12090c3e2f2846501c6081423185d5058a10c41c987590cb60a6a103c38903cf1bbc0dbc8932315038e2f2843101c6197c0c782c511ae236445688d1119a3db444b884f10f6079c46485dd0ed61da446986b50dba462c18788af113a07ac36a81b714460e44baf40e38bca038c1cb87450a5e1d4c46b8207116914be07183dd07b60e5c39f86b10e86235c48588ac81c7038c3ac875511010e066fa82811861063e1ee83d92ee1038e46b85e5058a10c4017801d004a00b445a88ad11a20abc071818f040e174c3a9865d119a119446186411c9215447294207915a234415783810862234c35a83090a5e197410385d50b921b7494e85e88a5f0c2435a839d11660d0c90f418f87ae22d41ee83db0e821cf4358890b0ea614cc29788d3114622fc0c7889f1c3a12b445e40e391ae23e407188ba921722d42f288d1055e0b14217802f003a009401687731186174c36488cd0a1a22f432084f11c9d23e645688b50bca23441578381004a3bc41628431085e00bc00e802d11f23f1c48587731186174c32e88cd073a19044598e491ca60d0c2a48cc127ae393a485c75311a61ad418483af0fe621ec36e48f98bca0b141ec8be91ade35d447c8465292a585a47cc2c51aea35c41ec96651add038e2f28fc107ae009401683d9084623e4785807d0a6614bc07148f98bca179c3b948df922e237c25d84b91241237e46f88db11c512a61ed83d901be12a247ac6c10d6a241a44cc01d014a5db47e54869805e0074012802d10d12206017801d004a00b43384869916a230c0ce889c8feb3b9433ac229115519ceb39829c8ce312f4461461987b60f647f5458b924e242c49289db12010bae46b88cd11a6232445a88ab0d6a0c2430c85710dba4bbc2c542e985d223e46e288f485d30ba430b8615124d0b1617588d7047e0b1448d45e991a20f741ec88c90bd2184c2e086370ce10b1634c88d1054a113423185df0bce175446488d3119a184c3398675115a21a4162887b116a0c2435b470f8c262322175c2a5114e) (q (ReplayFast.packedGroup 6 0x22bc31b837f03cd00b60f483710445009600e80e30e9e07c436883dd07b61ac437b81ff0dca0f6401288771e8e23641c687372d9e22b2012c0e30da20f741ed86b10e3207c418483d70dba1ae450788bc803b038c00e87190e463f3a00ec0e3003a03fc0178025005a230c08681ad0eb612f20d6c02f005a007401288c31dca02940718465035a22bc924837100fe246a0d6c0ef116a2344071801d1dca02941ba81ad097a1b140ec41ad81c6007477280a506ea087c19e81ad19a9076607788b501c60f741ed8cc10d620cf437b88b2821b03bc45a80e3003a03fc77280a506ea0a94431918111024f2c3a686c50eb622bc46c8a490e661194468838511661b940ec40ff81de038c1ee83db021a0a9445a88810d8a1d6c3a6846511a223641c286b12e4a1c6c37286f711660764457831705c208d407f41e583de232207fc3db01c6220436283dd054a1d6c232871b2e4a1d3446c80ef116a234435886e5070a1bdc45981d9115e0c5c17081cf005e00b400e8025118603fc39c889b0ef2225c3e188a705a20c1475083af043a228c43481fd2799076619e82ff19aa336c3f8866727b9043607788b5040e11940ec80e303f20dd40868cc119aa23440d6c66d2e4a336a086c0e303b207e410381ad03160794b92821f01c60dd445986f7021a292438a88a30d8a23241c193e511a5087e07188b311a20d8c15788ac83cb038c19e81e52e4a081c07181d903f20dd439986f111a2038c0ec81f906ea09ec0e7833d035a062c017801d004a00b446188d901fe22bc9ea924906e2225c44d889d114e1f0c3bc830729a907e610380e307ba0f6c111871b2e4a07e43688a49043d07e6103822307b6038c1ee871b19825c940d6818b03b200bc00e88ed05621b143638a4903f20b5447742b184460f6c07780e307ba1c6c66088ed2e4a00bc00e87711bde1b340fc82b105aa23cc162838327c90b561a58365120a185448042c591de043447242b1920e0d2c47b420781c61d6c44041ff870a0dfc48441ad81c60f741ed871b03fe038c1ee83db035a1bdc35841ad835a038c103875b11a5081e10381f1043e088e45582b511a1087e66088ab067e22ca103c0e32e4a09da0d6c0e303b206b446d88c483ff038c0ec87250299079607186d1115d076607181e503b21b3c36288de83b303bc0f281c301c6227c1ee83db0e3607620f8c0ef11690796071802f003a009401688c3278259a445f84ab117903be071801d005e009401680ee83b31ac4217802d0dee1c6408b8b6e836b0f5c1ed8918835b1b3c1eb83db0a16124207fc0ff03c903be3b1875f0ce1038e071801d004a06d404180ef0bc206b446941d3a73233020d6c1ad01c606d4017802d003a0094461807f278212c445f41ad81c6007401281b5010603bc3b385d70cfe17340d681d9116a235c35a93f110fe1f1418680e3003a00940da807f00e203bc15888c9119a22ac0e98f0724ae227c45781cf06de4e420d6c0e3114e235c35a81b500e20b1418693f110fe1f1411181fd035a23f20e9c3530d6a1b7443c883907ae0f6c3ab88d9249e22f416b886d115d06d60778697123503fe28b851b095222fa077c0ff01de06d407188d711a2087c48d40ff836a0c3a077c1d301de03fc30581f103df07bc17540ff81de118c2328545208a15847e381b503a60b14218842f07ae00741ed802d07b2081c0ff836f06ba029408b80ff0c5a1b542108489117a0b542408e411a62392c8b48bb885ab0f5c1ec8e35161238ecb658bb483ff0b140da84650ac241141ec83db094207fc72096171c9507fe16281d3036a3f1c2328561208a081c1ec83db094210c41eb81ff0daa1b5c3168e451c7a394424094a883ff07fc1ec83db08ca15842509045036a074c07182c507ae007401284891ed601fc45e848111ba2c2407588e2840f0f641ed84a108620f5c6b68d6f1aee35d46b984810c5a126436a8489122907fe077846503a610c421783dd07b60c5c36587530d621c0c1ae82e281df03bc82284650ac23f1c23181b503a6038c1628431085e0f7400e83db1dca18c40ff876b0d96176c358938d05d21c0c19680fe83ff11940da80e30ea607fa07fc3d71aee38f45de8e511c9a00f43f6918c81df10c40e980ef06ce18c41ac802d085e0da408b976d036a0b141e188d70606227c6bb8bbd023a34d2077c0ff1f8e03ba07fc1d30622038c16283dd07b20f3417a8391224a1b5436585c10bd503be07181d312360074012807f01de03fa0ecc0e3114d06d607188a711ae074c07181e906220b14218842f003a0094468832905660e4c455975f06ce466c316852f1192076466d86bd11660d24375889f0f9e3c5c53b8fcb036a22f4451807f113a1434278830b16661c3410b8f491121076600e833120da09da0e9c31311ae074c47a80e303d210bc01688a711a2234c45793f1056621e4455883903b25db41e1836d06b6227c08b88b3134a139c83041d981c6229c0e988d3061a0c4c46b88f5115e4fc443c87dd03b20b540e788d1056622ac0f482c506c222cc37586bb0cd219b41038cd511b21d6423243619f76236413986e70c161aea0ecc31301c6229c46882b3115607a41948393115e235c1628431004a0cec0ec834511663eec3ef80bb2dfa083c14e431383a60c3e07181ff914e235c46881ff11a50c063338bbe83d7) (ReplayFast.packedGroup 6 0x1b569058aaa8da714bc35c46d184ce0372365c443092639ba363cadd0ef9149626384990a4a0fe439a86c18b5a5d72350d19d1c1d19e6602800b18a1130e33c8ca087c309f4958438d871a321c1f084c30d3e44c4643838d07c2130c5d4469f96b25c3454344c38986191e8988cb28987321c26186472e1a2aea323cc870d422ae2261cc9d190e10e48f1869f0092166c1fa847b156e10e48f18557103e205c78f881b100a03ac1f1d45500f2130c2d682130db61a2c2f543e187c244c470643e19b5237dc2ac843908a6207c78f8ec916010e3621c8647071a1b14b248c872916206c402881d0ff63ee42ab85ff087219dc92e8481000200fc1f19501222a0f840968cd90b9a34421c6c647071a2d9a339c5b521750e3604885ff071a09bc95c90d70e5e1c7c2c0858f0d7234f48d9881d0ff60f9c01f8ca6871b321c970920b158a0e3433946478c8e10e46438cb90d821b16a958b588d8310e4360952b19391b0621c952b2916206c402881d1f72155c21c925d09020004a809115195a31c46548b83230a2faa323cc870872191ca9586bba4162ada323c6bb25c2207c78f864715891aee9058aee8d733b5421b46b78e0a460a35ac7211e4d1a86a4591df1d911a7e650881f1e3e19e67648afa8ceb075c52c46738cee17fc40d911b17f10f862c083e12bca18b2338c041205d19be096812115a5195e0478e308c8f3b2c66446418e6218b231fc6650c2d18ee21c95448c3315347ac46178872026c7ac87890a8a5b0a2f4c95d2b2e25321f9c41f047e01142d081f507e607dc12e90d48bcb56bc64c44a99cf60fba0f0c4a928ce08ec2d08061239e453a00ec01d03c107b600e81ec8bc7007485b40d1803a0342201c01d0805175e00e8eda8b9b00748a045c9803a58622d5c01d2b75162e00e91128ae7007432b452f803a1bd228fc01d2479146e00e92548a1f00747684437803a10da0efc01d03bd00c600e803089d717d4333808b0076095c91d8f870f121e2cb458d2c897b3e1c27587888953107c75b44a18e62124621c8491048a5a9c79b8f5b250a199423d854529811246312881d110646cc33285452b411226135931e886b48ac7e84329803a19dc76d84350651111621c952a886319acb48442f890e167c52643dd9cf6143a1edc4391dba162401f8fbf0cca51fa1eccedd1aa10f5e758881b28790f3623d83af8aa63ff4a1e43ad90de206a1c8c5ff07210e4e2408afe872319e488041d982ba07621c6c38d003a3e9c76d810f22750e360a3913a87131c0419b4385898e152427e437f8902154c93642eb826e0baa1b8d1f306df1a2c875436d803a17fc76d8677086a43aa1b3c05709a63ebc2ae836721710da683e8067052641bc341817d1d2e4884168434986c20d221b3c14f092a02c4797925e86cb098c9684353900e432c40643038d1e48dc2da8302819f023401b843907a2207440d8eb1100a2b7475c91a928aa497c9b982830c8e0a14067821b0fce45ac1a94363a4fa0d86046803700ae10e41e8881d1036207c75888051e3e3ae48d4945524be01dc101838b019e086c3f287e90f56214c2d785730fce4a24264816286bb2b74afb435984ce47fa1a9c7e509925a52103d23723fe16b41228206869748d410193730d7e0c2c3bd4349887249f219cc43928fe2bfc441923526e615c4361881f04023c7c912830b25890cb6269921c865309c49154317abe6497a189c21721f10c46a078ec8861f0864ac4430daa8e4b92184d1df28590c1e0979042860700742ff80932ea240b217fc70b0c3a216cab742fd8e2e43b2175c4c918dd0ba60fa81f303921b5c35842c1840a0b0412142e38e4e5684122959d250a0b5e219970085ab1b4c80c42c58dfa4dfca2c95c10b923c04a6342b199921204661400580ba11143d480051d6509ee8f496e084470f442639062843f01ac926827d1e961032103d45506723e7a0ffc36d04e107e61278dbe83e30954b8841ef8bea59d430d41e9887239dc95d41e7aeaa27820f2c1590c7507662a496d0836f120465341b59036220a0d6c45523d62bfa0c7c03f16b1061639e8f28821b0bcc7fa40ff98ea33040938cc881df320466d812719f5038e09b95ea805f0a0401e9120805b3c2c2f84025a3562164a7b401d803a038c1ee83db0ec21d3c0f880250b5a00bc18480ff0da200b446888d92ede0e1407783ad2e4a1ac437286f70e6e22cc44b833f10f622ac35b81e481df1fc47a387f310f607c41c2802f06120094071801d0ec21b7434f86b90e6e18fc0da402d81fe07c4071801d0ec203bc01640ff803a038c3a788d9005e00942d681f1003a038c3a78761070a03fc111821f0dde2344457976f036d03fe01780ff115e043444b887b231504360f88385005e0c2401285ad003a038c3a7876111a25dbc459873723164fb435088770696212c45585af06c6288207fc1f1070a00bc4578309067a4fb2017c01d01c61d744694025803a038c3ae88d3004a038c00e876111a100964668025005e07c400e80e30e9e0f741ed88d9115e229c1c2918b27de21fc1a5976b0f8a22ac37b83630d6222b436682fd2b8900be012802f03e20074071874f0ec210c41ee83db031e172432f871b01fe22bc46488ab0696061207fc1f101c60d8c160976b198100be0f8801d01c61d3c3b080ef03d2088c0c7821f11b2)))) (q (q (ReplayFast.packedGroup 6 0x1b9e04885c90dce04e489d920b15911b9e2ac96d102a2320235dc6e7190e548c38f86bb0f8b06c45f546bb8d76321a38fc44d0fe22faa373cc870f8a1f7c01f844d24161b9c3f887ed027213645fd92dd103a1fec1f2847b0a261c9c5fe46e7807e1b9c38f47ed807e11343f88bfb25ba52ec40d858110261fb43fac5ff0cee43aa3f8c36d017d1fb6a128c088fd317fc87547df990e02442e4920b0e3d1f7622687cf817e2ff238fc44d0e3e2ff23e2c7c506da2faa3e2c3df089a1ce49058af28f5344ec55f47578aa24a547ef95048e3f585456446e78122172413386d124ee435c9a68aac8dab0db460e46c595e60db455040af871a321c057871f0d8a1b9c64d970d0daa156455c8493048a5b1c99a46d5a8d2206c75896390daa2bea373c6c5190e1c7c64d87570f521b9a3e1c24525a207c23d5d70d15711bc63788a9a8eaf321cb868667157e15649a98823104a1f643db8041089a2fcc221913b00be330c08d81430eae3342362cc870f5632b4b868acb0d8a4d9c64146c58d8a51a23d5cc870e3e182c656970d159633a45ff87a78362476a38fc71f2542326a1a5cb83254200e41a5471faa4632b236ad3671a3d1b1e01b96008c4f05f474b40af997a0e343138c870daa1c7c36380af24ee481455f40af8f4e44c4024965b014a463c08d8af915ee2b3c1d580ae8f4f01742ac96331be11cde3358fa923d23ed2363cc870e6e1e9c01b913f23be1b1a3d3d20519411cde64d96ff195d1c7e38f8ce922622b2a38fc071190e1134079855901d624ec4a084230b3642942848a4c8dab0e343138c87089a0f7c36a871f0e6e00fc3d39277084603cca34881d10361fec4028add07ca4b6c257868f14011e9e01f8b83190e01748a19469103a1fec1f2847b23ba332a39bcb83193a49dc55b471f990e0e3465685590d161c9c01f91b3103a1de43fd858107ca43ac23d94c502725b440a88c828d8b47a4b1c4627990e189c39b871f0f4e1b146298aaf0f53107c2ac94832d9244ea362c44d0f5206c436247a98f5209cc0a1913b16091ea69b58ac88f4f113438a8bfc8eb7110c05f47378c4e32aa38ad6150d8a02fa313cc9b0e6e099c3d3871f0c4e1d6c9b380d10e29189e393868b157e189cb0347a78e6e09bc1338727190e00fc905877925c2160440e87fb07ca11ec8ee8ab906de531409c871517f62f9c0058bf08e6f4dac39b4779807e51e49704737990e1de439b803f25c220743fd83e70b0251ca3bccc870ef21c9c90580370ab240f48548f1f103e116c33286350b36383a3bdc66b04324e823bcc0f3190e1574249844d0846156407589fe8eb744c461646278c4e5b12068c0410122465402f8fe305363fa4178820901a201fa3acd277240a2aa239bc49315f51c567d38fe3232e508236ad20b190d19561eb8eb8871b0e3432a8b5a860319b41804655990e1b9c65c8cbd0daa1d6464d86550e6d1bde79d8fc48cab4cd43ad86552e3e32ba32ad335083e520c3ad847b0b0201742ab80410dee08fca218ec5214a124c0438061023609148bc8105197e1a0c32a8cba8def155c0f88cc10e2a1bdc66585f30a1d1d6e2c0805d0aae10e43369295049657b440e8f4f0c3617cc2878cba8e6f4cd42c08ead2a4e3474756805d0aae10e469c866d252a092caf6881d10363d3c758861b1d7217cc13e8d2b0e6e349a3acc6d519721b9c6438557089a1d545f646d5997a321c65c86e70daa326c7968cb28dab1d6c3ac86d50ef21b546164779836237c236ac5890da91d6622687590ecf30740d88db28eb71d6c9228cb28ec315bc46043279c1e4614616410787a210e42ab9295103a131c40d88130f4e422c090943302aa0c9c083475b889a1d6a3afcdcd2c2a308a3adcca10eb358545f540a384c604dc051475787564e84b7981a68eab107c020805f137e15bc8d78f7a8e87309420f9335036219c46dd96a50cd637b239fcc53036238f239ccc252c2a373a32ad0a50122143c0688ea30ca91cde33f8fd28e3f5c3464347158e160124a4183f10e1f11ec2c08f8b1d7d1c3609b90a48def21148bb933c8dcf321c3738ab88deb09549c346f188862bda377c4df1dee1a9c375c609086d1b9eb868c9a8dcb0a4c83790a502364e0c16846cb955e1b162218b3a81d3015c01c92eb28aa01dc07483e686970174a0a866710364904758834b23511ade748844318c91a7e99c8ec9184e1df21c6c38d0d961a7c35b913124ee2ea235bd27708721b1234fc38d0d961adc34f8c868d9b446c5a146b784ce10e4643868f0d9a1b94024859b28ba0fd431a811b08f61ada372cafb2e1a3282366c68f0872321c22683df2916108c36686ddaa562ada366c81f1e3e015c01c910d0d991b56a45803f28f11b2e1c686cb24ee2eb2366c81d10361fec40283e720b20ff2365c38d190e11343658b9d15261a3c01b8559207a1df478f8805103e515422d85ad0d9a2f7c2ff923722362d32366c44315ba2d32365cc870d96099cb9990db0d9a1b4433e85ff01220d642c786d31a7a1b546e58b210db746ec73546d58daa5da48d946cb84ce321c22686db0d962fe456282670d1e10e4653803724221b74024859b21860fd431a922b0d9e15648ce80eb207a116c85a877d029e05444028add1a9a4b6c747971f22a2239a36ece6f0d8f156481e86c708b51b6e643920b1589) (ReplayFast.packedGroup 6 0x10da3aad12b1cd51d0e2a281ba8e2b1b1c38a47379bee033ca1e471f8dde36f4727871586923112377cdaf08723b2478f881f0dde50f471446efa4fa319a186c4390619181e43193b1008e321c053918f0c0e32f224bc4971021181e3779415196232bc303811f18e5181e1d586068ddf3374641811f19ba333c1d592430c0f20943db8559034e03ac55c40798bfe19dc88d40118ce201e45ad88631972321c30386ef195e0174008843921161c52377c863190e32e430386ef0872478c40e8fb90aae1684526847b2a023afc38acc732c7632c2377c6070c161134373ccb30dcb02fc5f646d580724dd2362c1b117f1181e9a48cbc86e713743038436869702fc67341d3817e39b203cc67100f20dcc5ad8439190e0d2c2d092cd08f61b1402e8cb90aae00448f1881d10363ee47588ebf1d7209f436a8d3903a6097c11a828719611b56641870d19b91b162d092cd08f610e46438bf90aae478c40e8fb91d7e4e645f8434b97da32e465f8cb30aae4d4c40d8eb11d7209f469c834b157208ec657825f0d320b3235dd54315351a86b1d8bf086e701e433883691762321ca738373167a2ecc69c8ba486e72f7c5a6873717710da60538cbc81d3029c71340798ce201e40748b5a84d32f848988a9482fb2f941b48a9882f752e492e410784d60daa074c43907a2321c074855702f605f4083866729d24d4c40d8269098e0024abf426990c6332c8458cd904d258ec9b58ada820f321c074817b020e05f46438557089a1d54565417d88720f44a45881b100a05f4a74940b10c6332c8458cd92c7631fa0bed48b10362014aeb41078c16155c1e8844d02fa041c2fa93530eb6207467287612511041e22686a10d76182c21c844d017e38fc1b9810704d2350409b91368d4339ccb4e8b3882f703a40bd88630daa1a84643855708720f44226969f0b4215bc96693f50d8a2cdc58884990cd618e448e97168d431b540bd80e92d3e1a8459d46d582f6321c074948b10362014362940b19fd1b162d092cd08f644e408d92fd19751a862d092cd08f644e408d92fd1a0105ee0748c870d4205ec22680a70e2a339a0bdc44d02f61d6c708417b990e522c40e8fb904da44e408d86c502f64042362d20b19c91a8622686a1014e1c5473a46a18d4257c4a4546a1a41639ca074c6a101d2218c37286d50cce1b1236ace8f1c9e5a7c33694f9166903a6350860b190e1134074875b1c1903a60e7844d1d1e39bc2a8969d017e46cc59a82a5103a206c074881e8d4333f436a86a10dcb5a7c56246a1889a029c35046d5889a110c362866b19911b1602b957f19f11a863508e6c81d31fec4028f1f01d101e6338807916b51aee0d88aca8afb02fc661417d8c16073c226817d07c702fc659417da916207c78f881b100a20743fd8557089a0a9422180e919d101e603c8c87087205f42d0969f259a11ec2ac8453103a3ee41f18ac52a023afc559963b15790f8e21c855908a620747dc847b0c16024c90780031972540477b86a70c1210dc26284df11d2320a0bec863089a182c0be8ce3089a182c0be843907a233a466194e9211631e4b1d8cd086e738fc8458e5882fb218c05f4079990e15f403c84392a921684b4f92cd159211ec136913902362b148c1817b8e0a1a2c98f4079990e156404980790b424b3423d817b19f6522c40e8fb92a021bbc640417b8b424b3423d855904da44e41f1845b0cca18bc31a922b0c06180436785a10d6211b435d817902f605f40a381fb06e51aee7b8874f0a850f8e07585591036207c4028f1f102e0f8a03ccc8701d6339c038844d08461674671948b1036207c4028f1f28aa01e42d682130d1617b235bce6f0cd638e22bec44d2d3a15f464346a1815a1adc05f4679808a107c99a83ef0c8316442cf972c8a57053c39a852a865317fc33b83030bae0ca495a86408ce302bc5ad438d8d16270a1b4d131179d02be1c68c87015e0da43138671233a51a4b86881b1d6258e4563936718fd19c68ce8ca88c4f189c30583690d76321c33886790d421e9c20f948327ea43c45fd46a1990e1eac33846798c1610e42ac970d08a6206c409867919ca5094350936718091a86ab095288cf35c3457d467186d21aec64386790d42107ca4193f521e219c461146a18ab210e4229881b100a2adca058ca88cf310e46e6855908a6206c40288132816509457593671a25189e1b486bb190e189c350919d0d8a33fa313cc870d760da431386792e1a1b145fe86d503622b2236ad1db0d8b17fc33b859b2c0e293428590a48cf31b148dd8679054a1f7c1b687588cf31b148dd86e706da2aa4020965b188e19e409c87a88d8b31441b68e708c4f189c2ac86d50dca1b1489887428dcb126402480eb2816202c41484bf08f60fd42cd8caa8dab37a41b68c228c4f1b546e74369990e134c1b494691036157473b43698d76321c31386e52e1a1fb41b4871f15351fb6ab08c2c8dcb321c35d8627012217248ed970d01221724a948afa8c4f10e43f682a50fe220342ac8453104a1edc38f8683154241bc37291af0c4d20363b38aea8fe31a0c21c8ca10ab203ac229881f104a2fac78f87b700f2084c37247ed812217248ed8ca08fbf1cfc592471f883e592a373d52916491aee64386bb0dce01748a18cba8dcf1aec64386e707b6156490596d1156e054489d813918e1)) (q (ReplayFast.packedGroup 6 0x130c431827f83160f320dacc191f6e36aa0adcc87036a056c1b4860b04fe113427d8ef519663f3409f90bf157254643bf92c501ca512227dcbef1dea15f20dac15b190e04fc7e6836908723e8477a80a90066091455c81b51976157ca5a8f6506ce06ec23d87051e9e1fecad9933919d106d60da8cb2898709fc657436986d2062c04b83f70ce2218c1b4818b07ee025c338827f014e333224bc6a518850da60ad827f190e32bc9038cbc84ff31cc24b836904fe056c1fb80970ce24ec4658843907ee321c04b86712d3e1d5c1fb80970ce201240488cbb0c0e1684261449788720da4336845510363ac413f8c730c16321c152844d2c721b9a1b4c369092d130e7f983f48287050c89d449787ee09fc05743cd87ee02be04b80ae84ff056c77a827f079a552c65943db887219b422a881f1e3e552c26143cd84fe182c0ad8fcd10910d2e4148abe84ff056c77a815b027e09fc187d139197909fe152844d04fe0d2c0ad827f1f4600cc7e6836d19362ae41878cbe84ff056c09f827f23f22ff213fccbd04fe2e0c65f427f82b63f3404885c900ba32cc55c8c9b07b61e54765415b997203be077815b2a4e056c077827f18e60f3465e83d12b0a0124ba18cbe879b32f41e8958510c6062c65f8c9b157243ec1a48bec875f33a40c590fb06922fca13fc0ef04ce124c0adc15b196504f609e93148407155c64340ff827a57aa077c0ff0406056c04b83d107ee00441d7827f01de5a7c66143afad3e31e213fc0a72d3e2fcc67380f12b0a33a207fc20302b610e413f8cc318ea13242d092cd0aa649f423d881d1f7213ec08d939501fd09fe63983d1014e09fcac28cbc84ff056c077809707ee00440538cb3087232f433684551036201455c94550b5a2fb465f85a1052e19fc37182390bd503be639815b00ba10c4659808d012210e41e884c9079a03bc33684552482207440d827d04fe1f9c75888050be617dc2fc90f325064b6c65d85ad0b5e32fc33187e120e210dc24b86b312cd03be2d092cd08f60ebc08d939501dd0f36659913921ce046c1e64203812e0fdc008815b0406191c3e28cb28407056c21c8203198631d42648a2b092603fc13980490b360fd42a996ab24f9080e1018ab906bb1b1c64d420382b6213c0ad820306ba21b4973881f1e3e2ae47648c9a90db10e4436927d1036207c4028f1f28aa3b242d68cad0f422faa436c091157e2b2c43680490b3617fcb0383f50d9e1b4a1aec35d18fe5abc559435d88720f441ae92e7103a207c32b8f1f0c722b1c7648ca886bb10e4427835d0cca115440f8f1f10da015c998884b195121b633b8aca909f339c3e2ca2b286d0d7621c835d158e0c44654435d899210e41e88549285a20747dc86570be6212c02b8abf0b365982101c35d0406321a1d6c3ad28590f5e9558c8086bb01740ad83d106ba0f5c3e2943d1036201494185ad1d6246a40a7884f1f1e32fa427c05d07b50f5e02e83d708621f4466643d787ae32f402e884f07b51f468988cc287b731cc8798cba86bb062c02e83d106ba2ae41ed87c58cce5614920828118e90f6e0c583630d8e490c3368c71195a206c91a8eb10b5a46a496a814f1f1e32a21b1c43906c632721aec15b07b610e43e2835d08aa206c75890a3019e32721aec43906b91f1621c927d06c2326a3d1c2ad14fd0f6e02e8abf15762acc56484c90b36154ca1e9633103a2b2c7dc85ff0cee59820adc09707ee056c00842039d5a31ca0ecc041289e051c052415b82b632e20d9cca725423b7467e90fb17f205eeb6f83db19f1056e639954302f6056c023820304be42fc55c84c908720f440ec82330cca4d7c11e83b30366415a101c17b195e0f4426484390cda0766441881d1f721fec308865682b710e4a0f843903b2056ca958c7082b7056c22287c5156d056e1e8958509920a9464d808f08720f4476e951d0ff23ac440287a323523ae494185f702b6080c74d87d10b5d076643681d918e2491463a486d8c16113405f8bef10d749145f541d987a256140ec93db10d3327466783db199520a6a998aba82f720a4074817a905305ec431817b014e320422680bf26c6336ca3a886a82f705ec65c46dd80ae10e46538829199105eeaa183f702f61b741ef848b089a21a4020927703624da4a3a8cdb10d634647968c0890d7132409383af17f921a61ef842310b312044dd46dd99f649dc562417b995e1b740bd8cb9225610e442c952b17d5216642c8f2d195521665c1884e82f732e4222817b19511b7636e8ac4909f0e4465f484b887251320dac03900ae0f44b6f92d522a60f9c758860d03692126152844d0f562c14567805d0cda220c40d8eb1100a46a487992db029e2116581849520a120a6765877f0efa3c7c3fd8805103e580c99c48118b9238ea405ccb32a861b7621c86dc8d77202c35d8439155230ec1888c1c9017062c4088da315f637c4b7f8e130cee202a408cab9195e326c5c183610d3e46ca406c09707ee00423d4c66d0f511a7e9ff869e82f750b440d8805087205ea405c5ff0c6e202ca1687ec90170d846d147f198862abc7648c248da71b4c2da91988eb711ec2a9875a89d31514046803926720f9c0dd84e90c1a1f9a3f6d1011c1d18462a984810c211eae55180bf15f51ea621c93708f4f5044a164761acca3e3c581475b8e1656d4777475989ba) (q (ReplayFast.packedGroup 6 0x2a3421181151d9222e45e6877d0b92201488a8bca86930fdc33880af00220c345418349015e017421c82191d9200dc6bf877d029e201492f849520a20ffc27dc5ff0b360dba1ffd11517c10d26057830d066b1b1c543430d815e2e4203cc245278a2f02008c30d00f20044706805d087244c419a8e4d1b6e48ec3c48eb1100a3b1c8d4827d029e59941a48e4a866b44c40578643066a3794b32803b2c5618fc7464335815e44c4321866d2b9236a2186c30d00f2004421c83351b6600ec2a98f5904ae1f4471e4335a262333419a8c9c869319fc3a088710cc20d242d683ff0a850c3603c8011061a13a41f18dcf287a17fc33b976889d3094433695c91b4511167d294e2861b44c41868444898709f432a444599560f8ea209132861b107c898867f0cda09440578275148901e605783f70ce201e45dc9665177650f440d8eb1100a46a4941814f2ad101e60578bad00220c3403c4363878609c203cc0af287a206c1b1807917990d8e057913117610c361fb8671002219b421c84551036201483c92830b5a3ac48d4814f015e0c347c78bca861b19b420f830c8693136c82f9334861b19fc4e1401180220c341a48363161a2c245738b1123fe00ec122974886c70c341b18b0087bb10e47ac861725b61474598436386920c34a1e881d0f1644cc5724349861a00440578a97015e2a342ff867706c50c361a48035061a046cb59430d869200d4008863708720f741f18e4d1c7247fc122830c87c7017487a834b1bca372c8ff824520623e7c15690ee87bb50f44b78439103a206c40f83610f163ac478f928087b7207440f878b1e3e3e7c1598f96869700d421c936d1106397440d82a714f10d260088637015e0fdc338818b06922ef45c98bb906c250b41c88bba86930044057834917ba2e742ff8677282e4a621a4c0af0c6e0fdc338818b06922e5c1a58665015e2e841b4c5ff06c758348ff434b87ee19c40c580ad0c6e02bc441881b06c22e842ff86770d990cd6a20923a861b3e7caff8f590f1609fe3a18c86822b02bc5cb86c717690046008843901de04545868ae704ae00ecb158f590cca15240adc617161d0456128866d2c562b92077c0af150d004621c83f701de062c00892172bfe00d4ba082571b6d03be31b843901de00d4ba08363199103be0578b5d0d8e2d62057c0ef015e056c023811482b709fc077813902b509fe04b83f70ce202bc077836902b605a67d0801924ea13640b4411584be4ebc0ad40af81de056c09c809707ee09fc89c8335015e04545f7427f81de056c09c830d190e5bd413f430d889a02bc08a84fb01dd0456077815b26ce03bc0ad81392dea0da408a80af02b6025c1fb867115a22fcc54d830d17fd02ae09c84d91d76144431480ab1fa10cd65688670822b03bc1a580ef02b604e408a913906d211341f1811506d202bc077815b027244e45f98bfd2a962a6a08ac0ef02b64d9c05780ef02b60fdc08a8ad10c4d0456077815b0272136419a811501dd0d2e9b3815a866b02bc5fe8a9b0d8e2faa057c0ef02b604e405784d9227204561fb8097224e19c2057ccbd066a03bc0ad813909b20fdc057855d07b902be077834b1f9a321c02e9143199603bc1a58fcd190e01748a1815b027202bc9d884d9087219b422a881b1d62201405892db029e125408a8fbb0a8632ea057c0ef06960fdc7e680ae875f44a47e8434b81de056c09c96f506d20d2c21c8cab19ce2b246668ec90d3e48221a5c36906960f6c64e8cc32542130a1b4c0ef2cce056a19ac05d195e10c465f41d383a6319207fc651086d03be65c809707ee0044077961301fd04f6214861081ff03fc431880d01fe03bc0989139066a04f4673954315910cd609e8caf19661ea455c413d81fe218c09e41f983e207e2187c59b155d04f609e80ff02b6025c1fb801102620c3a09ec09707ee004407f813d195e011c3369243196220742d08fb91e9e1d6c1fa40ff866a03fc0ad809707ee00445688bf8866b056c04b83f70022584c19a880a86bb06c45fe433582b6025c1fb8011036704c485240ff812e0fdc07f801082f732b465585cd195103fe0bd815b026203fc89a8cfb02f6056c09880ff226a10e40d9952b195506ce0ad8131214a44d4673417b81fe056c09890a5036605ec07f8335193611140ad8131214a0d74a0a881d1e9e1bd457d80a31bfd0d760ad8131214a33a219ac15b0262429419a844502b604c48528cb2866b10e4a0f8ca082f7056c09880ff214a326c19a835d06d205ec76e436982b604c4852961316410d76222815b026242941b44335866a06ce0d98ce2866b00dc31b818b08720f441b0888308a615140dd87fb09d20eba07fc35d066a03fc2be8cc9031632742d780cf282916be0c580ad0e2915f61ae8335199218dc0c5836286bb0cd41ae80fe866b0cd465744c3998621a4b6f8edc866b056c02e8431066a03fc0ad9613087219b422a881b1d6246a40a78805250616b43b04369ac262bea19ad613160d03fe07f818b066a0da4056871f0e6e32721b4c05d086202b4377433581fe056cb098af700ba10c458340ff866a03fc65e4335866a0da436e8e0c86d301c4405433582b60da4b098ac901ff056c098804901fe17fc33b80490b36581c1fa86cf066a12321e6ccfb285a422467f4369815a056cb098ac50d762b220adcc7302b6) (ReplayFast.packedGroup 6 0x13b41b84445887200f457f847b29221604824811b17ee551c57443ff889a02fc3f843358872004401e9773066a004421c8391a4ba0da21b8c5fb23cd0da605789d0866b11345c18439007a5d041ef977304921ce43358aff08f652442c09049023609341228bf71b4100460088cae861f0dac6604269807601e2077c37129bd01e621c951a802303bc64d801100760924134401180f20044674430d8e2e1daa03cc0ef1936092401d807904d319ac8ea407981de326c008807883db00ec31d4079a1ea2b2c89880791a0507a68988caa82fb155c095948481df07b40be830d002209a4077866b07ee19c4057830f17060cd40f48a86861f19ac057805707fe5bfcabf84952ace2d12077c24b0d8e505440e8f4f2b5e160499a80ee84d302bc5b6417d82fa07b60578ba882fb0c341fb8671002202bc5d680af0872154c229881b103e3ac478f8ec903da05f47d4830f04d20cd48958a86861f18e41874335950244c45a841ed8872154c229881f1e3e3b2440d8eb1015e07b47d48b45150e011420f805f2c6208ba187c4390aa6114c40d83d12a7a212a0f6c66d0aa602bc1fb8a99008a107c0f68b5300be44ac5f180810932035c4de41ed815e598c5f18565137d07a6022805f083e41ac2ec89c2822b0dc48ee4011822a07a40088df1193a0cd418780af06d20ca405781ed16210da601d843904ae47d40ad8f59161e1564ab68c86866b327421c833500760da48988c870ab23d642298257103a39343c59212866b00ec21c8335161a154c7ac824504ae47fc5884335a3ea091412b85f6861f011420f844483db08a48fa401183d20454008843907ee30ec60d803b03da47d40ad8f59154a31042a98045083e12a461f41ed848a095c8ff8c4283d30454057843903d207b4187803b04920cd41c8815b2e823d642ac8c8722560ca4738439188720ca4ba08390866b0454187824921ea00ec0f481ed08720cd40ad8f590aa61d547c9433588725514590430f822a07a46d181ed88720c3c01d824903da0cd412490f5007602bc21c815b2e823d642ac8c87065255b459b444581260fbc32083f083db0c3c12490f5007610e40f683359eb215641b48c8683db10e48ea815b2e823d6433285530ab22ccc5988c870bfe175cb0387a103da136c35a430f812602bc18783290cf20cd2187c0af08720c3c1b49131190e1564229881d0f1611146f28229276d111612893b7194d0c3e21c830f066a17fc33b91ff2c0e091438291f515de2bc42a985cd08a611145664335956e00d48f7898b1f3d0c3e21c96af0a9a212c57784530002206cba088051026149457941e9822a004421c83f703d2307401d82492e823d640ad8c530aa631442748c4e83d30454008843907ee07a41878beb007609240ad9741066913a63939728866b0114898841f095231a2187c335007643d489982490f1a475478f86650cda1fc418787e8866b2a8401a836723de30942a18f9e83d32fac01d90f5226609243c5881d03d210e489897411eb2154c63241e9887249f4555415b8872186208ac011015e10e41fb867102b62d245cb8bb503d22f241948bcd022a19b4546845524ce44ac7d5881b16ea2f2c0a78813099e5c0a0f4c0af0872154c229881b103e204c78f8ec9151a44ac7d581e91795056e057815b16b90c460578b5c83d3053c8dc415b87ee19c405784e906d2056c0f48329062255b40578a950d8e2f82188c0af0b5e2a1a0f4c439150a0ca45d0866d248653e440d8b9f100a3ddc7be415b87ee19c42748369061a056c18880930cfe1e847ec83350b6a10cc26e84db03d21ae482f87210c590c46057843917b60c4454a45af89320ffa1b4c045083e55d20adc67f015e0cd41b4815a866b02bc19a44e9815e2d121ffc4391d92431492f43919b9e43d4592436788720d2601a974083d302bc21c8a9716a22f8476481710efa2014ab4933282b702bc5ee8a9706123b2203cc257007657ea008c011015e056c0f4834906ce0e446d98e3d2cca00ec2ff86771c7601e430b4391acca0e4464383ff28d2207440d878b1d6244ccb1c8dcf0b9a344a1ffc439211a37321c8c3ff09a6157c73b878922660e446e743ffacca39c42ff86770fd90d9e0ad81e9069259acb3283671b6638ec01d863f2c550d9e0f4815b09d20d26898841f06923334057898b2b0d0d26657841f226202bc128958683d3056c00880af17520fdc3388071015e44c4022841f266a0fbc2cf848503d20d9c1a4826886cf0fdc28b84990a9a4fd42b58a6c83d3107c02283ef090a4cd42cf9131015e59940f48bbb069358d4a7f827511e107a61fb86710cda0d24269855f03d10d260578bae82b7004422683f706920d9c1ff815b084638f445c96651021056e2d7803b0bf2578458886772cca056a2fcc2450bef47fc6fd45af95ce36ec9788543848a47fa1ffc3ff007648ec12b91ef2cca475431f8b0e87ff2b9c99b92f086cf0d24008836707fe150c87a803b04922c9433b96650afb185c5914543889a0fdc2118dcf2cca22e42e48dcc87ff02bc2a190f507fe2c122a1c0af0a860ffc5794543806a4834b3291ef190e3e7c122824d23fe336c9f08de886cf19b41a582512b922b921a4c011015e0d241b38a8887ff17fc33b91ff2c0e1cc41384367815e10e4b32836717750d2622680af002201741fb8349172e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x510c20f802307e602220dcc48521cd0656301875882f747a496a4163953206c45a9415b848a027208ac2890f5a058a067d1af1efa3ce48ee40af82f631c203cc4cf045500461fc8079019e482c03c8011054a0e9c05780cf01ae4b0c92c811b007a0ce433281650872321c92e95472d5e46cc2a2811502b647ec6f1415b848a046cb4b4115a3f637a206bc4390f121e344028f1f0ffa4ccc82092c520f64424100830b0ae21b0c91240cf815e004403c8165074e58dc2268af3019e321c2218d1b15ea0c0c57740af80f200f421c80af00ae0d4caa383fb236612cc2559066815f01e401e843924ba00440b283a72c6e11340678c8708862a9c12980ae819f004403c9637007a10e492e8b0100f200440b29637089a0fdc1ef8423019e4b0c1d38b0509424f3a067c43907ee1e243c6878b100a1ff440e907b236612ac25c9173137a24ec02791fd01ad02be58080af160a0ca42508b1a80f3326c08a803b0022056c0dc80cf040e00ec0ca822d00f1033e0088c8703a607b413480cf287909a6122825704a62ae4898823f19b60efc26182c883a700440e9825304d2166c3a48e0284d3095c71341d3990e00ec0e991f504d1074e89881d284d3026c3c48eb1235220143c591d52caa19941ee8b34845b095c58091311c4d06e60ad8115002210e470681b9032a033c93e41b9822a056c706803b0372081e84f92128373004408a81b9190e081c84d953f15f5081e08a815b0372095c1b48b24837307b470640cf819e0d820adc11500760044116815b17da081c18891f5048a094c1fb896f190e015c21c91ef0aa649f493292eb103e039478f8f97042606e42cd90348373336c1df81b91a51081e22683111c4e1a3c10391f5048a38a4b5784431c4a3c4411e91fd235e45520add5df02b62ff48988aa282b7056c21c928b2475056e01d8aab2262107c632825711d601e4633815b190d08b608a803b002210e4116855908a620743c592131c1908b6643822d04d22fcc643868f23ea0914a6542698872558401d8c4f1552154ca9f8f5904a6311a116c39100760a9421c87df045a095c0d88f7f1eb108b65908aa9164a13ac1874115822a321c008822d04ae09a40ca8cb3197a576489893ce84d3004408a822d04ae091464380af04d213a48ff920d06ba2c12274c2a509d248343ef426980220454116825304ae321c152844d04d21474898920d0de232fa28ecc87089a0d7490686ca89d30ca4616426984d21a3c61684432c5a530c72c42699cea110c629422d822a09a46434115802213a407784e900221a3c08a822d23ea091484d81412d2d08b6347803b045a026c3c48eb11d7209f484a84391eb2026c3c48eb12352201496d851d1cba2b742be8b2689d30454274803b0872026c7ac81d323ea1e24758880523524b6c0a7851d108913b626c93d686d3074c12b8ce683a7004411f803b015e10e404d8e5d0f1219947588eb904fa42f20adc0451d81045600881d3022a03be2cd868f01dd045600881d3022a0fdc0ad91f5045b091434783cb0e4e15aca3991ed0bba1dca0adc1b10d1e113421183cb23f21c9c2b58a3b135a05044e382e7162a0d344cd4115807630b4aec811523ea094c61541158b3644c49e7815b022a2ab20e9c01103a60da4276866523ea091412b8253047a336c1df82d3059e08b41478ea889db00ec21c8e5d09d3095c65e4391815e24b48fa4369a1f606c456481b111d62b2a187d0fb164d074e00881d3061e47d2188c25723e9074e55183110cca02bc11f81d3083e510c835905d0b3e1644169903727ae09e20e9c23f06221994152803b0e7e074c12b905b02b631441e59095065a413c7d7828d0dc6527a188c03b08723974187c257186d074e62a88eb18a500460e9831103a6327400881d309d20c3c01e843909220e4401e843924ba47d4586430f802213a418781d31ec6094c660803d087249742508368861f13a40e9801109da321c21c85591eb61de412282530b020c3a276c4e903a6004401e80af08721244276912b09e6392c4e8815a89e700f4aa044eda4ba30fa274c0110eee074c1ef80af089a125c1148f62895315ac4b6444fa4ba2f6a222d25d1699074e0e983f9815e2d6a19ac68b29bd074e0088439007a497400881d3088a0cd41b48f372b460c4e961878b103a1e3478f8789100a3cdc74486c3087200f4ba0831320810cd6008843904920cd45538c86866b004421c803d04923d8c0e98445066a497421c913304923cdc7ad8789100a43d459a8aab2b2212acb108b3083a7074c0088445087200f41c84371a4ba2742120c36b1b85074e0088335088a074c21c803d2e820f7c2268f5b1cba3d8c74486650e7216041b892c30f12201412041d3807a10e4ba082491ec644cc7ad8e5d03a63a243328789100a0dc42c08f6304833cdc22785ff08723d6c2a283f900be40a405e8ef11d52090437183c92b490fe679b84391eb61204ac884ab18c60fe43a086c0889f113c89584812b223a3a0e9c3df0872113492e81d2888b004422284a909231c9c24844a9887200f4ba08dac888b10e4008803d2e82092472e8f630cca1f7400884391eb60ffe2a282e286e3156464343358872004401e9741011619ac5c192e52ee64124a488aff103e0914124824d1e3e0cd41ff844506e2551c57743718d8610e41e8847f09e6) (ReplayFast.packedGroup 6 0x74423f91330f1a3c7c1f18b292532315a1f1c249295e00ac899878f1dc217fc27483e3189a31642878c070cee581c3828d9689d35cf4899447f96962f445478309887e49f48ef9298844f0c2494c41d18056385c0158b63007607440b2945f187907461b3802b16c6074411342698bfe2b5c23f8b1c844f09a41138c3d280a34ba113c03b0bfe19f41138c4d180e11feb03812509921c146a54227a80a17fc1138d3a84d317fc58e8b0b044f430c132822683a300ac0e88165198907460e8802b04d2382401d85430b9a026c103928a83a300ac0e8803b1cc2150cb9f41d1805638242a4843b0076150c7ac416182ba15248f2415f879e00dc028808d0a9250b48f2881d103e057c0b087fb1e3e4ce41f38a7f08fe086c10a81d10ee9130eb8380ba894300fcaa6449784922a9a13fc27f2de112460a8815918fd0f363c78ee10f6a1e24409812b02b211241e690d2891310fc0ac85510a4d11ae1248c128887082c20643fba2221fd21fcd6ef297509a604a8e7d04d239821fbc02b19890f7602080e287b7369470082471be50f368b2854a872300fc1bf4367a4a60c5a1b0c0d51b6a09346e0434b87ce1604a1f433984e218d218bc02b19690c4e2a484c71ffa4d6a185cef705a90ba60928d2e84ff09246f9425b80562eaa113cbab1f7a38041138da4845b17fc9e44227807608761299544840f10ec21f8c5883eb20747dc8206838f1ab406441c58bfe46b421b41b984de4f120c8c1591e41048e2c087f48113166c04441078492369a06bc2f905e2018c064851a819b5a0432e40c38166293498b862c816702542ca843681132934b82862c80eb122cb37895480971d042b0853e805732dc009c0d707f2022400983670022073c21c802b0b42012c05992f1038e1154a0a8615118e5cc465f404b8056035c008801300962fb406180750cce32fa03ac01101ae00ac06185a107f20224009803500ae10e4226888508aa48d472e811b103e16b412c8cb11e3e089c65f82d900ea110c7bc80e524d5030e049973080970fe4044801306ce32ba015c02b1971004e06680d70022012c2d083f5090a030c21c808907f2004c059907f006a071c2298191190e3e7c22a827f048a046c1b08ccd1eca08d438c82e8819b030c0158cfa8027030c00880d70b4206e4083808907f211346818ccd17fa004c22191f5046a1994a1840c38022035c0dc802b01860c4c65740c3a9ce3322009c3f9011200d402b801101ae012c04581cf08720f449b6888508aa48d472e8213103a206c40f8201048a07d44028f1f038a497c03a801306160334235821d0f7e1f0406187c90246096a0dcccbd0022035c2d0802b07f2022406b801123ea093465c8cb10b5206e431941078056035c0088391009633ec1168bfc8057022421c83cd07f2022401580f1024a046c18b808b17da31cc65f8b790bea1e9c65d402b87f20d2c09781250236022421c9217190e035c0088107197a08d42d0826129b2430c9f48cb117ce10cc015410787f20d2c09780d700220ce46668cc10b4e041a19cc3f90112015c21c83390022035c2d083f9069604bc0448439006a39741228cbd06d632c218bc08908720f3421c83f901120c5c1b380f1024a485c6438caf17da3e146394317811210e418b83cd8166071c93e439181ae02241e683f886730f6c93e4317862e0ce41a580d7011210e41fc9217190e139c02b812507220f368ff824523e90e466668c8107b60f321a5c0f101110ce606b83f9011200d421c8e5d048a47fc65e4317811210e41fc9217190e035c00890d901e22ff4092906f02ce3202189c5a90372098488f90c28607169c181427f85660aa482087951d7102ce1fc80570022073c21c87890f1a1e2c7588f1f103a3ae47cb8455055a02ca0e3c3f91f3e00440e784390a31035e65983f9011200440e780d706ce289c06b808907f20e9c8e083671851035e1fc80d7015a05941fc80d710e6046c04480350872071c40e920b04fe46ca0e3c08901ae0c5c18981c719990c5e1fc80350022073c1a5833881af022421c83170112035c15283f9006a00440e78339197a0c4e04483f90ff644242c0878b258609143328391245641a42a295472365035e06b808907f211341ee878b25860c4c1fc849107210f7621c83178efe201c40e831725890c4e66d824d092d035e06b83f907221284ac740d787f20e44250808900ae00440e7844d092e3b9c18982b307b6035c82091b302361cac3bf85450a2a1fec9fc408981122ae20e3c05d07f20d2cbb383db1ec646cc1598c270efa4102078d6b507f1035e1fc92590f1a3c7c8248011039e015c7cb82b301ad022600881c701120fe407881c7074e32ca0e3c1c7204a00420e3ccb3087203c41fc803d2e8232ba078ccbd07ee00440788637038e44c41ee80f1196632bc1fc84a1007a10e4bb9824d19610fce88f843687bb44c41c8ccb9196613cc1fc41c784c208cc021859d0d1e588c0fa81c7039217042f587491ea50da6345848886c3599467f40f181e244c465e435dace63bc21a9c12b19f90c462ce8106861f093470140f1996603c465e849107f103c665980f12b6e0fe2078c30f190e32fc5f680f100210c3e65983f91a3632e2181c7312e950a264c782ab135909a626f9582845b024cb9742078a9256f20f6c0f11689074e264956a8113)) (q (ReplayFast.packedGroup 6 0x19dc044420d805604541b38afd0056045467585ff0056007c08a85d70da20f6c10683670cee331410c8cd3071213141948c87052e0d2c31685812386337a1a5c72107920b9c2119610865338242ab812d0432470c2c0862d0e0a13f4770882125ba3862106c02b022a007c2eb84c506ce2b44643820d16522c5c58e812d0721083608a801f15a2321c2eb84e109c600ac36883db098a17fc33b8f290c5a1c14669820d04320eac1948e7d25ba208c3ec872105720f8487e4329875604b42ab84fd106a20dc3ec87b70572403c7ea420d9c82390c09692dd1f4a0e1208ac115003e083419480cd812245342ff90770cee0332194c20d022a007c0e5c091229a138427185ff0cee3ca40e542918ade34f44df420d841a007c048914d00d609fa106c1c5003d07460968ab4838b02448a684e109c617fc33b8f29245618b4048914d038a17fc0e840cd8b7209fc10680cc84ff16e4bae840d0df614d20fec2e70649072e31681cb0e4243f20e5c5bf0afe072c06641d18c561c8487e85bf0afe006c05241c5821e283208ac01f06ce045489a811b012217fc33e8267229a5374297862f038a1b440e881fd21d22c8c5548b21075a2b520fec4e508e61604262803f20ee16e413e840d009e0f9c3fc8eb125820dfc55541d1823618bc26280b302622afc3178581007e074459894bb15c10746419855715c5045600f9135023600dc00f80910bfe19f4133914d29ba14bc31781c50e0a1b4426281d1022a1394239846f20ee5a142dc806f04fa5d742ed874f04fe07f4627427f90c24afa0fec55309fa3b84410942d07c5074604885ff0cfa099c8a694dd0a5e18bc0e2858103a213942dc806f08e611bcbae85db081a1d3c0278861259107462ff867d04ce18bc048914d29ba14bc08ac4e11e51032e027840c803f007c65b40298b7e196a00fc02b003e328c00f8b590c16032cb1785b90cee17fc79284f3065241dc00f84e7005618dc0148299119607f42d9884d107209c419d87310e262352014d685022a368a00fc367003e00ac57e801f03a2007c06584e70c160d9c01585ff0c6e19dc19485b909e609fc06688cb005207f42d9833b0e62213446a88390e2509feb42811515f500a606a82711151007e00f802b06962d8a00fc34b019641dc33b83290b725d74279801f1e3a1034428802904fa00dc01585ff0c6e033446588a1116207f410285b3114a214c10c821b1e924afc5a340298b725d74279801f081a1254014873520ee09f4bb28291175e10ec1fa805104fd0fd621d8b3f099e1534287434b819611fc194834b005617fc33b83f5087600dc1ff84e923fe091430c44e9989a13a471a43ff887657e42a684eb1eb10fd621d803702ca385406a83ff1eb10d2e01580cb08fe0d2c1fa44eb848a094c8ff8e5487eb19dc2ff8ced0b92005c0148e092c0e166c396871d07ea19cc8f8434b865219dc01b85ff02ca0d2a274c05121fd11fe065847f09d217fc83b86772d0a16e479284eb09e60a6410288a5043237c2279c5ff086e4ad43fa44eb8cee00dc2ff834b9c2a03547cf878d0ffa0d2a274c329019511feafc938902ca41dcb42827d21363e7c3c48eb12c4e30b2148c67d20ee16e4148975d294210343a38e971ac6126c79485eb0ce63e621f1d68518a1032e0658c9a81bb3d6440d881f048a3ac478f948081970d9c06580dd16010456a4c816481bb045406e83e30a9a11fa1f1c0cb01ba13a41f18e851c1913a606e8b5b0196045427489d12b2113a69c4816488ff4b5c40d8eb12c4e09f483b43e3ad0a313a08ac0dd019613cc71240cb81960f8c5ad80dd06ce0454274851909d61524b42847f161113aeb4285b909d62c8a28cc03b28bd13a65529685049252bc554411581960f8c5ad80dd06ce0594b428afa81972d6c1f180dd019610ec2a4907704fa0454274921b20a511fe21d803b08fd13a601d851d1eb10456b4281651965032e2a983e3022a2d6c06e863709d2062cb4285b92eba1464065874118a114660c586370a3252bc28ec2491851032e21f803b08fe032a28cc43f2e2a032a274c11516b60f8c06e968509d214646b683091821146691c80eb2a4230ea08ac55301ba0f8c5ad86370a32062cb4282a502ca30b4065c03b087e014497692d7103a206c40f878b1d623c7c93280b11d8e29fc065838b042a045228cc0dd16b60f8c0b29685185a35840c692d687c70f8c263854901ba10ec03585b92eba103439a84950a1f491c22944f38b7213ae3a0975c87c703741f1806b141a16e4bae83f78a7210321f1c0dd16b64e247428df92e9e383a174c12509921e9213fd2c11d6228fa134c0eb16fd096e21f8eb110265c4c95441d186ce2a0a06ec0dd005633aa06ec25b03a20374134974f07ed09a60e8825b01ba09fc2a9836704d200ec049802b05d244cc3c78ee10492086433b803b012617fc7ac9031084a00343dd85811c12581c1f18705025604bc09284f9190e11ec1fa801919da334ca288c7a85d319dc2ff8e351c860f8c2e682e884ff096c0e880dd0056152421d827e88ff09247ac4269805600ec58591330f162074ba78677285a09a206ec03b01ba11fc87d84e9a846321a23fc5ff0cfa024c01590fb190e155c09583e3297a398a1f1d10f2c0e131486840dd807610ec2a48f59048a0372134cb2b0b9a09a20e8c3670056) (q (ReplayFast.packedGroup 6 0xf3c5838acf0bea15344d541ad8ad619b421d83cf08aa206c75881ad00724dd435f80512e4e41d410980e5248216040a7827d156206f20d6c43b159e1534267815d04b652da0c3c397073e32ec65b866d0afe061c0c8c0bf005606420c3ccbb072e32dc1cf866d087604fc2b58187257a1cac1e1847b28da1dbc4fa83791c6606b40de41878ad619b49658273030d18a633684230b7d15fe2bf86e48c4f32dc05f886a8aff32ec1cb8cb7073e004c2bf85510c0e32d49298cbe8aff3f3464344f3a48a36921cfccb7197602fc2bf8b3d197632dc1cf84f30afe10ec2a6929510363ac45ab9429150d13ce65b8cbb0afe13cc02196a30bad13ce33684f3002649145cc44a980262d2a1cfccb70cda0e5c2548cba86b700f4ba041ad829e06b20c3c54d149500ae05f918f008e463c09c80190152480c781972b030e0be4121827306b64fac0154187830e5c6cb4c839e8c3308ec0424617a4a633da012c5f500490e7e1cf802a875f04fc2b584d9245251b439183ae88833f345b2439783de11046738441072e33ea308d3ff2a71181e13d93be872f32ec3038441072e50b440e87fb23962c121cbc60708820e5c2a58518872f32ec30384412c4a32aa016c3970059183e24090cf20f1181e67a8441888217622fccd612d26368a12dc5f304b51776445925318a911062ee8cb888071064988937d0416100a1cbc773072e1da2111c08d00ba088c307805d011a110483c8223222e19122fbc013178d11d60098cde855b0ab47d4411788e611d408b45dd996e32ec33695648bb307bc659457f887600f47aa431386260dfa28cc01319dd0d261408a5083df07bc65e4317875606920f7c31706a232dc0f785c88007000c0038504832306440c0896483df0d2432591db03dd0c4e79e8523204107be28c864b069232dc65d84111422520c2c0847b0a8619b42a681ef0626046ca2e8245020a30e458383091b5d07be3368c33111a07bc71445198a320d2665b857f0691175e0098baa8aff15fc2e4c013196915fe336857e8a7315349314349996e32ec009853916c6004c57e843b0691129e8b684a68b8312d453745bf8a9a29c22dacfa91d150c1e0979361060d16ce0758f608b5f0eac41744f9898e151c38584f88b5319a42fa88cf22d516962b5814107861cac3de81c30ee60c8c07b4597a80e41ca2cac84328c9163e1258251173515fe20989c28afb4c94307880e8a971064b504543882216e477f974c86171044508948325e616441854539882219b44e145358a4a2e7a27dc82309f6206a293cbcb017e2d3a1c4c43f0cda205422a88230712206a292c66d049616240f7451d8502278228cc41100d610242db864b00924e3a287c24b020913ee40a83898fb221041c444f38832270a275c79110821f643c48c51071239ca274c0131c310e3e128879285db1044a88420184a219a42fa82810896215452a8ed31e7a3ea481093b50c9a08049aa8059071e0bb2156c79f0559136e1ac96592bdd135e98b95ee86a3516c1a8940089ab00f49619259048a046c31a94dd27b1127600f8b6c88ff1604891446ba9b6099411e4435803e32fa1ffc01f199d0fee10c939e87eb00ec23543ed807a528a1f5d11f220d0d2e4f8834a87c718042e0402b92d60f8c9d5802a87c726d4155899487c310cc26b84d50b4a18b2066c0cd0662025421b41f9854a07e20b4c13102d10f6e26996b8875b0abc78d439189b64562103c439040d00460e78010871319a441543858b1e4fca1bfc08d2e750db6305895a86cf10f4a74435988220fb21aac3cb2e890d461f59656855b023440c42398aa658120fdcbc32c6e3952015c2ad1319007e015801f196907167008df3049a2eaa00fc01f06a219dc2ff85b91e4a5d742ce90770b2e1d3c3a687510ca6071411c81fb093a4d5a1a8c6770bfe007c2ce862c869f4f4c286434b948e27ca1a3c34718a2361c0a88d3e868f0644608815518090d0601c803d15050cfe19f8341069e0d1c4d0434192f60d044be433f929e252c19f8950865324cc4c484bb13010c368a280308533287c50c8a1a84ff1ab42514227807a3cca107c30d21da1daa106d49f031214e410741f5841e0a6432f41cb9332267c1a1834d132d07163b9873b21d906e6668848119ad05864f38a130976285a091ca5714860d545394115886a18d2044c3a506a228da037c7951d8d007e65b802b022a36941b3811500562b042ff806f003e19dc0dc8115005602240b083db06da022427d8037012217241038e19038a08640e58c4d0246470a0e5c219006e35fc0ae8d20838b34bc61e8e3525aa3d0c1fd416180de007c2ff809102bf136421b4115803e0244037914d09aa16ac3fa408984ce58ba037c089005601bc65140cd8e020cca037c01f0cee16e4bae80cd04ce436cb99806f0ea2526a066c1150396033208ac091229a01ac0e2827e8113007cb248115011200ac1b38ac08113007c04485ff012210dc26d83730419022604481150056058470b8677003e00ac2ff815f0b36581c526870508f638640fa942c82bf00ac5fa8e19044e057c71a4161805604540448037003e099c86d858102c2315c1ac8e611d7a0f9a0b0c01f005604540448359185e382470c815f82c2057a044c01f0112175c26d809106e617fc106c6771e5218b439086d28113083400f85d70bfe) (ReplayFast.packedGroup 6 0x10647e6866510ae026c60984eb09a64eec988937d093e172c2e785bd05f63e24757832505ce1b5c4f844eb8f123ac43c8884110ba10fc279837f2b663cf4810852309d513ce2a68e72876f1a2c06d43af807a587c92293a718d90d26009803d1bb2403472e41879f9a0ebc06d866525861e4442e8349030e317c6308c210bea53da0c3cfcd075e4b0c0c38cf486934b0c3c687fd22124b0c3c48eb10692162473c85b518bd0ebe2c783b717b10e1e20c898e827b0e1c09e804101b61064a1c85cf26f904f665b8475070e32dc09e801f014e0ebc180413d996e0c0406d8665070e13cc9b1900d196e004c22a881d1f723d3c3fd8cef19a604f477744f3996e004c2798cee89ab10fc9ad84c706fe206a1c3ccb319720e1c5ad441384a2062404d438781b619941c38cb687b709349d343bb85022eca0c4c79103121e221dbc58f0492377a1a4cdd3184200bc6f043018026385a17fc2ff10b610a49c5845085fb004c5cc42f78026328a117c43f08762d3a100c43f169507be21c92e8830f1e24758879110821f64100861681b7061c0f780db226208ba07dc01317e9036e06d818705ee03ea150c2811c5103ee0f780db003e3f3465b8475091632bc00982a10cd633c206dc1870aca07bc020912b01b62fcc26a818703de036c7e6848b22562fbc0c3912b03de15947e68cb701f6004c62b40fb81f619b45fe40db830e15940f7804109aa32dc0f78fcd030e159406d82fd198a330c1e8843f0aca0c04403881d2dce332466793ad0cce3332180cfb90ff633346648c75027a195a17ec48b0026337c0098d070543004c95389cc83df32dc0f78351054209ca0f7c2a1196e07bc0c3912b05ee004c61e8bb71c6a10fc01e96cd06d50a86180818703de0a8417bc56505f90a8665b85d7196e004c0f7801f030e44ac5fa8013087e0a8497382811fee0914126824919a61ca498f8da48543004c733803d24ba5b3474041ef995e32dc0c381ef05420bdc28c42a1996e07bc0c382a105ee175a150c187196e07bc150834905ef104c1ed93bb00ca101c24f82f71f190d26009912b17e90a8615085c885ef16f47858eaf298d0a869298cbf04a219b417b41ef996e061c0f783b722562ff428c912b19f6134c9dd80650832494c2048d03054219ac1a443b796b632dc0c38cb3225600f41db974124a64c2a1dbc0131f7a0d6a0f7ccb7030e14f4273966d0916004c2b281ef0afe175c1db83ba8aff159401e857f0786154ca57954d056a29822c9c01328be316a0f7ce6503de0eea2bfd67919b503ee07d83ba8a7b061c2b284e7091632dc336853d16c2154c2408a7a8a7b424c65943bb8aa629ea1d8c3bb07620bea29cc55314e10ede335925317c90bde140960a845f28ac2b28fcd0082107ca418ef71dfa08bc17b82f5076e2c7a26ac419287208bc9be8745076e174c3b840db8262137c0b580db2d810bf620c931105fa4df2216c5b723c10bf624f849b0b6e16f47c482fd163d00b62cc802c837f0f3c240842c826704cc0df40db81b614f2113c481044d07d67ee81f4830f00ac00f8187014e3f3465b84d506a232e465783afa6160ebc65f44d5995e00ac898802b003e1fdc65b81871f9a029c65f8cb9075f19ac659957119350e8e0098bd6830f061c180ccb706a217220f5c01319e1061e0c38b5d030e00ac00f81eb06022d845b483cf16da19ac952881b23f215ac09a85bf16aa1064a86863916c50c060c3802b03d6007c245966f16da19ac53484190bad07ae5b281878056007c65b818702de1fdc1808cc3074615ac39391f9023605040f580d5048a4c7c6cf43a3999605bc6628ccf0c7233241e7808b098e51821b5c0132a9d0c0665b818702de004c7048cb70056007c0c3816f0fee0ebc01e816f003e0c041b5416f80be10640b7436b80261fdc92e8e7c860300f421d854d24ba56442298245103a1fec884858106d60c3a0c3c02b196e0c040c38cc3003e135421d83ae830f0c0465b83a31c1e32dc015801f06020e8c674866b030d0e8e015801f074613520c3c01f26b215349529263103a206c3c581870236050404e824d19a1061e009856b0e4e449ca3683e1030e344c60e93031b7d13562b582e307db10fc8e243af8ad60b8a1d1c02b08761534ac88453048a20743938624860332dc015801f07460c047298e3b2876392a1d1ccb70056007c1d18e0f007a0ebc21e925d1c490ebe747945f18d50e8e6598cb7005600f421d854d2b2249742298245103a1fec88485810c6a1ca418742d78f161fec26a41eb8e4e567416b81ea873f473404e439da54232721cbc039228d00ae0158cae86f3004c5db430199860fb466442738026331212dd253060107be33592531ce906f6b498dc8835b093c6ff419199a20eac80d827d2096053c80b41898fb221047588200805700ac2ec4187828210ec2b592bd0e560f0c3b7839d06f238cc0de83a303124c445e385391b9105ee1258251172d00ae0158cbc82ab1544303402b996e02fc1cb81ef197619b41cf857f02f6061c0c8802b030225940aa80f3128a03ac5f44155953e055454e4191802604fc336843b017e15ac3d5803915fe11ec928851524461c8c6178593206d061e313817b872e0e7c65d8cb70cda15fc0c8813f030e4e5421d81ef0ad60ebc31481ad04b6586c22a817b1a55096e046866d0876)))) (q (q (ReplayFast.packedGroup 6 0x2ae2029c1d1157900760ac84410c924aa2003ccb300a61724003801d01e31044105401d9966014c00385c9003a172400380f1025e11340808c86825f071c00385c90396155c2e48007038e03c407984e7025d072e0788a0d02f258fc637881d0f1659045ab412f80d62834a5689a5028a255c4978531025e56520e3c5c9000e03c40e5844d020228340a781c71929072e22685c9000e03c4273856f1a7a03cc4a083052b2904be979840d0b8e1d22078d30d29b60bcc31b812f09461abc3568a0d2642024c078860b0dd504be20892f281e34c3498e8a0d029e10f424a81cb071603c4097927c83970e2c5b541c78cce4d6c411881b1082204c10f8495060d04be40e881b0f16204c83f830717c101562d18054803b007421e927d09ce18f440e878b20fe2d6a08ac4112bde166c71785f081cf583c2cd80190229033619986ff0199007698e806b29a60cc4a6d83c50126139cb7c814b196225444a782f3067e0cf41a1894d0bd2257416d801d04c2071c39940078b92039c09781cb14561c3410e8be90cce10f49cd881b17ce13241b38009000e486210ed69b17f9072e073812f0092124c8748245014a046c5fe866705fe2fc2097c5c901ce04bc0e58a2b04c61c34a2e811b043a3d14639421d843a31ba0e5c5c901ce072c097421d8cce01440469415248220741428fb90aa6074c08441cb89260914a0a881d1e9e4e1c658416b9dee123423786ea825f5a6c325812f1b5a00dc1c1412f8092024427381b31456124c874825f19b6104450894830b3e1644076c2e71dee0b542468733066e102c23881cb0aee0ecc1e2830c81cf10f407680e716b6139c0978c0f280504be07380ed16b6139c31e83ae81db039c0768b5b006a199c21e8553076e5212076cb5b01ce17245f6816b082210f4273812f01da36ac8828e2a825f104423591051ee6336c23d812f25f905ae0e7843d09ce11ac10e80ed87961a642b284f3064a05ac07644f38822583c00a84070812127c24d85bd09ae2c7a10ec035043a3362235c549098e11acaf7847b076e56e4947446b806a28e47ac43b7825e32c2073c5c901ce0edc2358b5a894b09f4109828688d710f4333803502fa192c216c8eb1aa10ede07385c9076e10b41828b50885b192c1828ba12d0e2e321dbc0e70b9210f418283b7242e30521dbc03507074d446b440e7870617241db8b450b92192c20883bf031601443338b910d3200dc92093750d7e297c141821b01ce3bea1dbc4110c96199c47583b70d32159429c43b78cce17d46d5808b0a0a1a6448943838b920c1465e4325a80a34a2182c68f082257bcb07859b002a5974a8b40f1824a3202058d68705ed015688f80b280a732cc058846b094a0c9421683b7006a32642ab921502561e343c78f1f0f6a03ac8028d0b207e03c40d0830500aa014c1c18ef881e3096407843b789d60eda192c41116da082eb14806b012601244319483014a082c1928a0c89d7326490a878b103a4c2c93e44a583d611ae0589389196602c421684e708d61294a9385d6894b321c10184e7089a175c7e1856f01e65822235c0b1085a321c1018293006a4854095878d0f1e3c7c3da80eb1a164b8c0d0442da1f632fa1dbcb6d21d2340a1c5c68f08d503860f5930d263a03843c5881d285a38b2183c43b0a925192070d6411a5502c665980e117da0c1c058421584b2381a076c5650d32104426f9273277614fc24f849b1d2e1cf482f85f1085a17b2058cb6d006a014421f8553287a3d64984881b103e039c0768eb11e3e414c0588f970716225410a87cc860f0c1c252844d003e004cb478c4b076d0c1e18385c8894b03845ad43d58e0a1a1a183c683082216e42d082350bd903c618384251eb1038607090e9214a046c1ea80f119de0dcc68143d580924da40d98bed18e6154ca1e881d1f72074c65840e181c213ac2528ead07a913ae07084eb1e8a321a275cbff00260dcc5fa44a59932113400f8c9687ab2ffc226801f17f9038607080131a420dcc69540e181c217221b9c41114221644a4180912e9a150c1b982d481c332fc208974d1f06520c070846d145212921e9c267028e02a2084c5f5099210f49a99297103a206c1ea83d31f72042427e8ea70e121c1c3514441898e5ab21fbc6830b720fdc33043ed806a30749a88d52876f51047cf43afa88241fa1bdc70b0b1246ac1bd8801085253ea1bec67f00550dee93891aa83b346140ec40db996e036c2e4434980262f42192c0d90061036e08380db1f1a170ca2d42ff8e16154c17f4107820e32ba0c3c43d188905be21d83ec820f32dc08381418a96172209ec24d2055041e09e810702823f345b04141869205bc0838c2d01b61a2c06d8349020e04f47e6818724a6339c491827502820c920c3cce1020f0d2409e8187020e06267e68b5a830f019489580bf249a283400f9189286a15ac393840d09464c84236850c820f036c3458187020e00f409e8fcd01b61994114809b075e30646d781891b5905062b5841902824af41e1872b26224df4236837b06fa172c2db86d71e121db20aec15d1b55061e9298348820f0d24032813d020e061c05f8a0d003e50d42b58727081a4c84ace434989d60d2409e8fcd0bae0d24220813c8693036c1a4868b017d0d2606d8665030e0edc1a44187827a036c33f868b030d13ae23a8e0a864b) (ReplayFast.packedGroup 6 0x2162081c0131d02350c081822a81c303845f642a3a17e08f608d823881c3001c01c945f0546032c0038bf901c2113400f8cfb00a200e41928ca704be4d8c75e83e70b021a0c11a823d225e0b34791827d130a1854920432580a2162476e90ab0ff2084c75892c104fa423a186c43f00721ff43fd881f25b206ea151ccb9000e0a8c17a8bfe860f0f3c229881d1f7213248de8656860b30549508c0a86072fac9508bfc8547001cafa8cb881cf00e407340e180724d446b240cb800e0384065844d003e563a065c0e10546032a17fc29300d60fdc82540cb85fe001c0708bad089a007c01c830300262eac01c85b92bea2d042228557090255340758425264a209c309849501964b2217fc00705fe2eb4117941e85ff2eb407082ff000d0c0ea2f8b5085ff154c24091cb07aa5072070c2ff000e0c0c65c82f501c213aa181c007175a0bd45b642ff800e0bfc67e95f517fd0bfe0038165000e2eb417ac43d283d0b9e25c950b0f2d0b560098bd725422e62164c393175908761ab81dc83a3024428f8605027e157c8c3849b065906ce024960f0c96476a003c007195d03c6208958681db3c14203400795721724003968f196503760d98c8c800f172406e800701e232ca058c0eb1919001e06e800701da11d4180801317ea3bd4643804906ca074409c90bf016107460098c7b19a6047c21f801318f615640e840ed81ba001c0768cb283a303ac0a8914922e106ce21f94691036420463c4123806e3282076c04901da52fc7d080f300920d947d08091240a10447d6842f19b65654508948305ce121420889f7024608744ff85070a12280c1ab89e882471044269843720be14bc37f8a03068a27ea076c0ed00923e842088fad01e6048c0e8866701d617f2091ca110b0201247d08c9900920d947d094151916321440e825516e103b609184111f5a03b40d98bf929664d4c40d8eb1285233e20e8c2c902ff00dc65641238246062c0e880f308222844a41848520be0244269910f0de61bfc02483650b3e3eb4173817f01d60b544fb89fb14060d1464f42d5806e0b269a88bfe82ff10440c58a112906121482f809109a6443c37996670df21604a0a881d1e9e56bc122945d0a1205fa0e8c4111f5a048c0d98667031628442cf948301e6123424d84050b8a170c53a85c1140106ce63396871bcd048e07696670122134c88784111422520c242905f0df21bcc02483650b3e3eb41738fa1024615140bfd3051f62127c0bf82f503a1048e091941525ae305a091ca110b0220747a78123048a1792091d48328ba14240918d5e81db35940d984111422167c2c894831f5a182c0248091145603b466b40dd99660374b4785c885474e242eb427f80d6024c2d5849b04a7555c97942158ad605be1e5869900d64c34a6d94d30dc6439206ec0dd196503be7ca845a81bb172406e8007197205bc077420b887a55ea077c0930822136c07780f32b2a24ea0e8c6990aba0ed458f416f82de32e20c6d5d1043d05be0b784112c5216dc0498359221e4bcc30586090d5a14820b7c60b01de1044325816f197e00d4305844d087a040433387eb1cb905be0b7930f1ad505be226810116ad03be20896290b6e024c1ac910f25e64c34a6d82f304fe182206ec5c9000e03740b78cb909a603bc65e416f97da2d6c65c864b02de063401a81cba6a232620c6c03526a210b20b7c16f00a210fcae78f9f0f123ac4b13827d2b9e3e7c3c5881d0c161154818866504264f841e595a682df157c333843f03960efc9c240efac1e57bc00b965881bb03742e440e7a6a2321a06ec00701ce2fb45ad8cb902de037468080ef282a063464a40ef81de33641df866703a103be33380352b190376028816f01de082c06e95ed1931082e105866700a200d472e936f24820914252420b80a2199caf680351cba096464540ef82de03bc10a80dd041508560b7821501bb199401a8a410a9a037210ac035042a3972105c3bf03a315ac9c241cb8cce00d472e88eb04b2327a077c6670ad60f2c9c240e781ce07440e5866501de2dac1ac93d7054503be18194c329921cc430191f328a609941e085ef01de4f7c1bb41cb8cca05bc1828bdd006a3a3463281cb01ba29020e8c0e7041605bc16482d519b6192c0e880351eb2114c129881b103e13bc61242d58cca05bc01a830d25fe1c9c186863129ba47cc289811b1ead0b265b586652c1e57bc2cd82d50036121c242871d07d5082e0b78bad006a082c2a68e248417192cadc8f5881cf039c105830516d60a8e10e80352b2a4bb45fe420b860a389c276820a81df4f4478782a30591039e65e8b5b01ce0bfc0778307061b1514349859b21d647cca774307806a05bc4f2948485ff0bfc2a287270d26166caee8d3685ff05bc22b881d0f163e7c12295b90b4e57a216dd0650bd9039e5ad803502de039c69e948508ae303c40d8eb11c4a50a46b240e796b6039c0b78455103a1e2c63b907e81cf039c2a283cb0d261044b0795ef002a0b6c390917f080d0b6e3b98e2f080d039e01a816f290a115c08d881d0d1e1e2cbba80e685ab5cdcaf7421d8a9a15646cd420b82de115440d8eb1190233fc96a8bfc83a3153467f41cb8a9a3a320e3c3990199049e096812718dd044e7b784a309c2044a003c007195d061e2268665005504be21f8186803b3ac400e4007800e)) (q (ReplayFast.packedGroup 6 0x1c8c38c8028831b14543b4876f063a06aa0b9d1f7091d05a6196846d0ad61d047d7817302d21c8c0fa416988da42243a090870ed20f243648fdd0419040e39381690272040a0b4c7270072531428a90eb0a8a4b1a081c091007205742c083e70ffa207c22985450a1a53741f0810282bb024431a826d020702840f941018c4a033e09487311981032e8c484c28047008c65740c18e8219fc32d4079a6164972011c44d000e032c081802300f20f7c06080070196040c01180cf1f4204fc969856b002a512483e94d307963bc416190e506464382067c07907be11347db80c1990e108c9914079a4ea01ac506963122ba01e413392070182060c06f8e9525e6171caf440c1a302006413380a904fe1a3c88e86350a160e4203cd27522ba4e2443180790316033c65f806b2c6228340c182f305be037c06040cf831603cc65f8cbd087a283401c8667031a2bfc0758531127625144a085e1096e251a060c18d141a01acb18818301be3a5497985c701a656542ea8943126224dc0eb8dac80f349d48ae938910c601e40359631141a08540c180df192e0f644008841043e35aa03cd24d051601acb18927510c63edc8d791b10aba0ed40798e970d321b8c51d81fc8047040c0658007004601e4067844d003e1fdc009869301822d8a067c0cf0d260304226801f2615033e03c80cf089a007c84e80390e4e1564229881d104a1fec3db83e507ce11ec2c0836f298a046c6c78a0c819f321c39383550dc64382060c72705c6151422997351eb501e60608079019e004c226801f0ab24c2c2298f5b103a09143c5862524b21cc40948cd2819f004c5b180798182113400f827f00f2364c5ad8559261656e47ad40c18182033c64340c1a61a5b345ab407984fe0984af44023800e004c06080070196040c0118079197a0e9c0358b6908764b742a8881b1026040414986832a6216e482584950a561982080c44d02020e9c5b6407982ba14640ae8c8702d243ec1d383cf295601e20b4c3a716d101e65d9866702d2023c03c4169a9f22dda0aec15d192e4e2410a415d874e05740358169079e10f4a0a85f5103606ec5c594b718dd06ee31b821482d341f45d9415da63a2d5a011c013000e008c060c0c119dd008e0118cbc8183004c1d38baa80471134003810300460e9c08082ff1765008e08180cb000e05740118c97074e2d5a011c1710abe437c8fe91af01820a3c00a8023009e455c17d83c5245e039418a8f692591057608180070026321c8e9930d19de0e9c16a930d16fa4a845c7410397da074c06580070072040c9a89207190d040e003965f0376074c065800703aa097c64383df027e0c340b4810307ae3b740ae8c7283ab4b4c64341bb97da001c06581d30376039c00341cb8072072a0ddd207027e52d42af80a91eca11ec1228705267220043fd885d0376074461c95b3186d0746a5a81d11cf506ee01c843f0375074e003816516b505be3988cd8820710fc8f292f905ce41d2014c6b11fba00a2074ce2701c3007c71440cb81c2001c01c844d0026040c065801f271239fc07494a31d0503a6837814f00264e24226801f23a605e464391a11a89032e08180cb01c2001c0e980e902de0f7c226856f1a7a122ca8741d3889a001c06580e1020603a40b78ad103a61fdc009851904ce44d408d8e19002600e42a4948d0b020c1c63d41d381c2536c1e282f300d6534c0658007020603a40b782310072082c92e40e9802633ac074806b2c62283411c816f089a074c19d826319f64d1c09b818301be101c206856f1a7a17542e3898313ae25cc0ea824083a74934145806b2c62283411c81d302ea40e47138267078e08f211cc01319d6536c1e282f300d6534c67d823184ce08f20b7c5c900d646c422683df02de08c411c826307720a8c0359631235e08f468142a385ea05ba11cc06b295a00e41e98d0d047108c698691fd0846122c00a89bb230259b20b7d1af002605bc1188e7f04ce460405480152c6246c4a568147077208f2118c23100d646c41dc82632c6246bc67d823d8d1e50ba118c06b295a004c0b781d387a6389a0b7d30d23fa39fc00a91808207038408193890b91040e06580e1000e040c0e9816f05ea32fa0f9c06b141a130c06f84430bc505bea6883cf02de08f467e825f0072199ca0a9727103e160478f94ed1de258c405d94b1051605d411881f32b16429a11ec0131c4a0cc46a68d4300d628340c680df0985074e08180cb01c2001c01c81d3047a594c15182d9197d08f601c823d05460c9211ec039047a2de2192c2d91a560b6401c82390242049c6c042d9879e56149508d0e83a7038408180cb000e0c94131816f19fa00e421e8667282a5c9c40f85811e3e0b640e94325864a05bc0a390be864b004c0bc8a0d19d5074ea7691b082df38a49508da88207032c070800700722b44081816f03a64d8c19295bf2919074e00380cb01c2040c0b781d3217e046c65d8549098e50b440e8fb909fa1c2c65841d3800e032c070810302de2b440038039064a1524a46942d0b12207464f8fb903a631ca192c3cf1a0256149508d1682df2b4400983cf064a42fc71283311a864d740b74331811e133c1158e28864b0f3c71492a10bea505468a94cd1bc5040e56883df079e113498690df02e247f4211828f12c6005445b93690662268c08182cd8916) (q (ReplayFast.packedGroup 6 0x8ac1488fb51aa50a4613e866d1dda2ea212fc023000e005c0bd825f1b462ea410c866d20e61e443c4878d0fb23ac478f82bf074a2fcc144c037087e014483a93771825097e08a8023000e005c12f8b971ba241cc2dc878b103a29043d08dcc84bf008c5d48023000e005c33695031dd9094e839878b103a19b430582a5089a1154118c37d26b104560118231000d039e226900d01cd005e00b85c88037137c21b4017957232f408a82392c1e166caf7801700365c7424396b10b15045611c969b0472192c08a844d047210441488239082211340118007054a094c00f829d071a1044152898f05520abc4bf83631359045612982390512192c2268023000e0a9400f829d0822583c2cd95ef002a102420385bd1c5e097c08a89710b9e270a08ac2130d16045212fc0f30046001c15286650cd617c412f8243126a0c641578938851308e43258023000e094c11c82a5089a007c14e84112c1e57bc00a8409080e16f424f849b1c5e135c14989c30b9e0a8c1d8828912e10a8e4b882a504e2263c153897e8527166c152844d003e0a74332833906760ec44c789c1138a0eb44d6428b934a1342129c2531979097e0758c9884a708e4208844d0046001c152801f2a2109069cf8c2c8473008c65942319b4600dcbab93a7175108ae41187d9103a1e2c7cf82bb04322e5a10fcc1d2c3637420dacba306122f7a081d39f04322d62073c035027a397203cc5b9216229f425140298b122ada011cab9036a039c0118079020600a42268cbf054a0df2105c44d06f900a601181b527fe4ce423d8039087e040c014866d2e82115440d8eb120ea053c10594b51f5e2db2105c023005219b401c954d197100a601181b527fe4ce423d8079089a0a9405f8013007200a42c98e7f296a082c5ea4029804606d49ff933908f610fc0818079043e52d4115802908aa206c7589075029e3eba014c0790206008c0da93ff267211ec10f94b504560a94332855f1f5e0cb43a085a5005108ae1058be4843f01e40118611036908362ab855118c506d6011844d054a01e405f810317fe0df41068079089a008c15280bf036a03cc5f4855901d615744a041bb8ab209443c041b58206008c03c844d054a02fc0da837d17fd06d610681bb0046087c2af84d30a2e49143368091027e52d428f851108f617cc38293391002217430e8245226e06d210fc44d00f2008c15280bf167a008c0dd820d0abe134c33680392e820944aea932a841b01e42268023054a02fc5fc8039004606ec336954c837701e422681bb004500a624d8028839719ac21e843100022bfa081cab9020610f403c844d0072008c97382a50cd6207405f8aff1e9e11ec10681cb043e04e4a7e80a90e0a0914a97421f8206113401182a500f202fc10681cb0bea00e421e866b15fe11ec973881d1e9e206cb0d83cf043e011c77282450c3a1c146008b2d186a134c2ae850c843f113401182a500f202fcb0d830283974914973881d1e9e586c0e58bf92c9e1a845f541cbac3630ccb0d81ca841b113415280bf2c362ff20e5c3cf2b0a2f9a0ddc2a50f9d0576140808d0cd6004c21e83cf25ce10c411595d31046000402d884128fe2bfc79e85870b0616c42348b2e820701e40dd8103150610f401e974100f22c12081d61b089a0a9405f8b3d2c3600e422682a5017e10f4ba08c3681c355646c940d9807a4b9cb9a93a680f301e455c40ab807a0f6a03cc0790b91028600f8cf080f302841068079089a007c055407981c2036403c40ab83962ffa050c44d00460a9403c80e10142040c00f930b2e4e160434580aa8143007c34580a08207113400f930b00460a9403c80e10cca113400f80a101560364081806b012616ac236825281b304fc8fc40ab8e4e43ac21996e3020611ec99c87fd103e114c2a280ab02ba1442050c72723a24774050827f0c690286035809301424934506927f2c6246bc06c82f10a350386226801f041a03845b6420d80f203840118039087a19acb0d972715fe160423d8231041a5a245a2420d843e029c118802300f24b9c41187d90cd600e421e8aff08f65c9c2c0961b066a083210fc2310046586c10f4231804619ac01c843d15fe11ecb93858100f20384118968916b508c60118231014e08e464d8247196108e6335843d19360864a818f9c846303845ad421f81c22cf210ac44d093908366068c2b0ef6306203cc07905ea32e2105c21f0dd1071639881c481c31724011844d003e0384105820d046200e47cf87891d621e3478f8215041a113400f8bfe841b00e4973961b274e2074122824d0c4a1cc4615420b841603a6226843481c3008c070820d01d108c661c821f807210fc10f92a30daa206c15390dc843f0aa4159975b20a5085644787a32c4d03a6226860b01d200e4226801f28be2ffa106c43d2c3600e492e8c3281c3082c03cc079089a038203cc039089a007c03c420b8046493413e8039087a19ac97393a72e4e2bfc40e882304922104361808b0c160f3c23e85fb0fce193c32686ed0ae2438a0fed2b708da514a0fac55309020f3c01f85890afa0e4a0f9c3a5059d07561da823c824f049c58c8ae1023e2b62093c1270cde2b7a0e9c25509fd06ee0118ab88357131c2a4870b079e1204ab284f924021834418418dae722a2a080c1590aa23d6c96e8245103a04049304029831a) (ReplayFast.packedGroup 6 0x4a340a941d1816237fa0dec0b11b4506d640f8817090212fa0d9cf5d23c506b600981ac831f042400980030022063cae18b62831f000c00981b101625394245951313761ff420c881f031e49f45e841ad831e54ac5cc418f88720802008c0110006494c2e4417f816235820b4c0b1196504fe0588e0881a310fc0c7947e802304fc008816901a232fa0b9c24b049e371a0b5d2451ab5050e22680bf1af236f4097940c81a3000c020844d0286073c9d880d1017e32bc0b5817302ba303430c8419262203949be84950b5a199c0018071282a574c40e8823103e3d3c3ec88170ab230acad99345044213020b9c24f196105ae65780d1089a02fc009815d185d03460a193b10cce02c400180d102e205ac6088c470ab24efc41187d92eaa406a0b5c0b1028605c41c493b10359050e0b58143000505ae226816b017e05cc1ce819102fe4a8422680bf17d505fe95086670bea000c020841926fa16b40bf9175048a093c9d78d10832305741824189827214420b9c01302e605749508c1e82e7004c9508db482d702c4001816b111610649be85ad02e207e40b98bf302ff199c21e82810a3a219c42087db0f3e208c15e9021032e4a520b9c0b10cce304414095d282e302c46f8416b8026000c02080dd002602c471a8c87000603442ac8c4d09f64efa0b4c00302d2152c008816a82d300440588169179e2e8c9228bbe82d3113408480bf254205a20b5c0b1089a0e8c0098bb7178e02fc0ae8b4a82d32e4c0ae8b428023000c0088b5b00820d92008c00300222d6c020928c8023004443185d6802300440a981eb000601047728245002626746d24153816211d2008c011022a0bf412a899d074504fe0c48002822b02c42fb410981622d82081c0db191103fe06d8c8681e306c407d40e78ec60b4a008cb9500222f0a058c013016103763e18db5049e3702058ccb506a2000a047cdf31c020a049d940898aa615645c4402b80464a92004c1210011008e411881b1082005e75883128007000c55c4009887a17d4047810902a6420a003c24f02e1000e05880ff01ba00ac2eb80dd0112192c06e80890822000c00b8023000e19b401580b101ba4274078811500122d6412582190206153497a89bf0ad62d02004c0f101ba00ac00b8023000e19b45a98ba302fe4ff2001c0170046001c336802b0162037484e80f1022a182c07380030c862e741fd8b4c8007005c2fa80dd0056008c003866d09aa131c9ad80031686206c40f821900123d4208acb4f17c62e7c0288281049608649ce40f1805603740098b630046001c06e82a505da022206ec169047102c62e480b10112192c0588023000e0a942e48089002e104406e40e7836a2d4a06ec60b06da561a058c0e7022a011c07881690046001c15280170c1602c40e8918f0046037461640b18122134c21b813f2eaa0a7407980b1126904560b480e702d6074408a416b82d2024407384d3086e005c3058115027f157ca5a813f29e61b3c297817281e305a407385c901e24ec498680231ac2008c00380170cda15647da8823104a1f643db819081e3005c01180070b924c3407881698b92039c0118007054a06ca073c0e70b9246fc11c40e781ce17240b5837302d2008c0038219006e005c3369375004630b20b5c0e702d6008c00380170cda06f4105824b04320902105c023043e001a0dec023000e315473783091ba105ae2e480170c16012420883f10b3e16441f7809102d505c6845812d10b505a60118ca081cf039c11c4115802e008c00380f18cda17e2073c30b0b9100ae0738023000e005c128803501361e2c40e809701e219b4152860b089a00ac33f87ef08a903fe0118007054a005c305820a81cf008c003801704a200d404d878b103a19b407f8115012e008c003801704a200d404d878b103a03c4336860b08aa039c22d8f9b0a8a1c14ac94115812e008c003801704a200d404d878b103a03c433680ff0046001c00b8251006a026c3c5881d25ce41cc3c5881d002619b4305953501ce4f8474040f18046001c00b80890c96094430582a501e1022601180130112382207fcfb5190d02260118ba90112008c003801701fe41cc3c5881d0cda4a8c7da8c1081ff005c0118007011203fc0118007002e19b412890730f162074951968d0876314207fc38f20e61e2c40e82510cda0a94951968d08b6315443a85450e0a54d462784d30cfe05a4286408980462ea40de8115039e008c00380170112094c506924d00d6024c83987910fb219b4128827d0576085c3c5881d10ba004cb46842710ea186c35e822b02e216e4a9889df0a6e03fa0b8cfb51b15022600b8023000e094433682a501125a34305844d046102260de80170046001c926825120e61e443ec866d04fa0af43c5881d0c160a94b46845b10ea1c1404485b90f4102262a281710aa639bc269922d16e64f84a36834f1d4a396413b8088845716342d841bd80462d8400b8023071e001a08ac023000e004c00b866d02f604541158bc71b92399c83982190f221e243c687d91d623c7c15f83a5052206f4643825f051231320dec01303790a4630582a50415097e33690730f1a3c7c776827d043200d47fd86588457008c003801704be08ac14883ed172d0a4601b829116924d445c242918cda41cc3c5881d254654840758c10845705ec336924d04fa))))) (q (q (q (ReplayFast.packedGroup 6 0x36c00380110206321c00e9615041a004c058875f0366456a00ec013000602c400e4103800e0214226800302e258546144023a4a630e200ec1f91116337a008c059010a54a4001400d8162000c22687672c2a306a003c009010a061c0088007022a15440ac95ed08b20034000881d103620947a787b90ff63ac440987b7255200740aa802301ba092c09a40dd80260412011c011010a00240c3811502b2116440d8eb12552004c05680f0803b045422c881b0026000c081801d1bed001e0038011015a002404281870006016427b82450026008c2a881592bda11640068001103a206c4128f4f0f721fec75888130f6e4aa406e80f1020604d4082c0032b5636ba081cdfd24a637ca078c0b100065d549298e0881bb05649548551015a02c431b8155020a0a7cbaa40238006113404280fe800f000c0039253001202140c3801101e210fc011855102b257b422b800d0002207440d88251e9e1ee43fd8eb110261edc95480dd020605cc65681358b1253dc0ed91ab08520aac24484af0349040e6de8cc10b1207c40ee862106ae0d340d140dd801202140c3843f004600442a88457103a3d3c07885f502aa33040e98d9e8047000c0039253001202140c3801101e2113406d802302d635e2011c003001202140c3801101e202b422680db0322000c042844d0205001e0048085030e004421f844d0006036c643855108ae004c06e802306fa113400180db190e3a0472f80071c8d008e40d844d0006036c6438013087e008c00e8e4081bb1134001808501b6321c00881590012061c21f855108ae20943db881d0f723d3caf68001001a004c02c80f10082037409a837d1bb6397c72385891faa08743104135889a000c06d8c870026154421f8023020a16246da40f18006054c929843f01e2154422b80ad0162000c929815910363ac4097d755255103c621f844d0006036c0588d6d0056362a05fc4d9031100460048085030e000c00880bf001213a205fd253087e115440e87fb1dba36e40ae8dea810b0164042800300824a34078408580b2218c001805900824a3400481b1040e07ac04280bf190e06d4009800300824a3465140bf811a000c020928d1f9a4da400980bf025e000c020928d1c2d02fe6ea81ab193d02160018041251a13a202cc0090162000c22681092c2a016406d8187002602145a08b470a4e2d2c22c92530a9620745a994f516850216226800300b2036c08480130012021405f854b06f2321c0aa837d17ad02fe004810900b2113400180db010a02fc0b18c86817f02fc0aa8ba4817f113400180db170214945be40858026000c5dd8bd324a6152c29a8be280b3000c22681092c2a002405f817b026a2cf4042805904ba05642a88003047e08bc9a9881b1d6202d413e828680b30164042c5d70006494c5d94059845e05642a8935310363ac405a8285104a1edc0018043047e01640d280e5010a175a02cc5510cce57b402d8059079e023494b84cb099a0fe42c3858307522e9a09ac003089a0424b0a8b45017e05ec0848551026a058e0b181b58b120fe20b1c00305fa494c5d14135aa2a4d4a05fcb5700120424001844d2c2a2da41178071026a02fc0da8b4d2aca199c0f68162836b000c2a5823f011a000c05881b50cca2d9c0d582231c3e07ea0dad5652cc62f4209ac00300120424226961516d202fc2a584a9017e06d433386650006152c5b18003047e5adc5b68b5520b642541e5856b026a0a34ad641b58006152cb318b62817f000c22681092c2a2d140018009089a0424b0a822f017e199c5ac8b6d219a063e9298b6282f700245b4412f898e07d205fc54d2a2a1142008c0b11c1d001e2ab866d000d00260c780110012000c0bd812f040202fc02085c9262212549ed861901ca155c33681b51ee906ce2c4850e817f08040bd812f0cda063c2268011001202fc00185d700ca494c20c854b08124d2c2d6939b104621042508b430a3a2e8a097c17b031e11340088009017e15646fb81e704e62fbc0019311092a0104097861901ca06d49fd412f8006113405f9253025e06cc64e41e78022063c004844d017e37dc0018379168e096c240854b087e2d7c5c9417b800611340c780fe822b000c22680fe8013113400180db0162080c2a9800900be05c43368c8700260424020888b232e46147d38d3b235e053c0908f0b00fe3dd407293e68013113400180db0aa6145c05881e7022a321c0a9806524a6106420485ad02f6177421e908b26a6206c0588003064e0024602417b816210fc94a8823108214747094115800602c45a481150a9610fc929817b252a13ec5e741e78006154c05880131c6a01949298419081238fc2d69353104621040f34203889a000c06d80b1179238e47c880131cc201949298419111610247378c4f0b5a4d4ca4b851c83df036c0bf418f831e218c001818f00824a340b480110416321c10b820305ee3ecc76e87fd103e4fec3ff8ee1000606c494381ef01462fc20f7c00300824a3411f81b1054a300c603826303de19946eb42178006010494681b1043e3b743fe881f042d087e0098dd48417000c0c78041251a05a4152818b26d2087c64d803f0416312492e420b99361c2c12a820a843f000c0c78041251a00441804217a8d22fe2105d55f084e10a421581f48403004465c41f9816230b20f5c0030082) (ReplayFast.packedGroup 6 0x3ac40118e7302b204ba00ec059010a0074044840300050226015808e810b1134003802b00120ffa02dc00901b90076001805908324c4424f800300ca00ac004800d0316007404780411ef50166004805a805b04ac43e800d001210fc003844d003e02c48ec8dd0805700ac042844d000e007c05880091c2500ae001800724ee0854004c0110cd600ac004843f005a016401f955080b300ac05f402d802219ac0b8802b815a016422680090006001c93b80110cca00340c5843f015a022407883cf01f600ac2b7802d007e113c11f841907f228b42c081d70e9217c49e58a56805b0024008800d173a07945cf402b800602b4006818b000e49dc00480f101f60194008866516b200fc11f84192622102424f849b0b6e16f41da80d505de1d1410785c50dbe1d2416d911f05c21c5c26e8703065e2dbc0a4945f05322f12004c02d00560024008866b001a10fc00380d1020237e2068c0110cd605c4016c02b010a00ac0048007001a004c05880030ab206f401d8e0f1c123cfc0328d1f005a09940fe80e0805b10fc058909b1eb100ae008866b00560024001802d080609ca05fc0110cd6367a016c0110cd62e94015c02b00050026016800700125b34008866b02e1002601680ad02ca000c0048152805b001c008866b0cca02c400180bf24ee47742ae872704e6019420c931101da127c7a0802c817f0044335800d000602fc1bc855d0ab210644df40bf817e003421f80070ab203c401f8453103a1fecb2683e4817f00443358007000602fc93b8c9c817f000c5c9800905f9004600880a181d2001a047c44d000e007c056829d00060eec1c3405b802611340508006803b001c22683fe80230074006843f0006023c02d8169007a02fc008810506d5016e047801d001a062c21f8007000605a402d8d3d08ae208c40d87d91d6202fc01f80d10502055481093b302a2336422783dd24ba352202dc169011e007400680bf01a20a0401f83cf002610fc0468559294a1144077963328fe120c23e881d104617cc02d858510821f9c326864f0dda425c2d840ef807e10fc2ac839308a2206c758902102a203bc97d8c7c81df10fc01f83930601034601f843f0726332205fc169011e03bc0db81ca811f0074068808f017e040a008c3f5226609243c887890fb23ac40084103803a003404780d1087e000c0828013000e36d455380d90e620d82047c003001a007464d8103020e100c04741078006175c082c419071a001a081cc9b003a00340c5800302060104047806508324c4424f8f7a811f001c00180412cb6004c13992e710461f640474103803a02b42268007003e000c2eb8419053a25e45d240ef803a367a068c00d01a206f42ac801d087e02c49318df081a3007400681bd01a21564056844d000e007c058800301de0104b2d845b10461f64baa8dff276637c2077c18b01622ed4077827b179503462ac80ad00471134003801f01620a74baa855d132500760b4808502d2007401f80d10006008c00340fb835a0d2200ec00d01a2007421f8169007a05f465340d182d20344006843f000e1a4c393855908ae0b5c40e40d182d2004c00e8003000e49dc06885810d1e08fc6c98bab083217c451793cb0ce9002620c8008803b007400140f18006001c93b810881df02c407740d5800608fc20c8065000e4c44204849f093616dc1da82fb0dc617c40c2820e817f00f400392a3111e207412295e701a900360068c86810b02b40b2400d816211340018107001a02b402cc16502d100aea4e8006803b0074003400980ca0022011d277087e0b2200ed27716b100366438007000602c4226949d020d001e0038cbc801310245898406800f0024336801d000e06ec0b44009800e05a4001844d2c2a0024006854b00260e9c61e400d800e05a400483a70eee003200ec00702d2321c0588003089a02dc0834009800e10fc004835b02d100461409021032e0af2004c0030012152c00480070006113400880db003a494c0118eab0285008e0088d9e803b1134001801101b6002400380b11ada36ccb35803b24a638dc2ac8c128023001cac78007002200740588559107a5d1a00ec0110012000c03280070162494c20c84090b5a05fc41e809b0f2221040588e1300065aa44f04011800e025c058892c8013001c0048003089a036c05880131c6a35bc21f8aa7002659da004c0072b1e054a003c00700b20024001888b17d900260038003089a054cb0a80fa800f000c226808501b600240c380ad0022004c003801d190e00ac0ac845910363ac4954802324a60a84ab280f08047004c0a995651c2d0076001801d02aa13a420c800300ca055421f8e252736208c420953b0a39001e0088007001202140c3800300b201049d88023022a00ac2a8815908b220943db85c924a6186470380e5062d00ae00980031c32494c716402380b2001c9d88011087e002404281870502008c0aa8cd9049e0eac80d87d30faa1f640a88f4f104656cc94a87050a8a02fc6934023802200240428187003b113400180db1ace10fc0154011810a32ba003c009010a061c226800301b601640038103190e0074b0a801108b220747a781050046002402c8085030e001c081801d0006113406d8c87002658540088459103a3d3c082837d18b90416001844d2c2a45bc60c4011801201642268003010a)) (q (ReplayFast.packedGroup 6 0x384ac78b6a816f03841e78185011a17d40aa80b701ba05fc01e818d22d61e243fc932f23962aea0c6c03d082637e20bfc0e102aa02dc06e84810bea0f3c04c8185089602340bf84c70a8e45ac3f192010ff22104382870b23962a2c544856d0d2e0f0c30f8f3c82ff2a54b3e8bba816f055407085f5015a003c1e78099011a0374240869b046a387c05b854722d65c643fc870b2396063205bc0e1016e06145b4415581c2026406e842107be139c16640e182aa339c0aa817f01ba139c04c8197030a01240c8841b284e520c2cf848d08da03845648cff199a428c3cc8809281633ba0c8c09908361c420aac17f0132065c0aa819103564e640d68abe835702b406e8185011a18dc55f8ce50a8e06b4b7a811b053a5d540d58dfe835b3284b7d8cc28323573406e85f5011a2afc0c891a719bd06ae26384e7091617d438584fd106a20b442e916b2c9e0ac447d415582aa02620cbd67b013106460c28e0e8313112c04685f50e1606fa0c3c58923560954aae418581321a5c6ce417f831602b40bec0f119650166050817d00b1038620a80e082fb09541bd417bab2a2b22091c039024505ce178886482e3138498c416fa99e007a0b5d6db003d050eb21801e827f3ad400f412f8cf6007a080c3851d9903c601180e9a8260262067d59f0131017602e8051158100be1e7844b011a17d409f4023990e003e04c80d10286003c011816b16b600bc0678481050218dc07640cf8502112cb3d8da30492281457d402f819e00ec12480e92dfe00bcb3d815301e22ca2074d67b01d1033e6f18dcb007a104c6f280cf1baa03c62b685ba81db122c0164023801e050c04c80d10ac605ac0118b5b01da03c4b3e974f15c903c601e8da904925bfc01781530b762ca2076c2810896328401d8249226628143c481011d6216ec7d48b1c81d303a46e540238ac61084230400f81320344225808d025e2d6c0b582810046326c124816f01da131c2a39133140a1e243c78eb106fe3b84769800f22d617cc56480f10d1a11ec88c960681db008c076416f84920a042258a051605008e01194592262160442a81e922661e247588fa919dd05ae0a18cae82d31a4479a415d9da63cbc26383d128160ab454b41558ada3fe2097d6ed01310416573812f15e600cc082885482a72c342098b32828702640688b5b0286054c0aa816502ba51dc44481691c1e2bec7048547098e00eca0587cb2682201c07283cb265105a66e68aeb1b92131c2a3803526821f2c0a780e502c715b484c415da02a02346728abf02ba337c2b693f682bb469c2fa8ce682ab05946714153a8e2563c65941498ada3b620a1c85f0131050634e941a827f4f0c8d541019612104c5924017a65e1e443c488411d62112c79e801720421cd40808ac6826b108434d9456825f2b9c2098af28007000c7b3411f8f16547a06dc42101b504561d58247057100de01b80510432442a084c0eb005503161d58151023e0314810406f80a201bca444107aa122f22082c581284d040e34890448203053c9d140ef82b203ba07fc41b269d03ee0798275045224ca078c41b2bb503be0a88b7a81db5bfc56240e9adfe2c82070cd910b86101206ec0d119710096334802481b73f94a4185092149018634d8041047e018476140d98d3651ba031c41b047e1a6ca218061810e018c03086f681ab0a045d240d1ab360262067d5b11f51000e0018380817f000c9f140b180063352055c003152102860018cf48133000c65b408f8006348a044c0031a8d02160018e0a80cb000c711405b8006377202cc003194900b614e89908057000c5614023a7260b1200ec04126d651bc1638ede8027000c67940118006331a004c0031921001e5b280038142008c0b4803d005a10f4001866b02fa001c65c4003800e000c00481b1005a15640118169087a0042003c023005a00740098551087a001c015866b08b2498c40e878b2586091464d859d28e5004e0158023003a001c0098059015605bc06c40598006106400496290b6e008c979801d0126001c24d858b0e5a0362009c02b004600b4009801d000600240d88097087a001c55381c501b100ae016801d000600240d88023087a00aa016c44d00060164004401d804600740018009036210f400380b100b615446f8866b08b2498c40e81bd005a1c9c1b4405b803a000c00481b1004610f4058805b1be21564032405b8012000c011801d002604fc20c92f30162001c0d880931be2383c6d1855904fe065424d804304764efc40e8089005900762268003001206c40f740098006008c047805b010a152c00e8551087a00246148c1900cb19ac931401d803a016c032808f000602142a58023007a025c21e8371154d01960048c350006008c04b808f010a152c20c8065080e102424f849b0b7a001c34587270aba4adc58f81ff23a1016e00e802302ca000c004844d00b5023e00e81650047000c0118b5b11161722044c26b05b90216009800917e9016e06d8be880b306c407f402d8f16074412695fc802300447af402b807a001c2ac8aa708a6091440e878b0c4a033c04c402380122fb200ec0b117e6002600181410011004605882b0801b0984119869323d9002600e800d005a0074006843f010a002424b805a80130034004801d010a02b4015844d0022001c00f80b11ba21adc89985590f12) (q (ReplayFast.packedGroup 6 0x3c5404e40138d4e45f2001c003011d00360958b5c8007034465c8003016e0a041ef80130c6e02b424080ec800732cc04c80032cfe0032001c0990006008c20e8cbd0cd2005a001c0031571008e04695c108f600349b582452276036c00680490026112c6668cc90bea15540118061198204dc63a400d801a03fc0164037a33a334a006cb5b005a02dc00694590b02215465e40178d2e270a006c00d2dda00b2006c013001a02dc0168003282600dc5ad81050076054c00b817b01f500de01680b70006028c01b8a8f152a4acc0ae4037800600dc56340b7802632ba055cba52afa37e2046c00300262aea016c013001a02b40558281005a18dc89880f302120382016c013000602ac0158281015a003431b841f03c200b201bc12b0aaa0564b70957d006e1e6c3da9164806f112c0ac85952dc100b614e82290f8d008e2fa802c8007023c001819b01b9000e0068003191a0264011804928120264a09808d0006003464280372df65652046c00d0026000c6ae40238132008c001c44b01d602dc00180bf21461e643cd8f1f0f6a44fc019808d01d244e408f8ce3276204e466880c518f1047e0758975272e33440718c78811b02fc851879d0fb20a0400180b701d202346738ce30cd24ec480d8cd0811b02fc04c80b701d601c4006855501e6339c334808c81d302fc0758037016e368a05fc0b70026330a05bc0b70131000e0018b5a8157004c0084003801a000c05580bf191902ae0018013015a112c31b80eb1ece02acbaa4009a8ee3722001c00d0012004c22580ad01d6000a070c29d126902fe04b8023815a504c01140a38d2e506a042c6972099009693d8abe8027028c0478025017e004c0758035015a0594042869b227e51ac3be8e0f24b65afc20a8e08802703a400940bf811e009491c8cb8802702b40128165002632ca039d0272675004e051808f004a00340098073013202fcaec8cbc817f1a6c20d96bf01fe0382039ccb9011e028c91c80248027023c05180eb004a004c039869b083602fca148797023e326a05fd6bf197501ce05f8f608027326c009833b0896009404780a301d600d402882a52a3e1e243c68eb11e3e055c039821b0292016c65c41498896095c502828505061f943f997608027004c34d8025011e182c05180eb006a014404b844b208e09e404d8a050f121e3413e8eb11e3e50a4039821305960e9402d96ed1c49016e07585551fe1004e012808f014603ac01a80510896016c009827d0aaa48547f8878d074a3c7c34c90b300e503c604b812b09e903861af900919fd016e8298a050f2e095c3c5921500b5028e04c90151571018e11f908500c500be732919d1ce100965ad8863004a023c0708b5b0146048c01782670152046c22580f082634a9c73040f18d2a03ac028913f0efa1e0c75887b51db23b1c2a2827d03e6069a051c0e1004a023c05180dc81c32d6c874802e811f0034643402f804a01c4006808f01e600bcaca80dd09ce59b4245893c81ab51d449e402f804a023c01780dd033632ca017c5f5001a2d6c04780dd01aa218c0068c8d191632142408263005e0bac05440d590c61c2c6468c850902061a051c19b0109023e5ad802500e2003404c80f3011e5654051408f804a023c05bc0eb0157003403880f30147106c49d408f8926098c00680dd191617d42498245214a046c024870b0d36106ca13948308ce160423d85452dad02364a2893b08ba2502012c0ab001a18dc0128b5b003a2ae202ccf292a2d0096012802b000e49dc06e8481011a023c05180b1025a0162047c0a10aaa120422585f500c2023a046c00d0011018609081512a5a5402016c70b083e4cd438783ee804b026455c802d1965007600e8024805b003431b800f16b500962108060801f0074031400d81ba009405b800d2cfa32ba006c0dd016e1204006803d004a062c0568097001e03c42738637091600b4307829d1572152c4c88281198900b60c580ad001a025c07880dd09ce122c05b8481004a061431b808d005902de0c580ad001a025c0be4025804a052404c400d81ba062c056802501aa029c07880b7001a2e94b3e8b6081ab02dc00680dd01aa32bcb3e8cb281ab02b40128099031659fc01140b7804a02dc053818516d203742a384e7031602b4078848b2cde02640068637053a03540aa40b781c22ae431b800d015a02640c58023053a03742a384e722765af408d80b7091604c41408cb3090205562b68a528263037466190af105a201483c8df2816f02dc01240e1830a2b1c31b800d015a0a740128099030a037427380b7091633942408df90502108452740b7883a05a2006c00d0157218c5ad400d804a026400680dd030a062c0568023226a43a408d81312b9a02ac8e587ff1dc242bc65d40ab99ca337c7958c78801b00940a48025015a02dc007800d015502de93b802a811b0a046fc4025997a055407080b701ba120404c83cf089602342fa8025098e45ec8b5802f0fce046c3fc88072dea472c83c8aed008f1a5c6c8402582aa02dc06e80e1030a009402396f510c64e64836811b19b22c0c0c4967d1a6500960aa80e101ba12040c2817f2cfa0094578417f830a37e407081850bea02dc06e817f026202a4122826319b21c2caaf8ca882ff12046549581005d02de07080b7032e03740bf967d160905fe05b8dfb016e) (ReplayFast.packedGroup 6 0x8c5ed8b31016600d486b824500e5008e31e80248037003400785ff012a10dc26285cd004604b401680370036468c0284037801e17342ff8095086e13140068023005a04b401b91a319c900de007802d025a04bc2ff8bcb0af620b4929911b17a500b6096855502b240240008037005a2a32000c1590aaa55f41e6802924261ebc000916526f100de096801f025e00dca37805c806f05642aa802d8af600a44164023801e17342ff8095086e131426c8023001900a6224812f1d62204c05a852904fa1cd48e44023867618f40118cf9004b4024562402399f20cec31e814d001e007c2a78159004633247ea8ce32d762d9a011c48b1aaa467c098895480372a540cd8bca801b003c2ff801f0b9a018c00d800d0092038c66c90c919a602cc207400d8036018c01b800d001e007c2e6802d03362ae200dc063006e003c2ff801f012a10dc26c84e10b9a008c00d802519b21ca402a929e804b43240144023804a008c5b4402580760f3491c8024807700ec5b04063801e17fc04a843709b217340318e2500f201240718cd680f3018c01b800f0bfe025421b84d92c922c641cb8e5680c7003c00f80ff001e17fc04a843709b200dc5b38ac519c6335cb238729048a11fc94f4037801e17fc00f8095086e136427084c50b9a00dc98d83dd19b2467c6694037801e007c01b812f0026018c5b4946319c9018e864806316c6337c953957c80c7056424586fd082e117c24a8e05232659bc5124037a8b257042d1848c802733e48ce925319d5003600785ff012a10dc26285cd006e003400996491982336413390e9230202a4019811b201246d458a40138bfe025421b84d919ae17fc04a843709b2173413795c7026e51745868e4b072e38e2006c037001e17fc04a843709b21734031800d19b218f48048abc801b003c2ff8095086e1364270812f0b9a003403c80b32a2e332a006c00f0bfe007c04a843709b2138409785cd00f202cca8b800d2012006c0094079801e17fc9e4807880c700dc00785ff012a10dc26c85cd00c6336431e90091631018e00785ff012a10dc26c800f0bfe4f246644037801e17fc04a843709b21734036803724ee0f746604037801e007c03180791aaa08b401b8cd880f30ac40554063801e007c6648d55045a018c66c406d8bfe007c0599458801f003c0304065821a20ec34287410ac259142a0853f08e610048504063a33a396a028d239164500160958051000a398a029c05301de46845e5805da1922f1a029cb7b233a2dda028c0ad068e0e7c69d402f92ca257c15b8960805b33942a7815900562afc02880eb285240243cc879b02363c7c3da81a5075633449ca8ca104325b62015d31b00c5003e00791d7013100a602e8b6319da2b0409580eb2295003e0078cb2803b0f349db401b8d0a506a007c02f001e2ae40cd8cb8801f0264017800f0036156c8c88ab9260200ac3be401b842200a45638ced18fe03ac00e400f8132003c01781390036156c80f91911cf500ae92d8cb4803702b400d8cbb00530e5c8ce8ac0801f0f7c0078029091600b40798341007600ac0bd80d480570f7c245932f0f1a3c7c980802b158a1a04af18481291e184c4e6403b9506066c5b3402d805a494c01d8cfb225a33ba01dc251295e32e2016c3df0916001ca728b670aaa00b45b484210ac2299a016d0c9031d00a60078029005a0234015800700760282016c0290132156c0474029801e00a40168b6919fe2b1c01dc2510b6500b61cb919d00562b043408d908053494c65d919d1969007601c8151267d003e0078cae8037105403c90b100da045c8198112801f0264a43801b017e006c664800f00365a0c008400f8036003c0cd8aba803700b4007801b005200bc001801d00c900beb418098805300b45ad401b80362d9c0798863158a0f7c245805101d6522449e877f2aee51d200dc003033600ec565801b090215541ef80f3091600a4084856f140d00a6ae6819b005d006e0cd802b0a2e066c344846512ee2b2443185551566571c029801b00525b4a01dc19b1505003e0078cae80272c3c8648b0a801f004c0168099007632cc87b800e80772d8420e95ca8027026400980a310c600ec8118abf01d6048ca358ce481470264009802d151a03ac079848b2cde24f2009c02d23ae004a017cac121922b1a00dc70b2aa5004e051802f012201240528ee504c6051c00d80130836520a051c003005e0124052811b1a024024565402f80062db2016c02d199a563c0168099014602dc06c80c50d1243dca25802e818b000c73a8e87265a467474940b7814600b404c869b016e03145928e65006a5b2c81e96e51ce1031620d96bf159233bcb658cfe816f00b405b968f19cd02de0018d02814700b404c80a3016e000c73a8e912b8210742aa847b2afa3a4c2b089be816f43dc67340a3805a33ec0169239159100b60168cae811b1a04a25402dab1e32cc04c8061011a00b405180b71571028e55989e5014502fe0018cce816f0474051c035294d023e2108fec80c733948ce8cde805b026401680631966023687b8cae80c700b40018ce90132018c0018ccf026a33f2031c0992b8211ec001957d00c65bb4729402d80c232cc55c8099247200d40758cb928d63d8412c8cb1005a32ea030c003197d00ee0018ce8805b025409d8ff3203d008e91c8ac6802f)))) (q (q (ReplayFast.packedGroup 6 0x3cc02580eb012e3c34268404b809602a4b28800080970004025809881535b5404c403381261ab4019409381260002051c41715710256a3b8098812358c428d8ef0811f059c0994073898e01ca01fc12b044d006634d846727122834979803f1c0a1ab400c408d812610da03cc5ff07c501de066817707323f5a00dd0c1003501ce2a3926e80df1784505406d85f2019c1ae406582f24ef4b2981c71fad012e26f81790095018e3488fc080b3094433485f5011600d425e9072809301c4079400380060124a2780b12cfe000a015d1890172130c1ae810b041200c2001c60b0122000c30180650a5e0164015862c80b3000c30180910002019405884370df6138c29781950d1a4d3c31885db0b8e099c32d806d00b201a43b5976300c501b600180651dd602c2032c6030d5a09bc08080988007000c032883f01610196081800280b3032c7784003800632c201dcd7b15be556c6be4019a4661d2c1d08fd68007000404c80030bfe10ccb0e9347289e04dc00c80151de202ec01d84c301be462434a847900b100ee04c800300761a44000944f002a02ec00c826f08ca18d4298872f2dba48c201dc6231f81000e04c8091086e000c94d84e1007601943488091086e138494d8001014e3364a49947708ca15146608091086e13147e38147014a02a400a8ef10176130c0a782f3021a0b047a681272682334a031c35d00ce060c52d403b80025874a27801509860be403186950075018e13793c6807704bc1ae4003812210dc001806319ad000e0488001086e000c031803b098a029c346947708ca15140328f290c5a1c147e08fc70eba554c2728cdd088e01b40bb810f014a0054778835d1fd24ea2036c0bb1fae39a4010804f2a0e0a6c0889699023617ac2d693b9100e0ff46be8e55236e2c5a032c68d08ca4d3c1338ecd0c62177c073403b80023e9c89d927700be3f8c01d81d9021e032a031c001268e513c09b801509ca02ec296868d08c9000e0488001086e05bc0a18cb12c3a4d1ca278137002a139400180ba80c304b42aa927880bb015c01c83ab0fae01da000c00117d901564d789b7095a26c2029c0511392275425d893e80a301144e784b51279011625784ad128d009690a878f0f6a009201bc03719922b1400086c4807f1a74a0d806b2c6228340b9841525e6037c251949f076a3a5c35486ad0dc60b4c3b5857504ba1cca01dcfab00be44ec02081a9288a01fa01bcac5007600dc02f803f0086182c15286371fc658c48c4829b0126017cb188fe305e2146ca22807f01ea499c06b86ad0d5e11dc375403f800230cc02f863701321084a22803f1fc236a433485f5020e44cc3c8885d29ee383201fc421008a5164a2380828077026456294931c4d00de0008c3280671abc304929a804f009c06390fd07e500b6919876c80575ba405840298aaa4854075819e804b15547ff402381d6548200fd3971fce472a00ec95906ea278a00dd27b190d004e04b84f501e23412000c00100c1003e278900a800302647e48000801b56646464005812a057a000c001190d000e09785ff0a5a14cc21b8f31239100060308001001e0014001800d2149000e00785ff000a024421b80010006134c011800f000a000c00080ad226a007c09785ff2c92471c2b08741018201942e887708007003c00280010006003601185ff0122007421b4003815a003c002801f292603cc006848b000206042ff8091086e592400d80032e161394239801313ce28542578a12802700042484003801e001400f949301e60034b24801b0bfe024421b84c5025e000c009816b0ea65c8a00dc005001e007ca4985ff012210dc26280010035004e056800f003e524c079800d091600040c08012804759240a3401b824e34240cd801a803b140c0a14005801e00148eb801e800b003c0029023003d001600e80f3000a02b400081810046122c4d28145001e050c3ae8012803b003cb41801e800b003c09785ff0c5a001409f80f3015a00040c08023091626940a2800f025e17fc2ed85c70006058432e842502a205641a3827d00de2b6a001c00f0b3a02b400081810916182c00185db02c205440ac8347004a3522002c00f0bfe007c097862d000a167491f888904e1001605680010302008c24589a5028a003c09785ff2c8e1ca4122862d0b020014079813f0bb6004e2488160800b008c92980130002014c00e948f0009003600f87f50e4e159c0064023801e04bc822801e801b144428a92ad08de123a000c061012a003c2ff812f086e138426c800101860004006800f0bfe025421b84d9098a173407e801b004600a4672819b158d00a609685550bfe025421b84c502b2402401491a5157d008e00d812d001e007c305800324ee4dac98d826d004600ac012d1b5007e02ba011c12d0aaa05648cf8cc51faa00a43d7401b803633e4562839719c5006e007801f263633e48cf8cea8003003400785ff012a10dc262801b004604b40368001005a00942ff812f0b9a48e459580b32236435c3c4815a804b17fc04a843709b2138402a8024805b003c2e685ff012a10dc26284e109b2006c011800d025a01b40008555025e2a54059862d0e0a00945e9911b0efa20b481e8501006642b2012c12f003e17fc316931725210006007900900022a0a011c01b001a0cec00785ff012a10dc26c85cd00da) (ReplayFast.packedGroup 6 0x3bc6b0402f9b2a336493c8d868053119401280f10082038407c800500d202ac1d080d9015202940468cbd0052179c3ae85db00ea00bc0c989b51366184c4dc40298ed602f41cd8052800b0384052802501e201cc002806500660324014404180be037c0208093018e3b3c06a808281e31a5c7e340ef807249ba076c0b300fd03a612280e91de6023465e824b193503a65ad8cbd04a20232073c02101760bea057c0df01c2010c041831b0646017c03980e71e9a194405793211e9a0134245806a81cf013424580cd12a9038e80e809881c30bc417780aa8163010c05880930105037e02f806c8103020c1ca808080e301c407b408980e20222040c0811571020e0418ab880ff01fc55c4087810e2ae2059c237157101f603e8ab8816308ec55c409388422ae2020c0411571010e0218ab880bf017c55c406b88ba01aa004c04d0011023eaa980b08103017c040408380be020a03fc05f00fd00aea498ab8802302cc02680108003023c0004005800a0004049802a81bb00141ae800081b7129c00040d9800a211a06bc297000103560028fe881a75d8c00040cfa4d20002066c0050561032e0698000818f58c400040c5a5e60002061c295000103067548000817f024c2b940bd812614ba05dc0bd000102e67bc800080d301a400040b7800a394205ac005199102ce0028cc2815f024c21b4011800a0042055c005053502a605c80008143024c0ef4091800a09da046c005195d0226002824280bf017c0004079800a36e203bcfd7000101ce05d800080db3bc4000406782ce000201fc16d000100ee01d803f00ce28ca035c0af13a6272425b89d480cf12bc51a4051a15233aa026c41b00971a5c231403b807627ba01fc4b9096628c201dc0ab13d500c619193cc805300040498090804b0004002806c8033000403482051de1004e2a785471711002e13a80058032033c01280010132004c76c854503622ae40058035000a31bc26489a924de217c6b04025819e006404c94871ac9006600080130132002c0d88ab910be51dc01294f1003238249938e0c80330264012801329e251dc00580052846385c00c8d24804b02640099477004a02640098ed90a8a00140148d2100623862014c001001600140d88ab92d960064693402580020264009947710be002c0d88ab91c125b2c7074019800206c455c800b006a0062009c0992b3e004a00cc11d22bd004e42f800b00320e9ca438e0d1ac20004002800b290e004c00c81b1157200ec014800103622ae400592150f1e1ed434e8097000a34ec8018fc1004900ee00081b115724c9c0054019807602840a0801919cd00ee050959f000200640d88ab9001600d401d878d1e3e00fc81e885f1cc900ee000803b03622ae40058035274a00fe00c885f1b1100ee000800b000a06c455c80891a8a00ec6a796cb2b3e31ba01dc0052daa0222018c001001606c40188ab880330284a438018806303ac97b40199c4e0014005947b003200146404019801604940c28cff000206c455c800b006a01ca00bceeb0131002e04c869d01323f1c00580170061002e00080170032002c04c800503622ae45ed8b7b1716048426491b710be2f2a00bc0190132005ca25800b16d1006604c94870002001428b80990076283403584c301be4bcc9c48e950032493201dc00b1756002c5bf800103622ae402b90c7001600145aa40318016012c04c4019800253ac2bc86ab0119002e04c8017000200140d88ab90016549c6438c73197254dc659400ba4ea512cae68c87000a31cc65d8cb1001632d200bc69b0131001604c885f002e001405484150031009ea3a8f3680330004a438018802f00040d880172b3e03ca00bc001004e521c05481b11572005c0758c95191e324caad8c8c804f00040b38162802f00040549487094e008400b8173091624fc8098050804b398c1d38bd280430004033817501750016002801780020a3c0bb8fd6800b0004a3b80ff0a76008405d81750d2a05cc0d882fb1d2e01dc00b8093000a18043018079009a073401880c7004e3ca43704017800201dc34a8021017605d40b9947701fe053c17d8e971c3649a40548ed90a8a06c455c83b5047a091405980170076361c73594d7004900ee01d8d852d96398201dc4c72682360c72a81290049005e55c8017016a00fcaaa803a816b51f401a809f0f121e3c40287b5281640046c6401799b255546ca80eb29ae005a059cbad01662ebc01c955b00e62f0c0968b8681672f2cad48bc680ef000401080bb02ea05cc13381d480433bac000869500ce05cc17d8e971c3601dc05980152302013c01080a901fe51dc76c854502de06c455c83b50dc60b4411e80b9048a04640888433098a1384271811b1e5217ac31685ad0e0a02d45d6963d0f1602dc6cc8e8f2d963a0205bc77f100e4e046c694891cc102d6a0c8ba9006a3b8a059c00101261a5470d8077004202a4a3b84a71db205cc00284d9240601e408c8509017205c416885ab2ac502be22e80af26f612ac4e740af895a12c44e540ab895627b203ac94512720adc498404b830a012c0a289a5015602bc059826900ea2ae2057c0f300eb02bc03a40b3830a012c145406580ca0002057d343000101ee15a82b700f658f2055c001012e06140558ab925263c340a2842112a502ae05580ad830a321a055c18500e2)) (q (ReplayFast.packedGroup 6 0x24e0498098802703440094063aae60262023c047013101560318098805700ac04c40018002015201bc0d1006d016e000805a810b021404c400980120262065c0d129c903260688352818b034402988868183034432140bf80a6034406640bd80a620f205cc685013102d60688053091502ae0688144815300040d140a5800225f2050c00114c5026e06880b4812f03440a6409581a2014c5e4408f80a6361a044c0d117b501fe0688d9480f703446f1407780a60344735407180a6398a037c00114b901ae0688cfa80cf00040d2406580a6399a02ec0531ce501460298d60809b000415c404980a6360a020c0d11c2d00fe0298dcc80771a5c04c403981a2355a01ac053179500ce0298bc6805315b404c40258132014c7758c8c8037006c04c80d100a600947758d84804b026406880331925006e068801b175a02640688053014e00946e580630db5009606880990072029c00190a9004a018c6f140258132000402b94890f061ed43c287d901d6023410c8247022a017413e866500ee11940a785450349006e06880530132006c01980951b1a03ac024848b254e24f200dc09900a60344a3b8e60802f03440298027004a005c00d8e0c804703440298e0c80370264025801b01a2385c068808d1b5202640688415018a12542dd85450d1a03ac188859d061e3e7c3c68f1f102e50ac802401b8046023200bc027002e006c01380170002014c02d8c8c804b02640138eeb004a4c9c6434025990e009c04c805301a25b2c012901d1cd5009604c80d1006a40f43bf87fb0f164b0c92c83e7048a535c2c08024804f00a401d80d101d2009a01dc05319cd00a601480988003000404c402d80be031c0738004804b1a449894001a03a0344000818b005a0124026848b007e00e434b803b00a2010403280cd28ea094404d87890f1a201478f80eb2846009480282b71401019600080eb01a200040c580491412019479b82b501690196a11800080a303440c5804929ca03ac49e4041807e0004a1180d1000200b402083ab0169010607580d119ae02d41889521194d00fe0688001031600b401d8011009a03ac024803f134e1a5c03d8944807f014401dc001011a0eac037402d808200ac07480d1009a122c058805f00e6037c000818b005a54941ca800b01ba26044b48685019a0adc4c3402d81a200b4026848b0162002c194402d8162017c03980df009a00040c5802d01a20b94245800103160e94074800b130203341d5893300ca06643ae894b260e06e2016d5250061007639286d8801f02ec342804300be01cc06f8375014201fc01880bf0ed5001602f80c701ba0354a92807e800301ac04b8c8701320e94775800100be01cc00281a901d2003c1098093010d003e068805f019e052c026848b00e606a401f80df0ada0614007801901720c84967834b0d5a0dd47c0802c801f021c01d80a301b500160688c870132000402f8073019e037c2b6806b012e001402683a50386089400783951291003e0688099190e000402f80cf000a01340358097074a089404780108003034464380990ada01ac002804d074a003c033800103825bdc038400f81a2321c04c8eeb000a013467380d1190e0264002804d19c603446438099000a01ac0268097074a15b411280710382053c00780d1000a013404b822520fe1e3478f9573082a41041748d3a801f03446438099000a004403582510ada013404b822501120adc34b898713b2003c00e4071990e01ac83f878d1e3e00d4072807103523f6c0394071819602944a4831f00e102960688c870132001400883a5011f084c34b8f4c811303446438099000a01340358097044a0044775813d029602444a5406b990e02640358eeb001901ae0688c8700d60262041c0d1192501d6068863c80df000c006406d81e20262035c00500a101a606889a480cb260c499819d12f90186019809880a7013404c4007800e01460268ba8809700cc6434045818e527c0394033800a1a5c2b440059dd600140198b6b01d2009c019c08d19721204019802f96b6094401740338c160012017cf3716b500a60028b5a804b33e420a940b254d005606983c90181003604c8005800a0134b84800d19c6003400280472046036cb848041011a00a405d80f1197a013400a81cf0432012424580eb127e24f449880890642011200ac04d002a4e640918dc92152373200ac0eb011a383c2d78dfe801b0014811970900820234014868108ca15140238cbd1dae003407591cb00c21ffc40187b50f0e5224962804f00e6053c0d0811b1b4a4e54700400d8082011c01c808d0a8a03ac0068de31cfa5bd49cc903d0236023c3c183ab1fdd003601c8050800b0014078808d197a0134acd8697091635ac00686691399001602080f1000a009400a806d01c203e406380d5008e0134acd86971f82122c23280db011a03ac03a893d127e1d94022400580520294002802f0082011c026959b0d2e3f0470b8e252dd63832017c04100ee053c08d804d0d2e11942a280eb03421ec43fd91cb196500a60788c86800b012cacd802501e2010407080f9000a01a406c808d008e32f402680290112407424580db005e35ac0068669139a1174037402f811a00bc0758074805f178403540298d2e4e640788041014a046c0238cbd009a11942a28fc101b600a40178d65098e) (q (ReplayFast.packedGroup 5 0x292009c01500120004036802c8023006c00a800100da003400580432a4a00c49e681af062a001400880a5003600040718009000e00ac00a800b039202e405a80430102028c06d817103c6024400e871b0d621cec3b54011802a006c000806d0006002c0219525279a0c54040807d001a55e40fb400b800601b4009832b000201b40098037010601b400a80110006001c01580750192030c1de800a8027004c00b8007005601b400c40178046004e015800324b21e343c787fd0f6a004c00b8edd00d5005e071806d004e01ec01c854f0151004e00b80030056038c03692590f1e3b840098481215e0fa46cd85891ab1005e036802b000e000c013801724b21e3c3da8c870052030200bc02b01d2026c001802b01c600f404f878f1dc2120485783e900f2162405b40118042002600080070126018c03480b50156002405f8a1c80130004003802b00060044058809300c602f403492590f1a1ff400490910181002600f801b004a001c00080030126018c0428069002249643c887d929c200240434011803e006c000802b004a001c001809300c60214a708087042602c405e80690022014c00b809e8033014c02880138006009c2aa802f0139003601580e88007038c003800316d1001e015800c8007001c03080130002032c049801b0002000c05a806f14ce1d940d78a6b010e27f400c8319096a0114532402b800200aa017cf130151002e00580e9014900a62aa80a8804f053c00d402584fa005200fc003018d006e0018072802b000406f400380be0006001860b001a023400f8001090200ba000c01b01760094001860b001a011c00f802701b600045ab8033006a00a400a854709320282000c0470036009401380db000602348398789100a00ec05d80d7002a02d437180008077011c024940b011d009e0c28050804b009400f805b0006182c0068006804b007c2aa80eb0095006e01d80e300362d6c023808d003e000c045907304a21e24a57802500ca16a40384025803e016c046800320e61e24402940b00ba023c33480590052276200fc01f008e010200fc01f004a038c03b40258006182c00f808d004a003402b80e301124154839402580c2007c056807e803f007c0308c872dd6007e04680030036165c04a401b8006182c00640179dd20132004c2130099000e0138017003600940278055003e029c001808d272e1ebc3d988051e3e401410c8009281600fa00fc003003e0232027c025003603ac2aa80070097472c3ff88030f6a1e1c0339489029e013c039402580960092007c00f0131014e029892c8097012c04c40af81a202bc04c40b181620262051c0a30131) (ReplayFast.packedGroup 1 0x15000e002400d806d0002000c0058043001a004c07680b30636004400280c5015e025c087810b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34931 : (runProg 6 (evenMask 217) (s34931,get4 s34931 0) p34931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [52, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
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
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h72 h74 h85 h102 h103 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have good : Claims4 f s34931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z945 27),(R Z5017 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1799,(R (R Z7055 u21 21) u85 85),Z1799,Z1799⟩,⟨(R u101 Z2732 101),(R (R Z7579 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z189 u72 72),Z3864,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1158,Z6713,Z1158,Z1158⟩,⟨(R u44 Z2128 44),(R (R Z7185 u10 10) u74 74),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u116 Z2891 116),Z7785,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z622,Z4448,Z622,Z622⟩,⟨(R u27 Z1396 27),(R (R Z6812 u21 21) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2355 u38 38),(R (R Z7285 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z772,(R (R Z4804 u8 8) u72 72),Z772,Z772⟩,⟨(R u27 Z1558 27),Z6934,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2541,Z7442,Z2541,Z2541⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1013 u52 52),Z5199,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 Z1863 116),Z7087,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2779 u38 38),(R (R Z7607 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z290,(R (R Z3982 u8 8) u72 72),Z290,Z290⟩,⟨Z1199,Z6734,Z1199,Z1199⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7205 u10 10) u74 74),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u57 Z2923 57)⟩,⟨⟨Z675,Z4664,Z675,Z675⟩,⟨(R u91 Z1429 91),Z6842,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2394,(R (R Z7323 u21 21) u85 85),Z2394,Z2394⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z799 u8 8),(R (R Z4838 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1597 91),Z6956,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2583 116),(R (R Z7490 u21 21) u85 85),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1035 116),Z5462,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1969 37),Z7113,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2813,Z7654,Z2813,Z2813⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4021 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1228,(R (R Z6755 u10 10) u74 74),Z1228,Z1228⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7227 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z713,(R (R Z4744 u8 8) u72 72),Z713,Z713⟩,⟨Z1503,Z6886,Z1503,Z1503⟩,⟨(R Z2433 u103 103),Z7360,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u128 Z3245 128)⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u128 Z1647 128),Z6982,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R Z2646 u123 123),Z7513,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1134,Z5718,Z1134,Z1134⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7150,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R Z2857 u103 103),Z7735,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u91 Z558 91),Z4108,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1355 u89 89),Z6787,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2320 101),(R (R Z7249 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u116 Z3093 116)⟩,⟨⟨Z744,(R (R Z4773 u8 8) u72 72),Z744,Z744⟩,⟨Z1534,(R (R Z6907 u10 10) u74 74),Z1534,Z1534⟩,⟨(R u128 Z2469 128),(R (R Z7413 u21 21) u85 85),(R u128 Z2469 128),(R u128 Z2469 128)⟩,(R u128 Z3304 128)⟩,⟨⟨Z914,(R (R Z4898 u8 8) u72 72),Z914,Z914⟩,⟨Z1732,Z7028,Z1732,Z1732⟩,⟨(R u116 Z2690 116),Z7544,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z973 91),Z5025,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1814 u103 103),Z7065,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2748 u85 85),(R (R Z7588 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z193 u72 72),Z3874,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1170 u21 21),Z6719,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2164 u108 108),(R (R Z7190 u10 10) u74 74),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2895,Z7810,Z2895,Z2895⟩⟩,⟨⟨Z643,Z4512,Z643,Z643⟩,⟨(R u27 Z1401 27),Z6819,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,Z7297,Z2368,Z2368⟩,Z3175⟩,⟨⟨Z776,(R (R Z4810 u8 8) u72 72),Z776,Z776⟩,⟨(R u27 Z1566 27),Z6940,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2560,Z7450,Z2560,Z2560⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3727,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,Z5292,Z1018,Z1018⟩,⟨(R u37 Z1885 37),(R (R Z7095 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,(R (R Z7621 u21 21) u85 85),Z2788,Z2788⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z3990 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1205,Z6738,Z1205,Z1205⟩,⟨(R Z2222 u123 123),(R (R Z7210 u10 10) u74 74),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2933 121)⟩,⟨⟨Z685,Z4700,Z685,Z685⟩,⟨(R Z1470 u25 25),Z6850,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2406,(R (R Z7329 u21 21) u85 85),Z2406,Z2406⟩,(R u128 Z3199 128)⟩,⟨⟨Z804,(R (R Z4846 u8 8) u72 72),Z804,Z804⟩,⟨Z1618,(R (R Z6961 u21 21) u85 85),Z1618,Z1618⟩,⟨Z2587,(R (R Z7495 u21 21) u85 85),Z2587,Z2587⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,Z5478,Z1107,Z1107⟩,⟨(R u37 Z1973 37),Z7119,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2821,Z7665,Z2821,Z2821⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4028 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1248 u72 72),(R (R Z6761 u10 10) u74 74),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2285 37),(R (R Z7232 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2975 121)⟩,⟨⟨Z721,(R (R Z4752 u8 8) u72 72),Z721,Z721⟩,⟨Z1510,Z6891,Z1510,Z1510⟩,⟨Z2437,Z7383,Z2437,Z2437⟩,Z3257⟩,⟨⟨(R u65 Z866 65),(R (R Z4868 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u128 Z1651 128),Z6995,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u116 Z2677 116),Z7522,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1138,(R Z5757 u36 36),Z1138,Z1138⟩,⟨(R u57 Z2070 57),Z7164,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2863,Z7746,Z2863,Z2863⟩⟩,⟨⟨Z582,Z4264,Z582,Z582⟩,⟨(R u27 Z1364 27),Z6795,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2330,(R (R Z7255 u10 10) u74 74),Z2330,Z2330⟩,(R u57 Z3111 57)⟩,⟨⟨Z753,(R (R Z4784 u8 8) u72 72),Z753,Z753⟩,⟨Z1538,(R (R Z6912 u10 10) u74 74),Z1538,Z1538⟩,⟨Z2476,(R (R Z7420 u21 21) u85 85),Z2476,Z2476⟩,(R u128 Z3311 128)⟩,⟨⟨Z922,(R Z4911 u36 36),Z922,Z922⟩,⟨(R Z1737 u38 38),(R (R Z7038 u10 10) u74 74),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2694 116),Z7558,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z985,Z5039,Z985,Z985⟩,⟨(R u116 Z1847 116),Z7072,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2758,(R (R Z7594 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3879,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1183,Z6723,Z1183,Z1183⟩,⟨(R Z2168 u74 74),(R (R Z7194 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u128 Z2899 128),Z7840,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z665,Z4544,Z665,Z665⟩,⟨(R u91 Z1421 91),Z6826,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2379 u102 102),Z7309,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3181 u64 64)⟩,⟨⟨Z781,(R (R Z4817 u8 8) u72 72),Z781,Z781⟩,⟨(R u91 Z1580 91),(R (R Z6946 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2570 116),Z7459,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3745,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1026,Z5382,Z1026,Z1026⟩,⟨(R u101 Z1899 101),(R (R Z7099 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2803 u102 102),Z7634,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4002 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1212,Z6746,Z1212,Z1212⟩,⟨(R u44 Z2229 44),(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z699,(R (R Z4735 u8 8) u72 72),Z699,Z699⟩,⟨(R (R Z1494 u85 85) u89 89),Z6869,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2415,Z7337,Z2415,Z2415⟩,Z3204⟩,⟨⟨Z810,(R (R Z4851 u8 8) u72 72),Z810,Z810⟩,⟨Z1635,(R (R Z6968 u21 21) u85 85),Z1635,Z1635⟩,⟨(R (R Z2618 u52 52) u59 59),Z7501,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3789,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R Z5547 u36 36),Z1111,Z1111⟩,⟨(R (R Z2032 u36 36) u38 38),Z7132,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2836,Z7679,Z2836,Z2836⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4036 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1252 u72 72),Z6767,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z2296 37),(R (R Z7238 u10 10) u74 74),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z726,(R (R Z4757 u8 8) u72 72),Z726,Z726⟩,⟨Z1515,Z6898,Z1515,Z1515⟩,⟨Z2444,(R (R Z7398 u21 21) u85 85),Z2444,Z2444⟩,(R u128 Z3294 128)⟩,⟨⟨Z887,(R (R Z4874 u8 8) u72 72),Z887,Z887⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7003,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2681 116),Z7529,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3543⟩⟩,⟨⟨⟨Z141,Z3839,Z141,Z141⟩,⟨(R Z1142 u85 85),(R Z5770 u36 36),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2100 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2881 u52 52) u64 64),Z7760,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z608,(R Z4330 u36 36),Z608,Z608⟩,⟨(R u91 Z1380 91),Z6801,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2341,(R (R Z7263 u10 10) u74 74),Z2341,Z2341⟩,(R u121 Z3132 121)⟩,⟨⟨Z759,(R (R (R Z4789 u8 8) u36 36) u72 72),Z759,Z759⟩,⟨Z1544,(R (R Z6919 u21 21) u85 85),Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z7426,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u128 Z3315 128)⟩,⟨⟨Z930,Z4957,Z930,Z930⟩,⟨(R Z1761 u102 102),(R (R Z7042 u10 10) u74 74),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2699 116),(R (R Z7568 u21 21) u85 85),(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1001,(R Z5117 u36 36),Z1001,Z1001⟩,⟨(R u116 Z1854 116),(R (R Z7082 u21 21) u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2771,(R (R Z7600 u21 21) u85 85),Z2771,Z2771⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3884,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1195 u85 85),Z6729,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2175 44),(R (R Z7200 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z670,Z4608,Z670,Z670⟩,⟨(R u91 Z1425 91),Z6833,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2386,Z7317,Z2386,Z2386⟩,(R u128 Z3187 128)⟩,⟨⟨Z789,(R (R Z4827 u8 8) u72 72),Z789,Z789⟩,⟨(R u91 Z1590 91),Z6950,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2578 116),Z7477,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1030 116),Z5432,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1959 37),(R (R Z7105 u21 21) u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2807,Z7646,Z2807,Z2807⟩⟩,⟨⟨Z343,(R (R (R Z4010 u8 8) u36 36) u72 72),Z343,Z343⟩,⟨(R Z1222 u8 8),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2236 44),(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2949 57)⟩,⟨⟨Z706,(R (R Z4740 u8 8) u72 72),Z706,Z706⟩,⟨(R (R Z1499 u85 85) u89 89),Z6876,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2427,Z7347,Z2427,Z2427⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z824 u72 72),(R (R Z4857 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1643,Z6976,Z1643,Z1643⟩,⟨(R u116 Z2626 116),Z7507,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3813,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1115,(R Z5613 u36 36),Z1115,Z1115⟩,⟨(R (R Z2036 u8 8) u36 36),Z7140,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2850,Z7695,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4048 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1344,Z6773,Z1344,Z1344⟩,⟨(R u101 Z2311 101),(R (R Z7243 u10 10) u74 74),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z2998⟩,⟨⟨Z733,(R (R Z4764 u8 8) u72 72),Z733,Z733⟩,⟨Z1527,(R (R Z6903 u10 10) u74 74),Z1527,Z1527⟩,⟨(R u44 Z2453 44),Z7406,(R u44 Z2453 44),(R u44 Z2453 44)⟩,(R u128 Z3300 128)⟩,⟨⟨Z901,(R (R Z4885 u8 8) u72 72),Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7013,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2686 116),Z7536,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3859,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1146 u85 85),Z5793,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2112,(R (R Z7178 u10 10) u74 74),Z2112,Z2112⟩,⟨(R u128 Z2887 128),Z7773,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R Z616 u108 108),Z4364,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1390 91),(R (R Z6807 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2350 u38 38),(R (R Z7278 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3142 121)⟩,⟨⟨Z765,(R (R Z4799 u8 8) u72 72),Z765,Z765⟩,⟨Z1549,Z6926,Z1549,Z1549⟩,⟨(R u121 Z2525 121),Z7432,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3339⟩,⟨⟨Z934,Z4988,Z934,Z934⟩,⟨(R Z1786 u36 36),(R (R Z7047 u10 10) u74 74),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 Z2708 37),(R (R Z7573 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u27 Z954 27),(R Z5019 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1811,Z7057,Z1811,Z1811⟩,⟨(R u101 Z2734 101),(R (R Z7582 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z190 u72 72),Z3866,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1167,(R (R Z6714 u10 10) u74 74),Z1167,Z1167⟩,⟨(R u44 Z2131 44),(R (R Z7186 u10 10) u74 74),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u116 Z2892 116),Z7788,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z634,Z4452,Z634,Z634⟩,⟨(R u27 Z1398 27),(R (R Z6813 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2359,(R (R Z7290 u10 10) u74 74),Z2359,Z2359⟩,Z3155⟩,⟨⟨Z773,(R (R Z4806 u8 8) u72 72),Z773,Z773⟩,⟨(R u27 Z1559 27),Z6935,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2547,Z7444,Z2547,Z2547⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1014 u52 52),Z5201,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1866 u108 108),Z7090,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2780,(R (R Z7610 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3984 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1200 u85 85),(R (R Z6735 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7206 u10 10) u74 74),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z679,Z4680,Z679,Z679⟩,⟨(R u91 Z1430 91),Z6843,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2398,(R (R Z7324 u21 21) u85 85),Z2398,Z2398⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1598 91),Z6957,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2584,(R (R Z7491 u21 21) u85 85),Z2584,Z2584⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,(R Z5466 u36 36),Z1036,Z1036⟩,⟨(R u37 Z1970 37),Z7115,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2815,Z7655,Z2815,Z2815⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z4022 u8 8) u72 72),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1231,(R (R Z6756 u10 10) u74 74),Z1231,Z1231⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7228 u10 10) u74 74),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z2954 57)⟩,⟨⟨Z717,(R (R Z4745 u8 8) u72 72),Z717,Z717⟩,⟨Z1504,Z6887,Z1504,Z1504⟩,⟨(R Z2434 u103 103),Z7364,(R Z2434 u103 103),(R Z2434 u103 103)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4864 u8 8) u36 36) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u128 Z1648 128),Z6983,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u116 Z2674 116),Z7516,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,Z5725,Z1135,Z1135⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z7158,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R Z2858 u103 103),Z7736,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z560,Z4112,Z560,Z560⟩,⟨(R (R Z1356 u74 74) u89 89),Z6788,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u101 Z2322 101),(R (R Z7251 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 (R u116 Z3096 116) 128)⟩,⟨⟨Z747,(R (R (R Z4774 u8 8) u36 36) u72 72),Z747,Z747⟩,⟨Z1535,(R (R Z6908 u10 10) u74 74),Z1535,Z1535⟩,⟨Z2470,(R (R Z7414 u21 21) u85 85),Z2470,Z2470⟩,(R u128 Z3306 128)⟩,⟨⟨Z916,(R (R Z4899 u8 8) u72 72),Z916,Z916⟩,⟨(R (R Z1733 u36 36) u38 38),Z7029,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 Z2691 116),Z7552,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),Z5026,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,Z7068,Z1815,Z1815⟩,⟨Z2753,(R (R Z7589 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3875,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,Z6720,Z1180,Z1180⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z7191 u10 10) u74 74),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7815,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z645,Z4532,Z645,Z645⟩,⟨(R u27 Z1402 27),Z6820,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,Z7301,Z2374,Z2374⟩,Z3178⟩,⟨⟨Z777,(R (R Z4811 u8 8) u72 72),Z777,Z777⟩,⟨(R u27 Z1570 27),Z6941,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2563 u52 52),Z7451,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1019 116),Z5354,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1887 37),(R (R Z7096 u21 21) u85 85),(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2797,(R (R Z7624 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z3992 u8 8) u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1206,Z6742,Z1206,Z1206⟩,⟨(R u44 Z2224 44),(R (R Z7212 u10 10) u74 74),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2939 121)⟩,⟨⟨Z686,Z4712,Z686,Z686⟩,⟨Z1476,Z6851,Z1476,Z1476⟩,⟨Z2407,(R (R Z7330 u21 21) u85 85),Z2407,Z2407⟩,(R u128 Z3200 128)⟩,⟨⟨Z806,(R (R Z4847 u8 8) u72 72),Z806,Z806⟩,⟨Z1620,(R (R Z6962 u21 21) u85 85),Z1620,Z1620⟩,⟨Z2592,(R (R Z7496 u21 21) u85 85),Z2592,Z2592⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,Z5490,Z1108,Z1108⟩,⟨(R u37 Z1974 37),Z7122,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2827,Z7673,Z2827,Z2827⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4030 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1249,(R (R Z6762 u10 10) u74 74),Z1249,Z1249⟩,⟨(R u37 Z2287 37),(R (R Z7233 u10 10) u74 74),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z722 u74 74),(R (R Z4753 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1511,Z6892,Z1511,Z1511⟩,⟨Z2439,Z7385,Z2439,Z2439⟩,(R Z3263 u123 123)⟩,⟨⟨(R u65 Z872 65),(R (R Z4869 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u128 Z1652 128),Z6996,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u116 Z2678 116),Z7525,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1139,(R Z5758 u36 36),Z1139,Z1139⟩,⟨(R u57 Z2080 57),Z7165,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2869,Z7754,Z2869,Z2869⟩⟩,⟨⟨(R u44 Z583 44),Z4292,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1371 27),Z6796,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2332,(R (R Z7259 u10 10) u74 74),Z2332,Z2332⟩,(R u57 Z3112 57)⟩,⟨⟨Z754,(R (R Z4785 u8 8) u72 72),Z754,Z754⟩,⟨Z1539,(R (R Z6914 u10 10) u74 74),Z1539,Z1539⟩,⟨(R u128 Z2477 128),(R (R Z7421 u21 21) u85 85),(R u128 Z2477 128),(R u128 Z2477 128)⟩,(R u128 Z3312 128)⟩,⟨⟨Z924,Z4943,Z924,Z924⟩,⟨Z1752,(R (R Z7039 u10 10) u74 74),Z1752,Z1752⟩,⟨(R u116 Z2695 116),Z7559,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,Z5064,Z989,Z989⟩,⟨Z1848,Z7076,Z1848,Z1848⟩,⟨Z2764,(R (R Z7595 u21 21) u85 85),Z2764,Z2764⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3880,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1184,Z6725,Z1184,Z1184⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z7196 u10 10) u74 74),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u128 Z2900 128),Z7846,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z666,(R Z4575 u36 36),Z666,Z666⟩,⟨(R u91 Z1422 91),Z6827,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2380 u102 102),Z7310,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R Z3182 u64 64)⟩,⟨⟨Z783,(R (R Z4819 u8 8) u72 72),Z783,Z783⟩,⟨(R u91 Z1584 91),Z6947,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2571 116),Z7466,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3380⟩⟩,⟨⟨⟨Z35,Z3746,Z35,Z35⟩,⟨Z1027,Z5383,Z1027,Z1027⟩,⟨(R u101 Z1901 101),(R (R Z7101 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2804 u102 102),Z7640,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4004 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1214,(R (R Z6748 u10 10) u74 74),Z1214,Z1214⟩,⟨(R u44 Z2230 44),(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z2946⟩,⟨⟨Z700,(R (R Z4736 u8 8) u72 72),Z700,Z700⟩,⟨(R (R Z1495 u85 85) u89 89),Z6871,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2418,Z7338,Z2418,Z2418⟩,Z3209⟩,⟨⟨Z815,(R (R Z4853 u8 8) u72 72),Z815,Z815⟩,⟨Z1640,(R (R Z6969 u21 21) u85 85),Z1640,Z1640⟩,⟨(R (R Z2619 u52 52) u59 59),Z7502,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3792,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1112,Z5552,Z1112,Z1112⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7134,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2841,Z7680,Z2841,Z2841⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4040 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1253 u72 72),Z6768,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2304 101),(R (R Z7239 u10 10) u74 74),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z727,(R (R (R Z4758 u8 8) u36 36) u72 72),Z727,Z727⟩,⟨Z1516,Z6899,Z1516,Z1516⟩,⟨(R u44 Z2446 44),Z7401,(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R u128 Z3296 128)⟩,⟨⟨Z894,(R (R Z4876 u8 8) u72 72),Z894,Z894⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7004,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2682 116),Z7531,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3545⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3841,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1143 u85 85),(R Z5772 u36 36),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2102 121),(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2884 u52 52) u64 64),Z7761,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4348,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1381 91),Z6803,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2342,(R (R Z7266 u10 10) u74 74),Z2342,Z2342⟩,(R u121 Z3136 121)⟩,⟨⟨Z760,(R (R Z4792 u8 8) u72 72),Z760,Z760⟩,⟨Z1545,Z6921,Z1545,Z1545⟩,⟨(R u57 Z2499 57),Z7428,(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R u128 Z3316 128)⟩,⟨⟨Z931,Z4959,Z931,Z931⟩,⟨Z1762,(R (R Z7043 u10 10) u74 74),Z1762,Z1762⟩,⟨Z2700,(R (R Z7569 u21 21) u85 85),Z2700,Z2700⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R Z5138 u36 36),Z1003,Z1003⟩,⟨(R u116 Z1856 116),Z7083,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2776 u38 38),(R (R Z7602 u21 21) u85 85),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3886,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1196 u85 85),(R (R Z6731 u10 10) u74 74),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2207,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),Z2207,Z2207⟩,(R u116 Z2904 116)⟩,⟨⟨Z671,Z4612,Z671,Z671⟩,⟨(R u91 Z1426 91),Z6837,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,Z7318,Z2388,Z2388⟩,(R u128 Z3188 128)⟩,⟨⟨Z790,(R (R (R Z4828 u8 8) u36 36) u72 72),Z790,Z790⟩,⟨(R u91 Z1591 91),Z6951,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2579 116),Z7480,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1031 116),Z5441,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1960 37),Z7108,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2808,Z7647,Z2808,Z2808⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1224 u8 8),(R (R Z6752 u10 10) u74 74),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2239 44),(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z707,(R (R (R Z4741 u8 8) u36 36) u72 72),Z707,Z707⟩,⟨Z1500,Z6881,Z1500,Z1500⟩,⟨(R Z2429 u103 103),Z7353,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u128 Z3239 128)⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1644,Z6977,Z1644,Z1644⟩,⟨(R u116 Z2627 116),Z7509,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3814,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1117 u21 21),Z5677,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7142,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨(R Z2853 u103 103),Z7699,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u91 Z554 91),Z4088,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1348,Z6774,Z1348,Z1348⟩,⟨(R u101 Z2313 101),(R (R Z7245 u10 10) u74 74),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3052⟩,⟨⟨Z738,(R (R Z4765 u8 8) u72 72),Z738,Z738⟩,⟨Z1528,(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),Z1528,Z1528⟩,⟨Z2463,Z7409,Z2463,Z2463⟩,(R u128 Z3301 128)⟩,⟨⟨Z906,(R (R Z4886 u8 8) u72 72),Z906,Z906⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7022,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2687 116),Z7537,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3551⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3860,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1147,Z5798,Z1147,Z1147⟩,⟨Z2117,(R (R Z7179 u10 10) u74 74),Z2117,Z2117⟩,⟨Z2888,Z7774,Z2888,Z2888⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4387,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z6808 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2351 u38 38),(R (R Z7280 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z768,(R (R Z4801 u8 8) u72 72),Z768,Z768⟩,⟨Z1550,Z6927,Z1550,Z1550⟩,⟨(R u121 Z2529 121),Z7434,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3341⟩,⟨⟨Z935,(R Z4992 u36 36),Z935,Z935⟩,⟨(R Z1787 u36 36),(R (R Z7048 u10 10) u74 74),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 Z2712 37),(R (R Z7575 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),Z5021,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1812 u103 103),Z7058,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u101 Z2738 101),(R (R Z7585 u21 21) u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z191,Z3868,Z191,Z191⟩,⟨Z1168,Z6717,Z1168,Z1168⟩,⟨Z2148,(R (R Z7188 u10 10) u74 74),Z2148,Z2148⟩,⟨(R u128 Z2893 128),Z7789,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z640,Z4456,Z640,Z640⟩,⟨(R u27 Z1399 27),(R (R Z6815 u21 21) u85 85),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2362,(R (R Z7294 u21 21) u85 85),Z2362,Z2362⟩,Z3158⟩,⟨⟨Z774,(R (R Z4807 u8 8) u72 72),Z774,Z774⟩,⟨(R u27 Z1560 27),Z6936,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2551,Z7447,Z2551,Z2551⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1015 u52 52),(R Z5268 u36 36),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 Z1879 37),Z7092,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2781,(R (R Z7618 u21 21) u85 85),Z2781,Z2781⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z3986 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1201,Z6736,Z1201,Z1201⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7207 u10 10) u74 74),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2931 121)⟩,⟨⟨Z680,Z4684,Z680,Z680⟩,⟨Z1446,Z6845,Z1446,Z1446⟩,⟨Z2403,(R (R Z7326 u21 21) u85 85),Z2403,Z2403⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z802 u8 8),(R (R Z4840 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,(R (R Z6959 u21 21) u85 85),Z1606,Z1606⟩,⟨Z2585,(R (R Z7492 u21 21) u85 85),Z2585,Z2585⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,(R Z5469 u36 36),Z1095,Z1095⟩,⟨(R u37 Z1971 37),Z7116,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2817,Z7657,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4024 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1232,(R (R Z6758 u10 10) u74 74),Z1232,Z1232⟩,⟨Z2276,(R (R Z7229 u10 10) u74 74),Z2276,Z2276⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z719 u74 74),(R (R Z4747 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1507,(R (R Z6888 u21 21) u85 85),Z1507,Z1507⟩,⟨Z2435,Z7367,Z2435,Z2435⟩,(R u128 Z3247 128)⟩,⟨⟨Z830,(R (R (R Z4865 u8 8) u36 36) u72 72),Z830,Z830⟩,⟨Z1649,Z6986,Z1649,Z1649⟩,⟨(R u116 Z2675 116),Z7519,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1136,(R Z5753 u36 36),Z1136,Z1136⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7160,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨Z2859,Z7738,Z2859,Z2859⟩⟩,⟨⟨Z565,Z4196,Z565,Z565⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6793 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2325,(R (R Z7252 u10 10) u74 74),Z2325,Z2325⟩,Z3105⟩,⟨⟨Z751,(R (R Z4780 u8 8) u72 72),Z751,Z751⟩,⟨Z1536,(R (R Z6909 u10 10) u74 74),Z1536,Z1536⟩,⟨(R u128 Z2471 128),(R (R Z7417 u21 21) u85 85),(R u128 Z2471 128),(R u128 Z2471 128)⟩,(R u128 Z3309 128)⟩,⟨⟨Z920,(R (R Z4901 u8 8) u72 72),Z920,Z920⟩,⟨(R (R Z1734 u36 36) u38 38),Z7034,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 Z2692 116),Z7554,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z979 91),Z5029,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1817 u103 103),(R (R Z7069 u21 21) u85 85),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2754,(R (R Z7591 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3876,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,Z6721,Z1181,Z1181⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z7192 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u116 Z2897 116),Z7834,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z647,Z4536,Z647,Z647⟩,⟨(R u27 Z1403 27),Z6823,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2376 u102 102),Z7304,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R Z3179 u64 64)⟩,⟨⟨Z778,(R (R Z4815 u8 8) u72 72),Z778,Z778⟩,⟨(R u27 Z1571 27),Z6943,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2565 u52 52),Z7455,(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1022 116),(R Z5375 u36 36),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7097 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2800 u102 102),(R (R Z7625 u21 21) u85 85),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z300,(R (R Z3996 u8 8) u72 72),Z300,Z300⟩,⟨Z1208,Z6743,Z1208,Z1208⟩,⟨(R u44 Z2226 44),(R (R Z7213 u10 10) u74 74),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2940 121)⟩,⟨⟨Z687,Z4716,Z687,Z687⟩,⟨Z1483,Z6854,Z1483,Z1483⟩,⟨Z2412,Z7332,Z2412,Z2412⟩,Z3201⟩,⟨⟨Z807,(R (R (R Z4849 u8 8) u36 36) u72 72),Z807,Z807⟩,⟨(R Z1628 u64 64),(R (R Z6965 u21 21) u85 85),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2594,(R (R Z7498 u21 21) u85 85),Z2594,Z2594⟩,Z3465⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3786,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1109,Z5491,Z1109,Z1109⟩,⟨Z2011,Z7128,Z2011,Z2011⟩,⟨Z2829,Z7675,Z2829,Z2829⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4032 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1250 u72 72),Z6765,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z2290 37),(R (R Z7235 u10 10) u74 74),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z723 u74 74),(R (R Z4755 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1513,Z6895,Z1513,Z1513⟩,⟨(R u44 Z2440 44),Z7386,(R u44 Z2440 44),(R u44 Z2440 44)⟩,(R u128 Z3291 128)⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4872 u8 8) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1653,Z6998,Z1653,Z1653⟩,⟨(R u116 Z2679 116),Z7526,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R Z5761 u36 36),Z1140,Z1140⟩,⟨(R u121 Z2093 121),Z7170,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2875,Z7756,Z2875,Z2875⟩⟩,⟨⟨(R u44 Z585 44),Z4320,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6797,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2336,(R (R Z7260 u10 10) u74 74),Z2336,Z2336⟩,(R u57 Z3117 57)⟩,⟨⟨Z755,(R (R Z4786 u8 8) u72 72),Z755,Z755⟩,⟨Z1540,(R (R Z6915 u10 10) u74 74),Z1540,Z1540⟩,⟨(R u128 Z2481 128),Z7424,(R u128 Z2481 128),(R u128 Z2481 128)⟩,(R u128 Z3313 128)⟩,⟨⟨Z926,Z4944,Z926,Z926⟩,⟨(R Z1759 u102 102),(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2696 116),Z7564,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z5065,Z992,Z992⟩,⟨(R u116 Z1850 116),Z7079,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2766,(R (R Z7597 u21 21) u85 85),Z2766,Z2766⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3881,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1193,Z6726,Z1193,Z1193⟩,⟨Z2170,(R (R Z7197 u10 10) u74 74),Z2170,Z2170⟩,Z2901⟩,⟨⟨Z668,Z4592,Z668,Z668⟩,⟨(R u91 Z1423 91),Z6829,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2381 u102 102),Z7314,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R Z3184 u64 64)⟩,⟨⟨Z784,(R (R Z4822 u8 8) u72 72),Z784,Z784⟩,⟨(R u91 Z1585 91),Z6948,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,Z7474,Z2573,Z2573⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3747,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1028 116),Z5390,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1902 101),(R (R Z7102 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2805 u102 102),Z7643,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4008 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1216,(R (R Z6749 u10 10) u74 74),Z1216,Z1216⟩,⟨(R u44 Z2233 44),(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z701,(R (R Z4737 u8 8) u72 72),Z701,Z701⟩,⟨(R Z1496 u89 89),Z6872,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2420,Z7340,Z2420,Z2420⟩,Z3211⟩,⟨⟨Z819,(R (R Z4855 u8 8) u72 72),Z819,Z819⟩,⟨(R u128 Z1641 128),Z6972,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2621 116),Z7503,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,Z5596,Z1113,Z1113⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7135,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2845,Z7688,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4042 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1329 u25 25),Z6769,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2307 101),(R (R Z7240 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z728,(R (R Z4759 u8 8) u72 72),Z728,Z728⟩,⟨Z1518,(R (R Z6901 u10 10) u74 74),Z1518,Z1518⟩,⟨(R u44 Z2448 44),Z7402,(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R u128 Z3297 128)⟩,⟨⟨Z896,(R (R Z4880 u8 8) u72 72),Z896,Z896⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7006,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2683 116),Z7533,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3854,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1144 u85 85),(R Z5783 u36 36),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2106 121),(R (R Z7176 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7766,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4356,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1387 91),Z6804,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,(R (R Z7269 u10 10) u74 74),Z2345,Z2345⟩,(R u121 Z3137 121)⟩,⟨⟨Z761,(R (R Z4795 u8 8) u72 72),Z761,Z761⟩,⟨Z1546,Z6922,Z1546,Z1546⟩,⟨(R u121 Z2516 121),Z7429,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3319⟩,⟨⟨Z932,Z4963,Z932,Z932⟩,⟨(R Z1763 u102 102),(R (R Z7044 u10 10) u74 74),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u37 Z2703 37),(R (R Z7570 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1011 u52 52),(R Z5148 u36 36),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1857,Z7085,Z1857,Z1857⟩,⟨(R Z2777 u38 38),(R (R Z7603 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z3976 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1197 u85 85),Z6732,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2211,(R (R Z7203 u10 10) u74 74),Z2211,Z2211⟩,(R u128 Z2905 128)⟩,⟨⟨Z673,Z4621,Z673,Z673⟩,⟨(R u91 Z1427 91),Z6839,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R (R Z7320 u21 21) u85 85),Z2389,Z2389⟩,Z3192⟩,⟨⟨Z796,(R (R Z4834 u8 8) u72 72),Z796,Z796⟩,⟨(R u91 Z1592 91),Z6953,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2580 116),Z7481,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3753,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1033 116),Z5443,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1961 37),Z7109,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2810,Z7649,Z2810,Z2810⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4016 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1225 u8 8),(R (R Z6753 u10 10) u74 74),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2242 44),(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z711,(R (R Z4742 u8 8) u72 72),Z711,Z711⟩,⟨Z1501,(R (R Z6884 u10 10) u74 74),Z1501,Z1501⟩,⟨(R Z2430 u103 103),Z7356,(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u128 Z3240 128)⟩,⟨⟨Z826,(R (R (R Z4860 u8 8) u36 36) u72 72),Z826,Z826⟩,⟨(R u128 Z1645 128),Z6979,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u116 Z2630 116),Z7510,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3816,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1132,(R Z5708 u36 36),Z1132,Z1132⟩,⟨Z2054,Z7143,Z2054,Z2054⟩,⟨(R Z2855 u103 103),Z7700,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u91 Z555 91),Z4092,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1351,(R (R Z6780 u21 21) u85 85),Z1351,Z1351⟩,⟨(R u101 Z2316 101),(R (R Z7246 u10 10) u74 74),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R (R (R Z3074 u52 52) u59 59) u64 64)⟩,⟨⟨Z739,(R (R Z4766 u8 8) u72 72),Z739,Z739⟩,⟨Z1531,(R (R Z6905 u10 10) u74 74),Z1531,Z1531⟩,⟨(R u128 Z2464 128),(R (R Z7411 u21 21) u85 85),(R u128 Z2464 128),(R u128 Z2464 128)⟩,(R u128 Z3302 128)⟩,⟨⟨Z908,(R (R Z4887 u8 8) u72 72),Z908,Z908⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7024,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2688 116),Z7540,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3564⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,⟨Z1148,Z5799,Z1148,Z1148⟩,⟨(R u44 Z2119 44),(R (R Z7182 u10 10) u74 74),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2889,Z7782,Z2889,Z2889⟩⟩,⟨⟨Z618,Z4404,Z618,Z618⟩,⟨Z1394,(R (R Z6809 u21 21) u85 85),Z1394,Z1394⟩,⟨(R Z2353 u38 38),(R (R Z7281 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z770,(R (R Z4802 u8 8) u72 72),Z770,Z770⟩,⟨Z1552,Z6932,Z1552,Z1552⟩,⟨(R u121 Z2532 121),Z7435,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3351⟩,⟨⟨Z936,(R Z5012 u36 36),Z936,Z936⟩,⟨(R Z1788 u36 36),(R (R Z7050 u10 10) u74 74),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u37 Z2714 37),(R (R Z7576 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z971 91),Z5022,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1813 u103 103),Z7059,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 Z2740 101),(R (R Z7586 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z192 u72 72),Z3873,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1169 u21 21),(R (R Z6718 u21 21) u85 85),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2160,(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),Z2160,Z2160⟩,⟨(R u128 Z2894 128),Z7794,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z642,Z4460,Z642,Z642⟩,⟨(R u27 Z1400 27),(R (R Z6816 u21 21) u85 85),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,Z7296,Z2367,Z2367⟩,Z3166⟩,⟨⟨Z775,(R (R Z4809 u8 8) u72 72),Z775,Z775⟩,⟨(R u27 Z1565 27),Z6937,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2558,Z7448,Z2558,Z2558⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1016,Z5282,Z1016,Z1016⟩,⟨(R u37 Z1880 37),Z7093,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2786,(R (R Z7620 u21 21) u85 85),Z2786,Z2786⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z3988 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1202,Z6737,Z1202,Z1202⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7209 u10 10) u74 74),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2932 121)⟩,⟨⟨Z681,Z4688,Z681,Z681⟩,⟨(R (R Z1469 u21 21) u25 25),Z6846,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2404,(R (R Z7327 u21 21) u85 85),Z2404,Z2404⟩,(R u128 Z3198 128)⟩,⟨⟨(R Z803 u8 8),(R (R Z4842 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1609,(R (R Z6960 u21 21) u85 85),Z1609,Z1609⟩,⟨Z2586,(R (R Z7493 u21 21) u85 85),Z2586,Z2586⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1106,Z5474,Z1106,Z1106⟩,⟨(R u37 Z1972 37),Z7118,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2819,Z7658,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4026 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1240,(R (R Z6759 u10 10) u74 74),Z1240,Z1240⟩,⟨(R u37 Z2278 37),(R (R Z7230 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z720 u74 74),(R (R Z4748 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1508,Z6889,Z1508,Z1508⟩,⟨(R u44 Z2436 44),Z7374,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3251⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u128 Z1650 128),Z6992,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2676 116),Z7520,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,(R Z5754 u36 36),Z1137,Z1137⟩,⟨(R (R Z2062 u72 72) u103 103),Z7161,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,⟨Z2862,Z7739,Z2862,Z2862⟩⟩,⟨⟨(R u44 Z574 44),Z4256,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1358 u74 74) u89 89),Z6794,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2329,(R (R Z7254 u10 10) u74 74),Z2329,Z2329⟩,(R u57 Z3106 57)⟩,⟨⟨Z752,(R (R Z4781 u8 8) u72 72),Z752,Z752⟩,⟨Z1537,(R (R Z6911 u10 10) u74 74),Z1537,Z1537⟩,⟨(R u128 Z2475 128),(R (R Z7418 u21 21) u85 85),(R u128 Z2475 128),(R u128 Z2475 128)⟩,(R u128 Z3310 128)⟩,⟨⟨Z921,Z4904,Z921,Z921⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7037 u10 10) u74 74),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 Z2693 116),Z7555,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),Z5033,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1845,Z7071,Z1845,Z1845⟩,⟨Z2755,(R (R Z7592 u21 21) u85 85),Z2755,Z2755⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3877,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1182,Z6722,Z1182,Z1182⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z7193 u10 10) u74 74),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u116 Z2898 116),Z7835,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z648,Z4540,Z648,Z648⟩,⟨(R u27 Z1404 27),Z6824,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2377 u102 102),(R (R Z7307 u21 21) u85 85),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R Z3180 u64 64)⟩,⟨⟨Z780,(R (R (R Z4816 u8 8) u36 36) u72 72),Z780,Z780⟩,⟨(R u27 Z1572 27),Z6944,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2568 116),Z7456,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3743,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1025 116),(R Z5378 u36 36),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1898 101),(R (R Z7098 u21 21) u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2802 u102 102),Z7633,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4000 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1210,Z6745,Z1210,Z1210⟩,⟨(R u44 Z2227 44),(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2942 121)⟩,⟨⟨Z691,(R (R Z4733 u8 8) u72 72),Z691,Z691⟩,⟨Z1489,Z6857,Z1489,Z1489⟩,⟨Z2414,Z7334,Z2414,Z2414⟩,Z3202⟩,⟨⟨Z809,(R (R Z4850 u8 8) u72 72),Z809,Z809⟩,⟨(R Z1631 u64 64),(R (R Z6966 u21 21) u85 85),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R (R Z2616 u52 52) u59 59),(R (R Z7499 u21 21) u85 85),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3469⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨Z1110,(R Z5542 u36 36),Z1110,Z1110⟩,⟨Z2019,Z7131,Z2019,Z2019⟩,⟨Z2830,Z7676,Z2830,Z2830⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4035 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1251 u72 72),(R (R Z6766 u21 21) u85 85),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u37 Z2291 37),(R (R Z7236 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z724,(R (R Z4756 u8 8) u72 72),Z724,Z724⟩,⟨Z1514,Z6896,Z1514,Z1514⟩,⟨(R u44 Z2442 44),Z7389,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R u128 Z3293 128)⟩,⟨⟨Z883,(R (R Z4873 u8 8) u72 72),Z883,Z883⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6999,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2680 116),Z7528,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,(R Z5764 u36 36),Z1141,Z1141⟩,⟨(R u121 Z2096 121),(R (R Z7173 u10 10) u74 74),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7757,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z596,Z4324,Z596,Z596⟩,⟨(R u91 Z1379 91),Z6800,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2339,(R (R Z7262 u10 10) u74 74),Z2339,Z2339⟩,(R u57 Z3118 57)⟩,⟨⟨Z758,(R (R Z4788 u8 8) u72 72),Z758,Z758⟩,⟨Z1543,Z6917,Z1543,Z1543⟩,⟨(R Z2483 u108 108),Z7425,(R Z2483 u108 108),(R Z2483 u108 108)⟩,(R u128 Z3314 128)⟩,⟨⟨Z927,Z4945,Z927,Z927⟩,⟨(R Z1760 u102 102),(R (R Z7041 u10 10) u74 74),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2698 116),(R (R Z7567 u21 21) u85 85),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z995,Z5070,Z995,Z995⟩,⟨Z1851,Z7080,Z1851,Z1851⟩,⟨Z2768,(R (R Z7599 u21 21) u85 85),Z2768,Z2768⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1194,Z6728,Z1194,Z1194⟩,⟨(R u44 Z2172 44),(R (R Z7199 u10 10) u74 74),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z669,Z4596,Z669,Z669⟩,⟨(R u91 Z1424 91),Z6830,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,Z7315,Z2382,Z2382⟩,(R u128 Z3186 128)⟩,⟨⟨Z787,(R (R Z4826 u8 8) u72 72),Z787,Z787⟩,⟨(R u91 Z1586 91),Z6949,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2574,Z7476,Z2574,Z2574⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3749,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,Z5431,Z1029,Z1029⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z7104 u21 21) u85 85),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨Z2806,Z7644,Z2806,Z2806⟩⟩,⟨⟨Z326,(R (R (R Z4009 u8 8) u36 36) u72 72),Z326,Z326⟩,⟨Z1219,(R (R Z6750 u10 10) u74 74),Z1219,Z1219⟩,⟨(R u44 Z2235 44),(R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2948 57)⟩,⟨⟨Z705,(R (R Z4738 u8 8) u72 72),Z705,Z705⟩,⟨(R (R Z1498 u85 85) u89 89),Z6875,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2421,Z7343,Z2421,Z2421⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z822,(R (R Z4856 u8 8) u72 72),Z822,Z822⟩,⟨(R u128 Z1642 128),Z6973,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2623 116),Z7506,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3811,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R Z5610 u36 36),Z1114,Z1114⟩,⟨(R (R Z2035 u8 8) u38 38),Z7139,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2847,Z7691,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4044 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1330 u10 10) u25 25),Z6770,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u101 Z2310 101),(R (R Z7242 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z729,(R (R Z4761 u8 8) u72 72),Z729,Z729⟩,⟨Z1519,(R (R Z6902 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2450,Z7405,Z2450,Z2450⟩,(R u128 Z3298 128)⟩,⟨⟨Z898,(R (R Z4883 u8 8) u72 72),Z898,Z898⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7007,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2685 116),Z7534,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3858,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1145 u85 85),Z5789,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2109 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u116 Z2886 116),Z7771,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4360,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1388 91),(R (R Z6806 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R (R Z7270 u10 10) u74 74),Z2348,Z2348⟩,(R u121 Z3138 121)⟩,⟨⟨Z764,(R (R Z4796 u8 8) u72 72),Z764,Z764⟩,⟨Z1548,Z6923,Z1548,Z1548⟩,⟨(R u121 Z2523 121),Z7431,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3322⟩,⟨⟨Z933,(R Z4981 u36 36),Z933,Z933⟩,⟨Z1765,(R (R Z7045 u10 10) u74 74),Z1765,Z1765⟩,⟨(R u37 Z2706 37),(R (R Z7572 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1012 u52 52),(R Z5155 u36 36),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u116 Z1860 116),Z7086,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2778 u38 38),(R (R Z7606 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z3980 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1198 u85 85),Z6733,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2214,(R (R Z7204 u10 10) u74 74),Z2214,Z2214⟩,(R u57 Z2915 57)⟩,⟨⟨Z674,Z4636,Z674,Z674⟩,⟨(R u91 Z1428 91),Z6840,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,(R (R Z7322 u21 21) u85 85),Z2392,Z2392⟩,Z3193⟩,⟨⟨(R Z798 u8 8),(R (R Z4836 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1596 91),Z6954,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2581 116),(R (R Z7489 u21 21) u85 85),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3754,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1034 116),Z5452,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1962 37),Z7112,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2811,Z7650,Z2811,Z2811⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4020 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1227 u8 8),(R (R Z6754 u10 10) u74 74),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u57 Z2952 57)⟩,⟨⟨Z712,(R (R Z4743 u8 8) u72 72),Z712,Z712⟩,⟨Z1502,Z6885,Z1502,Z1502⟩,⟨(R Z2432 u103 103),Z7357,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1646,Z6980,Z1646,Z1646⟩,⟨Z2632,Z7512,Z2632,Z2632⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1133,(R Z5713 u36 36),Z1133,Z1133⟩,⟨(R (R Z2058 u102 102) u103 103),Z7149,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R Z2856 u103 103),Z7703,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u91 Z557 91),Z4096,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6782,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u101 Z2317 101),(R (R Z7248 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u128 (R u116 Z3089 116) 128)⟩,⟨⟨Z742,(R (R Z4768 u8 8) u72 72),Z742,Z742⟩,⟨Z1533,(R (R Z6906 u10 10) u74 74),Z1533,Z1533⟩,⟨Z2465,(R (R Z7412 u21 21) u85 85),Z2465,Z2465⟩,(R u128 Z3303 128)⟩,⟨⟨Z910,(R (R Z4894 u8 8) u72 72),Z910,Z910⟩,⟨Z1712,Z7025,Z1712,Z1712⟩,⟨(R u116 Z2689 116),Z7543,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3568⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3862,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1154,Z5820,Z1154,Z1154⟩,⟨Z2122,(R (R Z7183 u10 10) u74 74),Z2122,Z2122⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7784,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨Z621,Z4428,Z621,Z621⟩,⟨(R u27 Z1395 27),(R (R Z6810 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u38 38),(R (R Z7284 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨Z771,(R (R (R Z4803 u8 8) u36 36) u72 72),Z771,Z771⟩,⟨(R u27 Z1554 27),(R (R Z6933 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2537,Z7438,Z2537,Z2537⟩,Z3352⟩,⟨⟨(R u27 Z941 27),(R Z5014 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,(R (R Z7051 u10 10) u74 74),Z1791,Z1791⟩,⟨(R u101 Z2729 101),(R (R Z7578 u21 21) u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3637⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34931 ok34931)
