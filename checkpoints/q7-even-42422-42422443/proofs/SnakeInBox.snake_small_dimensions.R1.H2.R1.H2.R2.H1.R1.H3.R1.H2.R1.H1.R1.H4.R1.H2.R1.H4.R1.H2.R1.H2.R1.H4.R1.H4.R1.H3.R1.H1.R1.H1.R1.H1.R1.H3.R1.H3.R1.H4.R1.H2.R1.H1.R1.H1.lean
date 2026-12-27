import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s22533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900812294920142876) (lf 57349) (lf 57349)) (node (lf 1071961176664227982) (lf 8560136003903971360780) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14967070931) (lf 141304358985951)) (node (node (lf 11745353871) (lf 1035937876733116456) (lf 11745353871) (lf 11745353871)) (node (lf 33539064504365) (lf 8781541976481743814682) (lf 33539064504365) (lf 33539064504365)) (lf 141302345474257) (lf 3440941)) (node (node (lf 8043618171440365453450) (lf 136351522422836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559217) (lf 127555966140476) (lf 12953559217) (lf 12953559217)) (lf 16040960235) (lf 3449251)) (node (node (lf 15369412777) (lf 76974940848136) (lf 15369412777) (lf 15369412777)) (lf 7449731143) (lf 16980549813) (lf 1135014321366990912))) (node (node (node (lf 873787397950750854) (lf 6862999529118679597084) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1482805) (lf 8707800028486463782924) (lf 1482805) (lf 1482805)) (lf 139103053717661) (lf 70927023808609)) (node (node (lf 1728659) (lf 98967589650476) (lf 1728659) (lf 1728659)) (node (lf 95509714830349899516968988) (lf 140749300564016) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1603345245998456930) (lf 3277117)) (node (node (lf 1810589) (lf 123158187999296) (lf 1810589) (lf 1810589)) (node (lf 127007083520135) (lf 140751448047696) (lf 127007083520135) (lf 127007083520135)) (lf 139104127590573) (lf 954870333587488792)) (node (node (lf 15503515783) (lf 130851011411976) (lf 15503515783) (lf 15503515783)) (lf 184724396580942) (lf 8523849851) (lf 1117009268907638868))) (node (node (node (lf 13355835527) (lf 1117002669220626460) (lf 13355835527) (lf 13355835527)) (node (lf 104465954029718) (lf 8117414147233648443406) (lf 104465954029718) (lf 104465954029718)) (lf 105785658228184424395685918) (lf 141304224555201)) (node (node (lf 116560313417874) (lf 117659287601196) (lf 116560313417874) (lf 116560313417874)) (node (lf 9298023808194401632412) (lf 2097280) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 131407277777095) (lf 3244369)) (node (node (lf 14966579355) (lf 1144031966519083094) (lf 14966579355) (lf 14966579355)) (node (lf 876623) (lf 8191345269503022563398) (lf 876623) (lf 876623)) (lf 140203773485231) (lf 10603749406)) (node (node (lf 15637749897) (lf 8781541966586139164680) (lf 15637749897) (lf 15637749897)) (lf 14832804051) (lf 70926889492541) (lf 15301959780))) (node (node (node (lf 900812294652502150) (lf 7895981169550786134046) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16711622825) (lf 127553684439066) (lf 16711622825) (lf 16711622825)) (lf 6510338141) (lf 3260685)) (node (node (lf 1253527) (lf 13423198254) (lf 1253527) (lf 1253527)) (node (lf 17114325179) (lf 140753058660456) (lf 17114325179) (lf 17114325179)) (lf 136904835916005) (lf 3408231)) (node (node (lf 1843357) (lf 9150593983432754987092) (lf 1843357) (lf 1843357)) (node (lf 1925339) (lf 8560289170271767347292) (lf 1925339) (lf 1925339)) (lf 2056403) (lf 12080734260)) (node (node (lf 1433647) (lf 9445426597056309575692) (lf 1433647) (lf 1433647)) (lf 5839167513) (lf 141304224522429) (lf 7822194189957278826520)))) (node (node (node (node (lf 155655) (lf 6862963500321660567580) (lf 155655) (lf 155655)) (node (lf 35737416622121) (lf 127552744914956) (lf 35737416622121) (lf 35737416622121)) (lf 16846119067) (lf 140204578824415)) (node (node (lf 1450127) (lf 9298167911833444024360) (lf 1450127) (lf 1450127)) (node (lf 68723570860077) (lf 8781587012478017601562) (lf 68723570860077) (lf 68723570860077)) (lf 1153045214564942032) (lf 3211569)) (node (node (lf 51129237069837) (lf 9298023806540972556346) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248559289) (lf 8560181066288524214332) (lf 17248559289) (lf 17248559289)) (lf 16846282987) (lf 3219847)) (node (node (lf 125356406538402) (lf 7674476113383164837896) (lf 125356406538402) (lf 125356406538402)) (lf 7449731087) (lf 9298276040562678857908) (lf 123158725222496))) (node (node (node (lf 1543577607) (lf 9150395794262824747036) (lf 1543577607) (lf 1543577607)) (node (lf 12685090997) (lf 8560280119092047478796) (lf 12685090997) (lf 12685090997)) (lf 9298167940976811278492) (lf 70926889590849)) (node (node (lf 12147957907) (lf 102266124582956) (lf 12147957907) (lf 12147957907)) (node (lf 139100906021037) (lf 120958896275516) (lf 139100906021037) (lf 139100906021037)) (lf 15906676963) (lf 3408193)) (node (node (lf 12684861581) (lf 125357211287616) (lf 12684861581) (lf 12684861581)) (node (lf 8486430125394151096454) (lf 140752253354076) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1135037413930598572) (lf 1035911486507892760)) (node (node (lf 57728186064937) (lf 7305757404690416893960) (lf 57728186064937) (lf 57728186064937)) (lf 184724396580942) (lf 17114833147) (lf 1035945575126450262))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (node (lf 4362543145) (lf 127552879132686) (lf 4362543145) (lf 4362543145)) (lf 140202833862815) (lf 1157564758855778496)) (node (node (lf 10268893331) (lf 9298167914032467279916) (lf 10268893331) (lf 10268893331)) (node (lf 4362592315) (lf 127556637229126) (lf 4362592315) (lf 4362592315)) (lf 127008828350631) (lf 3195229)) (node (node (lf 14966579343) (lf 1144037464077221984) (lf 14966579343) (lf 14966579343)) (node (lf 12175328519692063621130) (lf 9445732873716808532038) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1144045712696983758) (lf 954855489308098600)) (node (node (lf 33538393350157) (lf 8707800026287440527368) (lf 33538393350157) (lf 33538393350157)) (lf 6376054855) (lf 114852675792889672658288700) (lf 1117019164512288870))) (node (node (node (lf 1155211) (lf 13423067166) (lf 1155211) (lf 1155211)) (node (lf 11585104751533025091610) (lf 103364428267546) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8657838175) (lf 3211535)) (node (node (lf 1515673) (lf 7084387492795500675124) (lf 1515673) (lf 1515673)) (node (lf 9371810785588751483038) (lf 114361021104176) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136904835915945) (lf 3260781)) (node (node (lf 1843393) (lf 138553498501216) (lf 1843393) (lf 1843393)) (lf 14832771277) (lf 8121131109) (lf 1008908580441292858)) (node (node (lf 61027123585039) (lf 108861046964236) (lf 61027123585039) (lf 61027123585039)) (lf 8120967253) (lf 139104127525053) (lf 1008916277895102488)))) (node (node (node (node (lf 1335431) (lf 94568469331996) (lf 1335431) (lf 1335431)) (node (lf 1369129474381430824) (lf 7674737324360576057356) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 12839492374438441861204) (lf 1153061709118554302)) (node (node (lf 1712269) (lf 136350717116456) (lf 1712269) (lf 1712269)) (node (lf 68723839311925) (lf 8781641055673546145818) (lf 68723839311925) (lf 68723839311925)) (lf 15504007331) (lf 3522869)) (node (node (lf 10537361549) (lf 9298167921729048674362) (lf 10537361549) (lf 10537361549)) (node (lf 1630403) (lf 120959567364166) (lf 1630403) (lf 1630403)) (lf 68726792429613) (lf 3383707)) (node (node (lf 3154452519) (lf 84671522357256) (lf 3154452519) (lf 3154452519)) (lf 14966972615) (lf 136905641238713) (lf 138551888470140))) (node (node (node (lf 2617368583) (lf 102265050841116) (lf 2617368583) (lf 2617368583)) (node (lf 516153) (lf 1163278) (lf 516153) (lf 516153)) (lf 69825498701911) (lf 14167680481138641207360)) (node (node (lf 14295670931) (lf 105564659515436) (lf 14295670931) (lf 14295670931)) (node (lf 139101174472877) (lf 140750105870396) (lf 139101174472877) (lf 139101174472877)) (lf 16443613413) (lf 3211591)) (node (node (lf 1302559) (lf 9298276011418640646208) (lf 1302559) (lf 1302559)) (node (lf 128107132035209) (lf 140752387571806) (lf 128107132035209) (lf 128107132035209)) (lf 1135037413527748780) (lf 1116976279800709144)) (node (node (lf 11879653543) (lf 122054918258696) (lf 11879653543) (lf 11879653543)) (lf 14430150867) (lf 17114816747) (lf 1035951072684589152))) (node (node (node (lf 1188972293469052934) (lf 125354795368476) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 8120639529) (lf 8117459183229922230286) (lf 8120639529) (lf 8120639529)) (lf 140202699579551) (lf 3383707)) (node (node (lf 10671546515) (lf 139649520484396) (lf 10671546515) (lf 10671546515)) (node (lf 4228341791) (lf 122059750096976) (lf 4228341791) (lf 4228341791)) (lf 1044962122311188646) (lf 3277151)) (node (node (lf 1302685) (lf 15436677222) (lf 1302685) (lf 1302685)) (node (lf 1925325) (lf 8781641085360360095824) (lf 1925325) (lf 1925325)) (lf 1144045712428351662) (lf 1116985075893731368)) (node (node (lf 1351139265865973805) (lf 78074720927756) (lf 1351139265865973805) (lf 1351139265865973805)) (lf 122609976533143) (lf 139105067180253) (lf 16913031292))) (node (node (node (lf 1206988890263601156) (lf 8264925063722461151272) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1126004373065261210) (lf 120956614574106) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 70925010313297) (lf 3490073)) (node (node (lf 32437673631771) (lf 9297996781644673400884) (lf 32437673631771) (lf 32437673631771)) (node (lf 70922862567473) (lf 129754184122416) (lf 70922862567473) (lf 70922862567473)) (lf 128108474212521) (lf 3211631)) (node (node (lf 11611218083) (lf 9372081019704308629600) (lf 11611218083) (lf 11611218083)) (lf 15906480269) (lf 7852564565) (lf 1144021520219095098)) (node (node (lf 131404458762415) (lf 129751768203276) (lf 131404458762415) (lf 131404458762415)) (lf 1794139) (lf 9445872513899808129212) (lf 7896161310237346398232)))) (node (node (node (node (lf 1597579) (lf 900815593455075356) (lf 1597579) (lf 1597579)) (node (lf 12953460911) (lf 8781541968785162420236) (lf 12953460911) (lf 12953460911)) (lf 139103322218715) (lf 2105473)) (node (node (lf 1712305) (lf 6862999537914772619308) (lf 1712305) (lf 1712305)) (node (lf 33538661785629) (lf 108863462883376) (lf 33538661785629) (lf 33538661785629)) (lf 64328745951333) (lf 3506487)) (node (node (lf 12684861595) (lf 13423345728) (lf 12684861595) (lf 12684861595)) (node (lf 12027664488512300269574) (lf 130855172161606) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 139104127639781) (lf 702645114081869848)) (node (node (lf 11745419427) (lf 1114120) (lf 11745419427) (lf 11745419427)) (lf 14966972559) (lf 140754200461496) (lf 1008922874092453972))) (node (node (node (lf 11208302727) (lf 9298023790048298139676) (lf 11208302727) (lf 11208302727)) (node (lf 1515671) (lf 96766553096206) (lf 1515671) (lf 1515671)) (lf 69825364418591) (lf 141304358969569)) (node (node (lf 14295670941) (lf 13423181868) (lf 14295670941) (lf 14295670941)) (node (lf 139100905906333) (lf 1818718) (lf 139100905906333) (lf 139100905906333)) (lf 61029942616135) (lf 3162443)) (node (node (lf 10551960982613777367054) (lf 14228717652) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 127556839325832) (lf 140753327095916) (lf 127556839325832) (lf 127556839325832)) (lf 13503516619794991923246) (lf 1008892087766876188)) (node (node (lf 11879653513) (lf 140746616209416) (lf 11879653513) (lf 11879653513)) (lf 14430134419) (lf 16846119099) (lf 1117015862219309152))) (node (node (node (lf 92919001325703) (lf 139648446742556) (lf 92919001325703) (lf 92919001325703)) (node (lf 12953526441) (lf 9445624756539425865742) (lf 12953526441) (lf 12953526441)) (lf 9371954918371161129118) (lf 3326217)) (node (node (lf 14429642887) (lf 6862999539014284247086) (lf 14429642887) (lf 14429642887)) (node (lf 12953575599) (lf 140751448047696) (lf 12953575599) (lf 12953575599)) (lf 66527500755045) (lf 3391845)) (node (node (lf 1843359) (lf 17047289982) (lf 1843359) (lf 1843359)) (node (lf 1925327) (lf 8781650092559614853200) (lf 1925327) (lf 1925327)) (lf 2056437) (lf 1116987274916986924)) (node (node (lf 12684992653) (lf 84671790792716) (lf 12684992653) (lf 12684992653)) (lf 122060220711062) (lf 141304224719069) (lf 1144050657881211000))) (node (node (node (lf 9961593097067773902854) (lf 105564391079976) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 35738222026805) (lf 130852219371546) (lf 35738222026805) (lf 35738222026805)) (lf 15101321437) (lf 3490079)) (node (node (lf 85232590957989897410068490) (lf 13423247412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575613) (lf 8191291214212866113584) (lf 12953575613) (lf 12953575613)) (lf 1117020815994978472) (lf 3482023)) (node (node (lf 15369347235) (lf 138555109113976) (lf 15369347235) (lf 15369347235)) (lf 6376005711) (lf 16712114389) (lf 12886040640)) (node (node (lf 1071961176731410598) (lf 8117360102938608271372) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14967087323) (lf 70927023726687) (lf 9150548914451132366872))))) (node (node (node (node (node (lf 155653) (lf 8264898035527627112476) (lf 155653) (lf 155653)) (node (lf 1450033) (lf 108861046964236) (lf 1450033) (lf 1450033)) (lf 16846151899) (lf 141304358887647)) (node (node (lf 7600842271574514024582) (lf 13423149096) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33539064504349) (lf 8117504225823265783834) (lf 33539064504349) (lf 33539064504349)) (lf 15101305041) (lf 3440943)) (node (node (lf 8043618172539877081226) (lf 138550545711156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197728433) (lf 129754989428796) (lf 141300197728433) (lf 141300197728433)) (lf 15906726115) (lf 3473785)) (node (node (lf 15369412781) (lf 6936606350433440595976) (lf 15369412781) (lf 15369412781)) (lf 5302181903) (lf 16443547861) (lf 1144021520621748288))) (node (node (node (lf 872488965) (lf 7084360458003596869660) (lf 872488965) (lf 872488965)) (node (lf 1387172460931514421) (lf 8781587004781436207116) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 9298167940976811344076) (lf 70927023808577)) (node (node (lf 10403111059) (lf 9297969755648862617644) (lf 10403111059) (lf 10403111059)) (node (lf 106115557187765) (lf 1540156) (lf 106115557187765) (lf 106115557187765)) (lf 1603345246266916965) (lf 3309885)) (node (node (lf 12684861581) (lf 9150593972437638709312) (lf 12684861581) (lf 12684861581)) (node (lf 127008023044231) (lf 122060555403356) (lf 127008023044231) (lf 127008023044231)) (lf 130307497500845) (lf 963877532842246168)) (node (node (lf 8486285992611741450374) (lf 140746616209416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 184724396580942) (lf 8389615675) (lf 1135023667417153620))) (node (node (node (lf 13355901063) (lf 1135017067730141212) (lf 13355901063) (lf 13355901063)) (node (lf 1515577) (lf 108861181181966) (lf 1515577) (lf 1515577)) (lf 140202833862875) (lf 1157564759124410592)) (node (node (lf 116560313417880) (lf 9371909854331165917228) (lf 116560313417880) (lf 116560313417880)) (node (lf 9298010295745849426076) (lf 114362497499206) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 131407277777063) (lf 3260753)) (node (node (lf 10671546511) (lf 15034024032) (lf 10671546511) (lf 10671546511)) (node (lf 647179) (lf 8560280150977884684358) (lf 647179) (lf 647179)) (lf 140203773452495) (lf 13087522846)) (node (node (lf 128105521160329) (lf 9445624753240890982408) (lf 128105521160329) (lf 128105521160329)) (lf 16443482325) (lf 70926889361469) (lf 15302418532))) (node (node (node (lf 106507) (lf 8264916051025648255006) (lf 106507) (lf 106507)) (node (lf 16711622809) (lf 129752707727386) (lf 16711622809) (lf 16711622809)) (lf 53332690051153) (lf 3293453)) (node (node (lf 10268893321) (lf 1144024268192858158) (lf 10268893321) (lf 10268893321)) (node (lf 12819226783) (lf 130857722298476) (lf 12819226783) (lf 12819226783)) (lf 128108608659657) (lf 3539307)) (node (node (lf 1581209) (lf 9150593984532266614870) (lf 1581209) (lf 1581209)) (node (lf 1794187) (lf 9445732885811436437596) (lf 1794187) (lf 1794187)) (lf 1859795) (lf 13087703092)) (node (node (lf 26941189316623) (lf 96766418878476) (lf 26941189316623) (lf 26941189316623)) (lf 8120967255) (lf 139104664527069) (lf 8264916047727113371672)))) (node (node (node (node (lf 548871) (lf 7084324429206577840156) (lf 548871) (lf 548871)) (node (lf 35737416605737) (lf 129751768203276) (lf 35737416605737) (lf 35737416605737)) (lf 9224371956933029675162) (lf 140204578824383)) (node (node (lf 1712271) (lf 9371954888128416448552) (lf 1712271) (lf 1712271)) (node (lf 68723570860061) (lf 9445669799132769419290) (lf 68723570860061) (lf 68723570860061)) (lf 6913040483) (lf 3309873)) (node (node (lf 51131384569883) (lf 13423296570) (lf 51131384569883) (lf 51131384569883)) (node (lf 17248559281) (lf 8707755018878469062716) (lf 17248559281) (lf 17248559281)) (lf 1126030764565946594) (lf 3416479)) (node (node (lf 125356406571170) (lf 8117197971152999383048) (lf 125356406571170) (lf 125356406571170)) (lf 14027448519) (lf 8658034793) (lf 1638539))) (node (node (node (lf 2617319431) (lf 9297969746852769595420) (lf 2617319431) (lf 2617319431)) (node (lf 1515701) (lf 9445723834631716569100) (lf 1515701) (lf 1515701)) (lf 9298154428528259072156) (lf 70926889394241)) (node (node (lf 14295441555) (lf 9297996777246626889772) (lf 14295441555) (lf 14295441555)) (node (lf 106115557138605) (lf 122058407919676) (lf 106115557138605) (lf 106115557138605)) (lf 134706081112293) (lf 3522881)) (node (node (lf 14832345229) (lf 136352327729216) (lf 14832345229) (lf 14832345229)) (node (lf 8486466157489704943750) (lf 127558247841886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1067481769849749676) (lf 1035935126880305176)) (node (node (lf 57727649128457) (lf 8117414143935113560072) (lf 57727649128457) (lf 57727649128457)) (lf 22549364817) (lf 16980599019) (lf 14362894422))) (node (node (node (lf 9740061028098481635332) (lf 9150593952646429409308) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362543129) (lf 129751902421006) (lf 4362543129) (lf 4362543129)) (lf 140202699612375) (lf 1157563659344150720)) (node (node (lf 10671562903) (lf 9371954890327439704108) (lf 10671562903) (lf 10671562903)) (node (lf 4362592303) (lf 129755660517446) (lf 4362592303) (lf 4362592303)) (lf 131407143297191) (lf 3277149)) (node (node (lf 14966841503) (lf 1035953272043389028) (lf 14966841503) (lf 14966841503)) (node (lf 1695949) (lf 9445777909713082318918) (lf 1695949) (lf 1695949)) (lf 1144045712696983726) (lf 1008898684836642856)) (node (node (lf 59927477755949) (lf 8781587002582412951560) (lf 59927477755949) (lf 59927477755949)) (lf 122609976631495) (lf 141304224768237) (lf 16644137080))) (node (node (node (lf 1171595) (lf 1144024267119116318) (lf 1171595) (lf 1171595)) (node (lf 105016045559963) (lf 7305757414586021543962) (lf 105016045559963) (lf 105016045559963)) (lf 70925010329681) (lf 3244303)) (node (node (lf 12416393353) (lf 900822192135553076) (lf 12416393353) (lf 12416393353)) (node (lf 1581121) (lf 120958090969136) (lf 1581121) (lf 1581121)) (lf 128108608430249) (lf 3309933)) (node (node (lf 1008911880251736216) (lf 139653010145376) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 15906513101) (lf 8121131093) (lf 13087752250)) (node (node (lf 11142328850567662002214) (lf 114358605185036) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 6510256153) (lf 9445872513900345131228) (lf 13423018008)))) (node (node (node (node (lf 1597575) (lf 9150359765465805717532) (lf 1597575) (lf 1597575)) (node (lf 1369129474381414440) (lf 8117459182130410602508) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 12839366271999406669852) (lf 1153061709118423230)) (node (node (lf 14027202701) (lf 9298275998224501112872) (lf 14027202701) (lf 14027202701)) (node (lf 35738221912093) (lf 9445723842328297963546) (lf 35738221912093) (lf 35738221912093)) (lf 15772442787) (lf 3359031)) (node (node (lf 12684861595) (lf 136351925076026) (lf 12684861595) (lf 12684861595)) (node (lf 1728707) (lf 122059079008326) (lf 1728707) (lf 1728707)) (lf 1639370194860933164) (lf 3441023)) (node (node (lf 6912548903) (lf 84671522357256) (lf 6912548903) (lf 6912548903)) (lf 16040714439) (lf 141303956185273) (lf 139651399639166))) (node (node (node (lf 4764852231) (lf 9297996768450533867548) (lf 4764852231) (lf 4764852231)) (node (lf 1396149973103722518) (lf 108861181181966) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 53332690001951) (lf 141304359002361)) (node (node (lf 12147990681) (lf 9150449846254446313516) (lf 12147990681) (lf 12147990681)) (node (lf 103915996946589) (lf 1622086) (lf 103915996946589) (lf 103915996946589)) (lf 1099008067021611234) (lf 3227975)) (node (node (lf 34636696870927) (lf 9372062987713613070400) (lf 34636696870927) (lf 34636696870927)) (node (lf 127557309112518) (lf 129757942218856) (lf 127557309112518) (lf 127557309112518)) (lf 1957999) (lf 1116999920173121560)) (node (node (lf 11342766217) (lf 127552476479496) (lf 11342766217) (lf 11342766217)) (lf 14698586323) (lf 17114816731) (lf 15033524320))) (node (node (node (lf 1188972293469052932) (lf 126454307012636) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12953526453) (lf 8191246159524894654478) (lf 12953526453) (lf 12953526453)) (lf 9371954918371161194702) (lf 3178761)) (node (node (lf 14429642899) (lf 9298276000423524368428) (lf 14429642899) (lf 14429642899)) (node (lf 4228243487) (lf 127557308317776) (lf 4228243487) (lf 4228243487)) (lf 1071984270166769830) (lf 3318163)) (node (node (lf 1302681) (lf 1117019164847833190) (lf 1302681) (lf 1302681)) (node (lf 1679499) (lf 9445723872015111913552) (lf 1679499) (lf 1679499)) (lf 9372022478413690945710) (lf 1008900883859898412)) (node (node (lf 12685025453) (lf 7305550241306580729868) (lf 12685025453) (lf 12685025453)) (lf 122060220809414) (lf 139105067180221) (lf 17046790270))) (node (node (node (lf 1206988891270258698) (lf 6862999535715749363752) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 137451571470490) (lf 122056126218266) (lf 137451571470490) (lf 137451571470490)) (lf 8657838161) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 8265006135112823734324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11806492703664705601592) (lf 130853695766576) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 136904835670185) (lf 3285391)) (node (node (lf 12148088995) (lf 126459138850916) (lf 12148088995) (lf 12148088995)) (lf 1062970472298815628) (lf 7852564533) (lf 963877535526600768)) (node (node (lf 131403384938639) (lf 140746884644876) (lf 131403384938639) (lf 131403384938639)) (lf 6376104027) (lf 9335178535360133824700) (lf 8265096191712208519192)))) (node (node (node (node (lf 1335443) (lf 8264925057125391384604) (lf 1335443) (lf 1335443)) (node (lf 106114751766697) (lf 9445624755439914237964) (lf 106114751766697) (lf 106114751766697)) (lf 139103322218709) (lf 70927023841401)) (node (node (lf 936845489046913160) (lf 7084360466799689891884) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 68723570810925) (lf 114361021104176) (lf 68723570810925) (lf 68723570810925)) (lf 13134604257418583777378) (lf 3522871)) (node (node (lf 14832345243) (lf 1117002671636545600) (lf 14832345243) (lf 14832345243)) (node (lf 12027736546106338197510) (lf 140750776959046) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 130307900350637) (lf 774702708119928856)) (node (node (lf 15503515811) (lf 108860778528776) (lf 15503515811) (lf 15503515811)) (lf 16040714383) (lf 136905574121656) (lf 1008922877850550356))) (node (node (node (lf 13355786375) (lf 954873082634993692) (lf 13355786375) (lf 13355786375)) (node (lf 1564839) (lf 8191147080333092323342) (lf 1564839) (lf 1564839)) (lf 105785658228184424664186958) (lf 141304358969537)) (node (node (lf 98966516727954) (lf 8265096202707324796972) (lf 98966516727954) (lf 98966516727954)) (node (lf 7084401006900703232156) (lf 1900648) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13208364209916567371814) (lf 3195211)) (node (node (lf 10671579287) (lf 1144030867007455316) (lf 10671579287) (lf 10671579287)) (node (lf 1044949476249747592) (lf 140753461313646) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13503584176538449985582) (lf 10470121500)) (node (node (lf 15637815465) (lf 8117459179931387346952) (lf 15637815465) (lf 15637815465)) (lf 14698569875) (lf 9372081034554964132026) (lf 1117015865977405536))) (node (node (node (lf 11342651529) (lf 9298275991627431346204) (lf 11342651529) (lf 11342651529)) (node (lf 12953526425) (lf 8707854072781503954958) (lf 12953526425) (lf 12953526425)) (lf 9371954918370892693662) (lf 3178765)) (node (node (lf 7895918115861830975622) (lf 9297969756748374245422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114341567) (lf 127558113624156) (lf 17114341567) (lf 17114341567)) (lf 57731273498665) (lf 3457381)) (node (node (lf 1286297) (lf 1144050658216755320) (lf 1286297) (lf 1286297)) (node (lf 1695883) (lf 9445732879214366670928) (lf 1695883) (lf 1695883)) (lf 2007267) (lf 11678081070)) (node (node (lf 15906349229) (lf 7674539165976971395084) (lf 15906349229) (lf 15906349229)) (lf 999917328870719638) (lf 141304224719037) (lf 1144052856904466556))) (node (node (node (lf 9961593105863866925062) (lf 9150449844055423057960) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 35738222026797) (lf 140747824168986) (lf 35738222026797) (lf 35738222026797)) (lf 141302345490641) (lf 3375401)) (node (node (lf 6862900449933387776138) (lf 1135017069340753972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575601) (lf 8191345257408394657840) (lf 12953575601) (lf 12953575601)) (lf 1925227) (lf 3252619)) (node (node (lf 15369412771) (lf 139654620758136) (lf 15369412771) (lf 15369412771)) (lf 7449747535) (lf 16712114357) (lf 12885450816)) (node (node (lf 1071953480082833550) (lf 103363488743436) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 14832853203) (lf 14093889002893577404478) (lf 123155503644696))))) (node (node (node (node (node (lf 548869) (lf 92369446043676) (lf 548869) (lf 548869)) (node (lf 26941189365801) (lf 120955675049996) (lf 26941189365801) (lf 26941189365801)) (lf 14967070875) (lf 141304358887615)) (node (node (lf 1171597) (lf 1117002670025932840) (lf 1171597) (lf 1171597)) (node (lf 68723570860085) (lf 8191291202118238208026) (lf 68723570860085) (lf 68723570860085)) (lf 17248821469) (lf 3457327)) (node (node (lf 1286173) (lf 8265006138411358617658) (lf 1286173) (lf 1286173)) (node (lf 17248559293) (lf 130854501072956) (lf 17248559293) (lf 17248559293)) (lf 16846266603) (lf 3539321)) (node (node (lf 98967590600866) (lf 76974940848136) (lf 98967590600866) (lf 98967590600866)) (lf 7449862223) (lf 16443547829) (lf 116561655455828))) (node (node (node (lf 1105927) (lf 900818891990007836) (lf 1105927) (lf 1105927)) (node (lf 169332575764533) (lf 9445669791436188024844) (lf 169332575764533) (lf 169332575764533)) (lf 8265136760400524181660) (lf 70927023611969)) (node (node (lf 14161207443) (lf 7084387488397454164012) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472891) (lf 108864268189756) (lf 139101174472891) (lf 139101174472891)) (lf 130307766132963) (lf 3350935)) (node (node (lf 14832345229) (lf 9298167925027583557696) (lf 14832345229) (lf 14832345229)) (node (lf 8486466157489772093634) (lf 127558113624156) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 139104127393965) (lf 1008889888743620632)) (node (node (lf 1384489) (lf 96766150443016) (lf 1384489) (lf 1384489)) (lf 22549241934) (lf 8523833435) (lf 1008923973604081750))) (node (node (node (lf 13356032135) (lf 1144024266984898588) (lf 13356032135) (lf 13356032135)) (node (lf 4362543157) (lf 120955809267726) (lf 4362543157) (lf 4362543157)) (lf 123710025195679) (lf 1157564759124410560)) (node (node (lf 2080579607) (lf 123156845821996) (lf 2080579607) (lf 2080579607)) (node (lf 9298023808193998979228) (lf 120959567364166) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 128108608413863) (lf 3293521)) (node (node (lf 14966579351) (lf 1117015866312949856) (lf 14966579351) (lf 14966579351)) (node (lf 876611) (lf 8707854103567829532742) (lf 876611) (lf 876611)) (lf 140203773452463) (lf 1116999920575774750)) (node (node (lf 8560118009301034123400) (lf 8117504215927661133832) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 134155184283858) (lf 68726792364093) (lf 1117018065000661092))) (node (node (node (lf 122891) (lf 94568603549726) (lf 122891) (lf 122891)) (node (lf 9150449853405299277976) (lf 96767358402586) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 70925010329693) (lf 3326221)) (node (node (lf 10268893321) (lf 123156980039726) (lf 10268893321) (lf 10268893321)) (node (lf 17114325167) (lf 103365904662576) (lf 17114325167) (lf 17114325167)) (lf 128108608659625) (lf 3178861)) (node (node (lf 1843353) (lf 126458870415456) (lf 1843353) (lf 1843353)) (node (lf 1925259) (lf 8781713149551467921500) (lf 1925259) (lf 1925259)) (lf 137455329886418) (lf 1116999922052169780)) (node (node (lf 61026184060943) (lf 103363488743436) (lf 61026184060943) (lf 61026184060943)) (lf 6510272537) (lf 139104664527037) (lf 9150359763266782461976)))) (node (node (node (node (lf 1138823) (lf 900814493943431196) (lf 1138823) (lf 1138823)) (node (lf 1369121227842879528) (lf 130851279847436) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1810525) (lf 140203773386943)) (node (node (lf 1155209) (lf 125355600674856) (lf 1155209) (lf 1155209)) (node (lf 35738221977645) (lf 8191345245313766752282) (lf 35738221977645) (lf 35738221977645)) (lf 15504023779) (lf 3326257)) (node (node (lf 51131384569869) (lf 1135017069743407162) (lf 51131384569869) (lf 51131384569869)) (node (lf 9445602264933595545776) (lf 8781641074365243818044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1941613) (lf 3539325)) (node (node (lf 125356406571176) (lf 78074452492296) (lf 125356406571176) (lf 125356406571176)) (lf 14966989007) (lf 13872528070710125199416) (lf 1638595))) (node (node (node (lf 4764803079) (lf 7084387479601361141788) (lf 4764803079) (lf 4764803079)) (node (lf 1548469) (lf 84671925010446) (lf 1548469) (lf 1548469)) (lf 9298167940976408625308) (lf 70926620958785)) (node (node (lf 12147990675) (lf 900825490133614636) (lf 12147990675) (lf 12147990675)) (node (lf 139101174472885) (lf 127555966140476) (lf 139101174472885) (lf 139101174472885)) (lf 15906709733) (lf 3547567)) (node (node (lf 14832607389) (lf 138551351017536) (lf 14832607389) (lf 14832607389)) (node (lf 128107132035271) (lf 129757271130206) (lf 128107132035271) (lf 128107132035271)) (lf 1135037413930401964) (lf 10201096216)) (node (node (lf 10920940896786848227366) (lf 108860778528776) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 15101206729) (lf 16980599003) (lf 1117010368419266646))) (node (node (node (lf 1188963496369373188) (lf 9298167905236374257692) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8120705081) (lf 130851414065166) (lf 8120705081) (lf 8120705081)) (lf 122610245099679) (lf 3514795)) (node (node (lf 10268893319) (lf 136350985551916) (lf 10268893319) (lf 10268893319)) (node (lf 4362592287) (lf 140750776959046) (lf 4362592287) (lf 4362592287)) (lf 1071984270166999238) (lf 3342685)) (node (node (lf 122608365592719) (lf 15302459492) (lf 122608365592719) (lf 122608365592719)) (node (lf 1679555) (lf 8191345275000580702288) (lf 1679555) (lf 1679555)) (lf 1076488969238724782) (lf 11275427880)) (node (node (lf 59926672416781) (lf 9445669789237164769288) (lf 59926672416781) (lf 59926672416781)) (lf 122609976631447) (lf 141304224768221) (lf 16644595832))) (node (node (node (lf 1269899) (lf 123155906297886) (lf 1269899) (lf 1269899)) (node (lf 104466222637210) (lf 8781496940485470027802) (lf 104466222637210) (lf 104466222637210)) (lf 6510321745) (lf 3293455)) (node (node (lf 12416393353) (lf 8264979113515059462196) (lf 12416393353) (lf 12416393353)) (node (lf 35738356260913) (lf 122057602613296) (lf 35738356260913) (lf 35738356260913)) (lf 136904835899593) (lf 3342701)) (node (node (lf 1368227) (lf 9298276029010826690656) (lf 1368227) (lf 1368227)) (lf 15906611405) (lf 8121131061) (lf 1116999922454822970)) (node (node (lf 11142328850567594819598) (lf 120955675049996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 8120868889) (lf 9445872513900345131196) (lf 1117002668952191000)))) (node (node (node (node (lf 1204363) (lf 9297933718055750565916) (lf 1204363) (lf 1204363)) (node (lf 106114751783081) (lf 8191246158425383026700) (lf 106114751783081) (lf 106114751783081)) (lf 12839492374438441861148) (lf 1153061708313116862)) (node (node (lf 1450121) (lf 9372080988917983051816) (lf 1450121) (lf 1450121)) (node (lf 68723839311917) (lf 103365904662576) (lf 68723839311917) (lf 68723839311917)) (lf 8634112179769926238370) (lf 3424567)) (node (node (lf 14832345243) (lf 138550948364346) (lf 14832345243) (lf 14832345243)) (node (lf 1859779) (lf 127556637229126) (lf 1859779) (lf 1859779)) (lf 1639378441399517228) (lf 3277185)) (node (node (lf 11745435815) (lf 8117261021547782684680) (lf 11745435815) (lf 11745435815)) (lf 13893165199) (lf 140754200461544) (lf 139651400097918))) (node (node (node (lf 9597689991) (lf 900825489059872796) (lf 9597689991) (lf 9597689991)) (node (lf 1564857) (lf 114358739402766) (lf 1564857) (lf 1564857)) (lf 69825498701855) (lf 141304359002337)) (node (node (lf 14295474329) (lf 9298023798844391161900) (lf 14295474329) (lf 14295474329)) (node (lf 139100905971885) (lf 1704016) (lf 139100905971885) (lf 139100905971885)) (lf 1892455) (lf 3260743)) (node (node (lf 52228882915343) (lf 9372081002112122585152) (lf 52228882915343) (lf 52228882915343)) (node (lf 114362699792520) (lf 130857453863016) (lf 114362699792520) (lf 114362699792520)) (lf 69826438291503) (lf 954848892238331932)) (node (node (lf 15637749927) (lf 129751499767816) (lf 15637749927) (lf 15637749927)) (lf 14295916691) (lf 17114816699) (lf 15033172035))) (node (node (node (lf 11342520455) (lf 136349911810076) (lf 11342520455) (lf 11342520455)) (node (lf 12416622761) (lf 8707754993589701623822) (lf 12416622761) (lf 12416622761)) (lf 8265145767599913156766) (lf 3211529)) (node (node (lf 10671546503) (lf 9372062976718496792620) (lf 10671546503) (lf 10671546503)) (node (lf 8523341871) (lf 129756331606096) (lf 8523341871) (lf 8523341871)) (lf 1071983720075411622) (lf 3342687)) (node (node (lf 15100797081) (lf 16644636792) (lf 15100797081) (lf 15100797081)) (node (lf 1695939) (lf 8560289163674697580624) (lf 1695939) (lf 1695939)) (lf 958563) (lf 11543863340)) (node (node (lf 15906250925) (lf 84671790792716) (lf 15906250925) (lf 15906250925)) (lf 122060220809366) (lf 139105067049149) (lf 17047249022))) (node (node (node (lf 918828892453707914) (lf 9297969753449839362088) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 137451705688218) (lf 127553684439066) (lf 137451705688218) (lf 137451705688218)) (lf 123710025212113) (lf 3195163)) (node (node (lf 85232590957989897477251082) (lf 105565196386356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11806492703664705601584) (lf 8560181059691454447664) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1117020816129425576) (lf 3309935)) (node (node (lf 15369314467) (lf 136354743648356) (lf 15369314467) (lf 15369314467)) (lf 1695823) (lf 16980582645) (lf 1008911878976176192)) (node (node (lf 131404458745999) (lf 96766418878476) (lf 131404458745999) (lf 131404458745999)) (lf 6241869851) (lf 9445872510601273245884) (lf 9150539907251877609496)))) (node (node (node (node (lf 1597587) (lf 9150368772665060474908) (lf 1597587) (lf 1597587)) (node (lf 12953460905) (lf 8117504218126684389388) (lf 12953460905) (lf 12953460905)) (lf 139103322218701) (lf 70927023841377)) (node (node (lf 1237139) (lf 900818893063749676) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 127555160834096) (lf 68723570810909) (lf 68723570810909)) (lf 13134604257418583777378) (lf 3506491)) (node (node (lf 1286285) (lf 1135017070146060352) (lf 1286285) (lf 1286285)) (node (lf 127007486189767) (lf 127557308317776) (lf 127007486189767) (lf 127007486189767)) (lf 139104127639725) (lf 109961364463640)) (node (node (lf 11745419399) (lf 114358336749576) (lf 11745419399) (lf 11745419399)) (lf 8781650092566125265038) (lf 140754200363192) (lf 14228676692))) (node (node (node (lf 10134610055) (lf 1008916278163537948) (lf 10134610055) (lf 10134610055)) (node (lf 1564823) (lf 103363622961166) (lf 1564823) (lf 1564823)) (lf 105784551419033653416149022) (lf 141304224751841)) (node (node (lf 116558702772370) (lf 9150539918246993887276) (lf 116558702772370) (lf 116558702772370)) (node (lf 9298023808194401697964) (lf 1933420) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 131407277777123) (lf 3178833)) (node (node (lf 10671579279) (lf 1008923977697722454) (lf 10671579279) (lf 10671579279)) (node (lf 127557309112456) (lf 8707800060372300988486) (lf 127557309112456) (lf 127557309112456)) (lf 13503584176538181550126) (lf 13087506460)) (node (node (lf 12416524425) (lf 8191246156226359771144) (lf 12416524425) (lf 12416524425)) (lf 8043744303020015894674) (lf 2072701) (lf 1135030264486920288))) (node (node (node (lf 13490135177) (lf 9372062967922403770396) (lf 13490135177) (lf 13490135177)) (node (lf 16711688377) (lf 103364428267546) (lf 16711688377) (lf 16711688377)) (lf 9371950412022486253726) (lf 3195149)) (node (node (lf 1253401) (lf 8265006131814288850990) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 127558247841886) (lf 12819325103) (lf 12819325103)) (lf 66527500754985) (lf 3539301)) (node (node (lf 12953297049) (lf 8265105231896812109908) (lf 12953297049) (lf 12953297049)) (node (lf 1794243) (lf 8781713142954398154832) (lf 1794243) (lf 1794243)) (lf 2007251) (lf 13087653934)) (node (node (lf 15906218125) (lf 8191048000041778364428) (lf 15906218125) (lf 15906218125)) (lf 6510272597) (lf 141304224653533) (lf 900805697581842456))) (node (node (node (lf 9961593105864873598986) (lf 9371810772940340330536) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35738222026781) (lf 7674737332057157451802) (lf 35738222026781) (lf 35738222026781)) (lf 15101321425) (lf 3457321)) (node (node (lf 8043492070650799079562) (lf 1144024268595511348) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17248559295) (lf 108864268189756) (lf 17248559295) (lf 17248559295)) (lf 7449976939) (lf 3375481)) (node (node (lf 12148121769) (lf 139654889193596) (lf 12148121769) (lf 12148121769)) (lf 5436465167) (lf 16980549861) (lf 13087801408)) (node (node (lf 1071961176731410574) (lf 7305757406889440149516) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 16846135515) (lf 14093889002893577273406) (lf 9150593950447406153752))))) (node (node (node (node (node (lf 90119) (lf 6641602571436743295004) (lf 90119) (lf 90119)) (node (lf 35737416622125) (lf 122055186694156) (lf 35737416622125) (lf 35737416622125)) (lf 14698569883) (lf 141304358756543)) (node (node (lf 1171593) (lf 123156577386536) (lf 1171593) (lf 1171593)) (node (lf 33539064438813) (lf 8707800036183045177370) (lf 33539064438813) (lf 33539064438813)) (lf 17248821457) (lf 3178801)) (node (node (lf 33537051025421) (lf 105565599039546) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526449) (lf 8117459208518689669180) (lf 12953526449) (lf 12953526449)) (lf 16040943843) (lf 3187075)) (node (node (lf 125355869667490) (lf 7305541231908302716936) (lf 125355869667490) (lf 125355869667490)) (lf 6375989263) (lf 16443416757) (lf 117661167083606))) (node (node (node (lf 1006706695) (lf 98966515908636) (lf 1006706695) (lf 1006706695)) (node (lf 12685090997) (lf 8191345237617185357836) (lf 12685090997) (lf 12685090997)) (lf 9298167940976811344028) (lf 70926889590881)) (node (node (lf 14161240211) (lf 900822191598682156) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021045) (lf 114361826410556) (lf 139100906021045) (lf 139100906021045)) (lf 15638241507) (lf 3375425)) (node (node (lf 14832607389) (lf 9371954901322555981888) (lf 14832607389) (lf 14832607389)) (node (lf 7896134315035445444742) (lf 130856648556636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1135037413930598604) (lf 1008913529116033048)) (node (node (lf 26940786663433) (lf 103363220307976) (lf 26940786663433) (lf 26940786663433)) (lf 184724396580942) (lf 8255266875) (lf 1008923977362178134))) (node (node (node (lf 7305658333200028598407) (lf 8412724189696705167388) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8120639541) (lf 122055320911886) (lf 8120639541) (lf 8120639541)) (lf 140202833862871) (lf 1157564759124213952)) (node (node (lf 2080563219) (lf 9150593961442522431532) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 122059079008326) (lf 1564735) (lf 1564735)) (lf 131407143526599) (lf 3342673)) (node (node (lf 12819095695) (lf 1135030264822464608) (lf 12819095695) (lf 12819095695)) (node (lf 876635) (lf 9445723866517553774662) (lf 876635) (lf 876635)) (lf 140203773255855) (lf 1144021518340046878)) (node (node (lf 1417261) (lf 8191291192222633558024) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 114852675792889672658419772) (lf 15436636262))) (node (node (node (lf 221195) (lf 9371720695450234617886) (lf 221195) (lf 221195)) (node (lf 1414197357364871227) (lf 8117360110635189665818) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 6510338129) (lf 3162383)) (node (node (lf 1253513) (lf 136351119769646) (lf 1253513) (lf 1253513)) (node (lf 17114325151) (lf 108863462883376) (lf 17114325151) (lf 17114325151)) (lf 136904835915977) (lf 3195245)) (node (node (lf 15101075609) (lf 136354475212896) (lf 15101075609) (lf 15101075609)) (lf 8634058124478226382986) (lf 8389599349) (lf 864793392365174842)) (node (node (lf 61026049777679) (lf 1146892) (lf 61026049777679) (lf 61026049777679)) (lf 8120885273) (lf 139104664395965) (lf 963880281621315608)))) (node (node (node (node (lf 1204359) (lf 8264916049926136627228) (lf 1204359) (lf 1204359)) (node (lf 1369129474381430828) (lf 140746884644876) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 68725987057693) (lf 1153061709118554334)) (node (node (lf 1450125) (lf 126455112319016) (lf 1450125) (lf 1450125)) (node (lf 35738221977629) (lf 8560280126788628873242) (lf 35738221977629) (lf 35738221977629)) (lf 15772475619) (lf 3391797)) (node (node (lf 1286299) (lf 123157785346106) (lf 1286299) (lf 1286299)) (node (lf 581699) (lf 114362497499206) (lf 581699) (lf 581699)) (lf 68726792478765) (lf 3359103)) (node (node (lf 1368103) (lf 78074452492296) (lf 1368103) (lf 1368103)) (lf 16040730831) (lf 141303956283625) (lf 136352864755832))) (node (node (node (lf 1543626759) (lf 900822190524940316) (lf 1543626759) (lf 1543626759)) (node (lf 2007221) (lf 7305604285601620901902) (lf 2007221) (lf 2007221)) (lf 1826911) (lf 14167680482238421270592)) (node (node (lf 14295474323) (lf 8265006130714777223212) (lf 14295474323) (lf 14295474323)) (node (lf 106115557073053) (lf 129754989428796) (lf 106115557073053) (lf 106115557073053)) (lf 16443580645) (lf 3162439)) (node (node (lf 121508719730829) (lf 139650862661696) (lf 121508719730829) (lf 121508719730829)) (node (lf 128106595147913) (lf 130856782774366) (lf 128106595147913) (lf 128106595147913)) (lf 9298226494919463764140) (lf 13087473688)) (node (node (lf 10920940896786378440712) (lf 120955406614536) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1008921229322191048) (lf 16980598971) (lf 1035951068926492768))) (node (node (node (lf 1188972292462395396) (lf 9371954881531346681884) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3825541145) (lf 140747018862606) (lf 3825541145) (lf 3825541145)) (lf 140202699612319) (lf 3547567)) (node (node (lf 14429659287) (lf 138550008840236) (lf 14429659287) (lf 14429659287)) (node (lf 8523358271) (lf 120960238452816) (lf 8523358271) (lf 8523358271)) (lf 1071984270166999206) (lf 3162463)) (node (node (lf 8191210140077751713934) (lf 1117018065336205412) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1794253) (lf 8707854109065387671632) (lf 1794253) (lf 1794253)) (lf 1144045712696787118) (lf 13087604776)) (node (node (lf 59927477723149) (lf 78074720927756) (lf 59927477723149) (lf 59927477723149)) (lf 118211661586583) (lf 141304224768189) (lf 16912572540))) (node (node (node (lf 1206980094170578948) (lf 94569274638376) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 137451705696443) (lf 108861986488346) (lf 137451705696443) (lf 137451705696443)) (lf 8657838173) (lf 3326223)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (node (lf 35738222010417) (lf 127555160834096) (lf 35738222010417) (lf 35738222010417)) (lf 136904835899561) (lf 3162479)) (node (node (lf 1859747) (lf 9372063005305799114848) (lf 1859747) (lf 1859747)) (lf 14832738445) (lf 8389566565) (lf 1135009370007896122)) (node (node (lf 131403519221927) (lf 127552744914956) (lf 131403519221927) (lf 131403519221927)) (lf 8120967193) (lf 9445872513900345000124) (lf 1144024266716463128)))) (node (node (node (node (lf 1335435) (lf 7084333436405832597532) (lf 1335435) (lf 1335435)) (node (lf 11879702697) (lf 8707754992490189996044) (lf 11879702697) (lf 11879702697)) (lf 12839492372788973043740) (lf 1148555359906676926)) (node (node (lf 1712265) (lf 95669054717996) (lf 1712265) (lf 1712265)) (node (lf 68723839311901) (lf 1441840) (lf 68723839311901) (lf 68723839311901)) (lf 1876069) (lf 3473719)) (node (node (lf 10537361549) (lf 1008916280579457088) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 129755660517446) (lf 1630279) (lf 1630279)) (lf 1639378441399468076) (lf 3309953)) (node (node (lf 15503532199) (lf 96766150443016) (lf 15503532199) (lf 15503532199)) (lf 16040845519) (lf 1153058410180968632) (lf 963886881576763476))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (node (lf 1515687) (lf 129751902421006) (lf 1515687) (lf 1515687)) (lf 69825364451359) (lf 141304359002305)) (node (node (lf 14295670937) (lf 9371810775139363586092) (lf 14295670937) (lf 14295670937)) (node (lf 139100905971869) (lf 1802332) (lf 139100905971869) (lf 139100905971869)) (lf 57731273482311) (lf 3342663)) (node (node (lf 10551960982613777399830) (lf 1008922878186094676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1044949476249747592) (lf 140753058660456) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13503584176538450182222) (lf 963856091493089308)) (node (node (lf 12416589993) (lf 130851011411976) (lf 12416589993) (lf 12416589993)) (lf 14698602707) (lf 16846250171) (lf 15033983072))) (node (node (node (lf 13490004103) (lf 138548935098396) (lf 13490004103) (lf 13490004103)) (node (lf 16711622837) (lf 8781541969884674048014) (lf 16711622837) (lf 16711622837)) (lf 9371954918371161194654) (lf 3227913)) (node (node (lf 14429708439) (lf 9372080991117006307372) (lf 14429708439) (lf 14429708439)) (node (lf 12953575611) (lf 130855843250256) (lf 12953575611) (lf 12953575611)) (lf 1908841) (lf 3514795)) (node (node (lf 1581215) (lf 16913072252) (lf 1581215) (lf 1581215)) (node (lf 1794255) (lf 8707863116264642429008) (lf 1794255) (lf 1794255)) (lf 1007715) (lf 13087637548)) (node (node (lf 130304812916909) (lf 6493947545257412608012) (lf 130304812916909) (lf 130304812916909)) (lf 118211594469526) (lf 141304224719085) (lf 1135043458626453624))) (node (node (node (lf 1171471) (lf 8265006128515753967656) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 129752707727386) (lf 1548349) (lf 1548349)) (lf 141302345490653) (lf 3440927)) (node (node (lf 85232590957988797898440714) (lf 9298023803242437673012) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664571351088) (lf 8117504237917893689392) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 1049465172316979368) (lf 3342703)) (node (node (lf 12148121763) (lf 136354877866086) (lf 12148121763) (lf 12148121763)) (lf 5436465223) (lf 16712114405) (lf 1008913531800387648)) (node (node (lf 855780697969049742) (lf 7305703363693911605260) (lf 855780697969049742) (lf 855780697969049742)) (lf 6376087579) (lf 2089087) (lf 8265105198911463276568)))) (node (node (node (node (lf 1597603) (lf 9297942725255005323292) (lf 1597603) (lf 1597603)) (node (lf 864788446912544936) (lf 8191291194421656813580) (lf 864788446912544936) (lf 864788446912544936)) (lf 139103322218653) (lf 70927023841345)) (node (node (lf 1269907) (lf 8264952087519248678956) (lf 1269907) (lf 1269907)) (node (lf 68723570745373) (lf 129754184122416) (lf 68723570745373) (lf 68723570745373)) (lf 1603340847951945826) (lf 3522875)) (node (node (lf 1548445) (lf 1144024269400817728) (lf 1548445) (lf 1548445)) (node (lf 127008023060679) (lf 129756331606096) (lf 127008023060679) (lf 127008023060679)) (lf 139104127590605) (lf 954846693215076376)) (node (node (lf 15503581351) (lf 122054918258696) (lf 15503581351) (lf 15503581351)) (lf 1712209) (lf 2056315) (lf 1117009265149542484))) (node (node (node (lf 11208351879) (lf 13423050780) (lf 11208351879) (lf 11208351879)) (node (lf 1368215) (lf 7305757407988951777294) (lf 1368215) (lf 1368215)) (lf 105785658228184424664121374) (lf 141304224751809)) (node (node (lf 116560313385106) (lf 8265105209906579554348) (lf 116560313385106) (lf 116560313385106)) (node (lf 9298023808194401697948) (lf 1949806) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 128108608643271) (lf 3211601)) (node (node (lf 12819095707) (lf 1117010368754810966) (lf 12819095707) (lf 12819095707)) (node (lf 745551) (lf 9445669823322025230406) (lf 745551) (lf 745551)) (lf 131407411994799) (lf 1116978478823964700)) (node (node (lf 15637881001) (lf 8707754990291166740488) (lf 15637881001) (lf 15637881001)) (lf 1744981) (lf 70926889492573) (lf 1144037463741677664))) (node (node (node (lf 13490266249) (lf 9372080982320913285148) (lf 13490266249) (lf 13490266249)) (node (lf 12416524441) (lf 1261594) (lf 12416524441) (lf 12416524441)) (lf 1843297) (lf 3244301)) (node (node (lf 1261038683667218440) (lf 105564793733166) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12819325087) (lf 130857453863016) (lf 12819325087) (lf 12819325087)) (lf 66527500738601) (lf 3359079)) (node (node (lf 1581213) (lf 9150548947436481200212) (lf 1581213) (lf 1581213)) (node (lf 1925315) (lf 9445795929609149972560) (lf 1925315) (lf 1925315)) (lf 2056419) (lf 837768496066019380)) (node (node (lf 1062952877965025420) (lf 8559982881516640485388) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 8120885333) (lf 141304224653501) (lf 92369177608216))) (node (node (node (lf 11745222791) (lf 1026930677478359080) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311931) (lf 8707755000186771390490) (lf 68723839311931) (lf 68723839311931)) (lf 17248821471) (lf 3522857)) (node (node (lf 8043618172539944263818) (lf 9298167918430513791028) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559225) (lf 120958896275516) (lf 12953559225) (lf 12953559225)) (lf 13355992209000642732130) (lf 3408249)) (node (node (lf 15369347241) (lf 5682227753418909384712) (lf 15369347241) (lf 15369347241)) (lf 6375989319) (lf 16980549845) (lf 1116999922857476160)) (node (node (lf 8781505959783715618958) (lf 8117414146134136815628) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14832853147) (lf 141304358985967) (lf 7084306414808068325404))))))
set_option maxRecDepth 524288 in
private def p22533 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29542e28a50942f285c2e28a12937b0a844de8a570b7a0fe423c8a81824210a24dec9bd14af295c5614a59982e09042c9864a94af0de458949bd95862c5c1bd837d08f20d3c15085bd06ea17044de8a5714b2307c3018151028a114c3a98426937b0a842e0837b08f210bc1a78353137e16f41ba8149010e11544de8c2100462a040388105052e198c21386d307621a2c10781e11866020a610ca1b183e2862540c37506f610bc15085c1029226f41a989bf04060d0c1a080730cc61b4c375868b0a26125c5408b3d841e084c0f081a50106004461c4a81937e0d0c039865d0e12195432d87070ce6199435286c706ea052415085c1085e0d4c2de82ef04fe0bb46108083004a2cf45404c3983be061a540c0231502069c0274c21868601cc32d87070ce6199435286c70cc61b4c3458149085e0dd40f0820d034e2a0459ecc3115992a061bd837d069e0d0c19f80c715020eac08a8c2093370624115824085432a941508b3d133530d60908424967b072c4df80911679266e4cd8091186930de0d5804e986b0a845614c1f88fe307a617c60d08b1266e1508b0f012e2b2c4f48a7f13352c2e301854e958f16bc1374a3f862a1592519c259061928be075824093870784175820e937f072c0e48a1693771a9433242a185420df4519498781ce02f2150c2a106f2052456346c98e121b22365c01104410a861be837b185e0de41ba8341067e0a844c38a5714aa294c52c8a3f1862180c28a8a510dd21bcc365847f08b21014517810b08da10524c3cc2f130e2c2c04389a914fe02144fe498786f630bc150837906ea0d0c1a08087138626fc4de89bb183202144c34c33807a0f5a4e1cc2f010a2b2c53f89e893830fe422c49bd937a27044e18c3187f2180c23b8458985f2a940e58aca984f15fc2f64b45813e17d2150c3410542145437387090d7e30b253fc02318290a861be8a5516160bc4042806b1616080c1ba8a17184e1c24344820f042607840d28083001e004401a89bf004601c433186d30d460884082810d020e2d142fa8a7e84430a8411081df030930b623983aa984f021c6134c2b813e101407e4c298cca1a9436383aa984f197437383410a2a26fc50b8c25804601c2611c3ab0426303c3624c1586823052610c45f01ea10a2608c4c10a9919de037865b0cba1c1c38486730caa03cc004804e81eb11cc07a8ac08b2316442b241398046013a07ac37d146230441bd845f069e0d2c61084590c062afa063c0f501ee031c33b8138984305246084c1f8c06116260ec5cf0bb6159260dc351069613042a44c15982a01c260cc5c5039e04345bbc51516ee01ca60bc2fd0612090260acb770a29304e2368a26973b008c0d58b9c96c311b45b04c1186f22ae2607c6d30d1530360a4845496c7302c606846708da2d8a606cc0b16a611845ad4c0b88d211cc2378b4c8387070c07580608287050c0a3824088b71b4c375445788b60d5c22b4c0986b20d8422a4c0781a60f52349c2e10d251f3e13081c48ccf1f3c3e546538cce1c1c3294c0588f210a2601c0710cba1c2432a804c980308b415f4bff80e22ff61d18bfb8cca1a943634bf985b60c3232bc6fb0cad2fde3348bf58e121b9a388c26317051c3e388870e97e709842cb4bf187ee04d40794bef89e62e9a3acc0d70ea70ec41eb471b8ea61d641f7871a97db1acc37d866a97d71b3c38386bc8d571aac356870c97d30b8c0fb4be783020aea5f2c19709a12f7616c8bdc97c708540fd4be1894a15925efc26117852f760ca821503ed2f6e277859697b306540fb4bd38ac217ba5d4c2e50a992e063d987cb0c5a1de23e9c7b30c421f4a33dc1ad04662e0433d467784662ea433b469185c22f4a327c64f0d212f5e2d4860e8f9f1f3c31487788cfb1be433e4bd5846e07da5e9c06d0b6a09d25e8c57d0bdd1bfe34786fe979f16042f74bcd8b0216a42f74bcb85ae09b25e4c577178a08dc2cb4bc78af6095c2cb4bc5891a1342347c70b0d1d1a4e2da86128ca3194434982328dbf1c4436f4bc38aea165a5e0c5a90ac92efe26182408ce3036c120464d8c9a19c23f2c5b50ac907f62d4861083f707ec11d81fc8fc31f941f487e0977b05b40d145f587fe03f22f8c5f50ab217c25ddc5af04e51d46067874b87620f523a4c74b0ea20fa43a4487d83361244267487b90fa21dc310887a977309842bc859a976f24ac4bc861f12f52ed62c184b29767097c0e24bb18c0a19225d7c259038a2eb611d830c975709742ce46838d062ea6380869486530c441944ba784c216723fcc7f9047a18523fec5590ac20f12342c6f90d091fe61ea85610c1d1fd6130859a8fe71fcc3fa87f907ba1ff25d2c2630b391fde131859a8fe71fc43fb83df0fe51fc61f183e90fe12e8e0cf8ba1891a133a5cfc5770b292e760388b9b841a2e6632e87090d112e5e3308b958de61b2a5c9c3b30ac92e462808366971f10042b24b8d8bc615925c5c5010a552e260198b8783ca01ea038c06300e12e16016804e970715d42cc407b80ca01ea357c7070d5d2e06388869296ff00cc03d4b7d8cb62dee383866681cb03941204b798e0e19ca5bbc6eb0da6198a5bac197048109c617085b504e12dce1cd808296e305d40104b6f8a8a067c26a497792ee136c4484b6d832e133a5b5c19709d60c7c2684b69819e0f525b3c1710041) (ReplayFast.packedGroup 6 0x2d4e1c9832696a3129c25e8494969f009c03d4b4d8d5617225a2c3950082020a59ec09f01792c86038800100f52c7e2da82e104dd29fe0f28ad48ddf04d4377800900f1295600d80ba93cb13f40f2853a8fe311e41fc839708b11c5e26083288e2b00cc18c470b804e196c5bd807a8cf7008c33d470986ee2792383c37707491bae0e586ea8e03073453f42ed87360bb237dc397183d1be61cd8a548de70e5c61746ef80ce2fc2371c3ef0fe103e603380f881ef019c07b431b861e0c6a356c4d912a903ce03380f280fb019403e407980ca01e218cc30f063101be031806e80e7018c03946a1821e1a82352c39718611a7e356869e8cff1ab433f46958e021a52337c6a50cdd0d2638483488db71be436d46d98e161b62369c6d30e2d1b3e37987148d671bec35946998e0e1a6235dc7070ddd1ae638386ce89ff1b8c27f43498d760d2234cc6b9069108ce34c82328d2f1a5c11946958d2a08ca56ac38300ca2dfa568c3b9180d2b2e1308bda958713845e445f580da17d207fc06d01fd03ee03680fa820301b4080410380da040a195c31106550c961888324951b01ac5b9408380d6020a07ec06d01f90ef618983bc80eb01a403a432786220c9a24ac31509291b4637986d09513132c0d14a87848203a4542c22b017529661c98366938f0ff44e346a180d61a82528c3c906920c6435d87090d611bd636986f4944f17e429d4a2587320fe423c8c0c944700dc51149e580c62792511c039048119ee09c804d049e19ea510c39707f211e422a49e58046279232cc6a50cb1287e2c5894493cb01bc332c6650d4a1b1c1d249dd8b8a10524e6c02d0271272e0df824093930ecc20549c787f615924e2ca170a911a6e11986ad0d3519d638486749313006c05f489587821592449c1c103191bae0e689e48dd3195432ec7090cb91b9e18983668daf008c5c246cb8eee1e0c310877e882f0fac20b46a38d46289c08589dc8d47041c0868a8c8d4304f45a2468d8b66184a345c5c50a2919de01181ab00e22e641094673804619da1bac8931112188444a43439732083a176c60503ea153a110c55f0a1213442a940c7839227c2029c565142e0c541b3404b80a60ddc553805307060ddc51a808500a60dfc1bb804b02922b42025c053018e01ac1bf8377009608841768b4d021a287a176c10505da28740858c2b13b50bb60828107021a2b0a110c221020a01ac1768a1f020e2d1454242ed80d619cc1ba847907f230c461782ed068519ce0828a21020e2d1454342ed85da0dd41a085c10a2a1bb433986898d4a1a32339c2ed00d6080c107821303c206940418011007e00f412081df045606121a1c105144a041c528422186ea021c17882211312271c4e6810d18622712110c29705e20bb41ba8343044219cc53f810d169d19ce50e8a250216295420289da8687287c53f8b5684430dd46188a2514fe2d7a025c08700a60ddc06382ed06fe0d0c1a0804b1312271c4e4822118322712110c375010e0d0c1a08c31139a17045bb404b8096014c1bb82ed06fe1a841108b4d143e2d5c2e28a7e8443014c02586a106ee031c176806b04060dd41a18689169e288403986630da61a2c351820f042607840d28083002200fc01e82210b862d7c60b86728d13014c02586a106ee0bb4035820306ea0d04344837715951a861bb80c705da01ac1bf837506861a8450f8b5714fe01cc2de85c10cc62d6c36984850d16083c10981e10356020c5aa803f007a305c323860514b11a861bb80c706ea30c458f837705da01ac101837506821b5c344c5150dce1ba438486f30d121a84107821303c2069436580828daf0ddc2e08b208097021c0298377018e0bb403583430682012c36b8989138a30644e446d780a601ac063837705da021c025837f06860d0436b805300d6031c1bb82ed010e012c17882eb0ce62b54029837706ea29fc512847f0c06295420186838c8e17cc2ba86488ce70ddc2de86730b8a0bbc5af467386ee2d4c177c47f0c06191a025c2f106fe0ddc1ba804b138e30c44e642ed83962b52025c2ed05de0bc4175837f06ee0d0c3418a1f16ae2d6c53f8023090a01cc13f865b0cba1c1c38486730caa012c54281151689012e1bf802d07060d0c19f804a8d070bc41bb837518622c82063c06b07020dfc1bb834306822d745118b59029230645a880c7020a041c34140c786820ddc1c08b5d0396288c1ba837f16b2052404389cb004601c433186d30dd6144c24b865d0e12195432d87070ce61a2c53f834318322d440358203018e2cf20d3c3b10ac9031e1bf838106ee2d6423c802d07060d0c19f82eb05de09fc1768a890097031c0d3804b01ba04840b54a89951204543414b8583562e1208bc117013e0302565c5c5159d2b0e6158a82951700440c34a818022061236bcb4d143e30645ab46798dae19e2528cb4515151a0e5a28a8883db08cc34181ec93871b2435f49bd8dce1c2435f42a18c8e270c2a74053954a0a84565405180a6000402842a1854226f42e28ac4937b26f45288b13070e290a4dec2a1137a16f423a836907f22a02529c19503f1294604589bd958626f4150837d14a602145284c0584c60902529c37906fa26f415085bd06de049452b808514a5295e1fc8c04942f14242838564937b0a841a18341137a285c5628c19159529560a48c1e94a3)) (q (ReplayFast.packedGroup 6 0x356663883c50179246e312891a8a7719b437a853a9aaf004443e83289aab00ec1944d53891a13326a8c37d004e0e9465d804e9a9f0e9465d81389a9b1c1c65d89cc8277028c09d80fc9a9708b40c24d49823e0c141624d47836605b40c24d45813a038c05f4b97972e01ca6a1c4b10952159229ec3950d8a1af437a86b9087e10ec09883c701060cac0f084b50a7935060ac80828753118c1d440f5874a03d41d54d3f86f60de45974ccd869e333269ec33d07160ce269dc37b074d1c560b08c788e270e0c38a45fd8e2617f269cc4ad19f30dc40ee8b8a98d300cc5bd86af18d201ea38ac6af16f600cc38a8079078e33e269bc1cd00e134d60e68c149a67035c1ea4c21895a14a2366c41518421b32698c5df0a5132e61fc84771971320e0218c8297f72fec3834d2f82a61152519c21d1465231e4c4818a9177231c1f688ba9a5b09bc0804a5986222962695c0cf07ad3316662804c9807009c0118c0286370c6c65b83a49903040464080fc9a5302fc693c01b031134961e38d2387061c52690c3ff1731347e09a8b589a3b06940284d1b88920b9c30a4cad87ae32b41ea4d1987aa1b8a44cc29305320a1c47448079132345c40382791015345e44c827d0506226a68ac1d519b5298e4ea81cf14c52296260854d03ee01041ea832a9133202444c828f114922ae09382c0819b033445a88a304f222aa066c0cd114a0a1444d40cd84fe0a4444c40c9819a03240104d13824e178421346ef96f22dec1c386ee9a2312944e34d0f8066337249fc0d300411fb6263832a8fcf1f9c49f87e907c61fb249fc3e707ca25123f3c93d0fce0fbc49f490d853a0a0c4864d0d88ce0ea61bc83a89a170df41d24d0986c20d3c2934c9d8ada3272429c4dd10a5341e013804e9a0b041c0394d0380860ca24b1c02719b9258604e80ba92bf139c2cd495d841e1a1c56a47f396f62b52371c7f30dc625741f283e112c125764af83eb12c51b8e1f686e307ce2572652cca501793406511806099ff220c4a684df12a933f61c783ae99f713f41bd8698888304c41e3844099f304c422a40f382120fd40794cf78d7e33c267ac37d16b133ce019831a885b19ec6124427884e0d3c2164cf188da0e8a673c65d16f6339c0374cef8bf210fa676c1150be933ae202814108a919ee0118027169e01e409c804d05a6031410281910cf533a611480ba99cf000403c4ce5805a0c62671c9c3074d14c630a860f046a15642cc45298a520d442984ce1833e133a2fdc40501fd06660108199048116ae2d585ad06cd0b5616a85fa92a700440c5494f865e00ec38b494b86de049421248858c92191c2ba87f49103187c16782f2859b0b34179487f9296221444084d910fd252e4a784df09ba252a4a7c95309b6253a66fc6c1074933761be83a50d8e01ea66dc5010a5933662d4861299af0dac1d74cd587f20e5c1b34cd386f60e92668c02d199f12e465b8706874311c41d04c0986b2302422982e70c21325e64b8b76999b0d842954ccb86c21092664c477180d331e0958074998b32ec1d14c07872e301a661c10f02822dda635c5310a5616ac6354cc18bba121421483610a4d32fe32e8cbf0d7e0e8a65fc02d0cb6197c3578657009a0f9418c46c78cde1b1a65ec6bd074132ee32c86c6997317742114cb78d661b024dec9bd0e0d32d6011870719672fec0384cb187ea0d22618c14918611a1e5bd8686995f13141204cad87220ca2655c00f00c132a6280854e994f06f40d98b67194b02741204ca3804202b40c54ca180660e0c03c4c9f83ca01f263ec10118fa03f25c3c389170d3276123858c993710a4212857f0b56159264cc5b505c2184264bc2df0201325627e8512992707cc0fa824099230f046364c8f87720f5a08dc11b013e040232ac6550cba2dca646c0a119170f2c1de4c8982f60082643c03d007e090225cc38109713216008818898ef0c4463b4c83808a0902640c2df04dd2df603c8b7d00dd31fe1b685e3078610aa63ec2df158d1c5e1c9871698f711942084c7986e2077403a4c778a02296262cc57b18b131d6214813f158d31ce1c3813500f931c605d8587017931be242842898db1414635c5030ac931a618d81e1096a1532633c3c90631319600a80bc98c710245bb4b8d86da0d9c2148505171931862b183d498bf2f142a64c5d870e2d3a62dc50116b531161c38c4498b3095c2cc4c5781420ef262ac01b030d314e18d8bed15a9314661286e902711b8609e80828db3101c2b2449d8dc21b6424e4c4f86da149c373c5e30ba2271c3738564989b04f45cc4c4b830e006c05e4c4985ba2b1a623c50103aa14aa622c13500f1310e2eb8564988317742934c3f876e112c1ea46178c9619242d48616987b05440414c3b85c216d430b4be189562f8261cc6330bdd30ce1a583590a552fc61c48bf098630e6422c4c2f81da0392615c3d101b530864dd806e983f05b41004c1b895a14aa21ec43d0da21ad2608c57f0bdd30363018c1a97b71bec3018bda980f180c22940d581a203540104bf1804e2e1a5edc3610a912f26084807296a305bc5a84b99821e2dda5c2c16d00412cf60878b3c96ff101437d44b989720c6a34fc0270099099e34f826696ef027c07e4b73804601ba5afc3c90e292d760a2824096b70e4c6084b59804e01e25abc1cd18492d5607080e90481) (q (ReplayFast.packedGroup 6 0x273402681a501ba387a361c6310d9e1b0a70bc1bb1c2d37ae6f58ce29ccb09440d64deb8d6637aa5e9c0cf07b1179e2ae8bd28207040c07e811304dd17562ea85e69cc7047c15dc22d057539861e080a10179397e4aa895109ba220a61ac36d1869397643e81869b6304846d84e5b836e06c41204e59843a33fa0ccc199033a090272ac21f046e395272bc1e1034a394a6ccc1090ddd34f669e8d9906713876148882488eb0e3423a8e1c9cab08d41004e5382d2087a728c09f021e0402727c01b1312056c0604d9187f204846c84cbf86ee32fa726c1d71a61392e1b0842a9c93027c08780ba9c8f333463e85289c8b0cbc1934e17895a385a721c3cd08a933be1c483f7026a33ba720c2db0a9d38ee0f78e3a823304645bb4e3f84ea0af271ec131194138ee0f882409c731ba4132499b802200f44cd4e378cb21a7a71ac22d1c2e352c00d816f176a0302719c6af0cb52ef601f8bbc8c7b18f462c43038606087a541c10d020e2a0a710c10f1c4138c62e08ddc81a3074c0684e2f870e1a62716c1d3043d38ae64183d1065538a624183690851389e1f984109c4b2dec32b867a9c470df468586c700f9388604f8a869c3f29546a54e1d87f21c4a70dccd90a9d36c61ff813b024201b41ff8b99013e36c270cc31f0dc5385e0e98d9a9b6f074c6db4e1580e2197435f8d0a9c271b640814e118cd61acc5af4e0f846e0802257c4af0b020632706c1f10c0a152a240c369090233f26dfc22d1b7d382e1b48481075d37d66fa83d49c1305245ed4dbd822a36f2703c305022605aa152c2d7054a2b1a702c121084d380e18a816f0041214626f885097372e6c69b453986f614e2700c253048137fe05083c49bfb11e41fc86f29bf7272c0c44df9873205240414df78a8a13d229cc4fd0a7137d61d880bc9be708ac0614dcf87ae117265ec46d1b9e0dec65e4df19a1a32dc2a345918482272c2c884f49bdf171408584149bdb04f46764deb8d8234326f4cad10655379e16c830c870313f41c083489b8308b409480c30182037400d8051034a37026f2c2db0c2916de2db82729bc7132c1954de182de12526e7c0671b9d377e23683aa9bbb13f428a4ddb8c1216ea6ecc01b0181375e2a2832a9bab006c0c5449d8916127425d4dd3845606226e8c5f70aa52a160758a8485670acc0c44dcf87ea33ea6e6c3c5017d028e05180209b97038c04e80bc9b9306f40d982409b8f34844eb48718416081c4384caf81c6027406d41c3865e070c65783289b8b006c0c24dc383ea2d12345c1cb0d1505360fa814d151937060ec8d4a939706d44e54bbd89862ef26dfc09f023202ea6dec3ff01fd046e1ff811a9b7706dc115818c9b730fd408484149b6f08b408f8b0d86020b12548c34f06c214b2536ca6d020e04345484a6d94da04245864db587620f12659ccb3074936761a58d9c9a3b037468e40d1836e369a065c0d1019602ea6d9c09f023208b406046d988121b626d8c13f1b5f17245434dad97fa01ba6d5c33d065136a600f81849b4f089c0c64da5857a368e08982749b43035c1204d9f8bbe33626cac36d0bd2049c52b4a27870a289a68bc0d31b2917d608785f496430df459045c78c52171a44cc8991a2d33061b68cc098330dec1d04bdb872e2f6a37fc0631831091e12386fe8dab11fc36a4b5f87062d7a682c1cf1a0930ae0218c2a99e70e0c67947ed87261fb24afc57912bd344e2428d1296ff05045bf4cc786de331a097c36f025d1d4e067875296a3141c5a84acb8aee2b2a6cec3590a59366e116818c9ae30db46b84d9986220d9a6cbc3ff022a10a25f5c55d0b3110fe5f5843e9b2b033c1e78d588b0b16142594b3d81ce2cf25d4cba90a91364e24684e516d9364623c842497132d5405d40fb822609ac09f80fa897300cc1c184b91711363e256818684c7098c2cc4d8d86fa33c26c5c0a90041362620c8366947f0c4c51f4cc383ba14ba374c5790b291b5e01186d70dd234da202c4051985361e32b86c119e1338e01685468827104c1bc8ce299ef2dcc32e8cf69b030e1c03c4c6787620f4a2a8c2a91891152e2a883590a951bfe6c086ff19392e1604f80fa8b930c440228b848a8f0dfc63345418a82151c1b345a38b4617226c2c56909be360e128858c829f035c0a746ab845a062a2e3c24d0ace09fc2d182f30d56171a6c0c56d044535fe31f825d170535f609387ca9af706e40c34d798aea16526bac2e50c291dbe16e82748ecf0b742a7475f8ece1d7c148876e8a770e2429d47d388f205aa3e5c5e1085119563e987ca809f008c0138655009d1c5e19687168af715ec6ba4d77805e00c434a4d7584ae166a634c38318d135ce1b2835303aa14b26b8c5e90a5935be18883131a552fe612e863b17f12fb60cf81fe8dab181c0a5845889732fb425c42498cde1b52106c20d0492083a581c0c7160535b60738060825f04bc29e4d6b839204340394d4f86fa009c0d58d4e9ad306d42628bbc9acf01c46b2c65d0d7e334a2f3c5e70ac9358e1fc838d1ac519ce03186729ac711d422c4d6197e207943434d1f870e347a343c687041914f60ec80748a6f0104362853d0dea0d1c29b453b8a7601ea4e1c9c30829357e1af80209abb009c01183a50d7e1af4360865d16f6195c5b98079009a041409880dd02d5356e20d80c08beb027c5cc84070bea) (ReplayFast.packedGroup 6 0xcb466b48d392de25c43148926916b0dac29545198a32147c1b348b391a622d430d88b291a7188c30f88d2916f235c45b862911a934ce1298259031114f60ed86aa825304a429e4c7b8b96175c51f4c278ba6179451f469d87e616fc63d46798b56309a226c23b046a0712134c44d1a6504de1688269026e19e434e4ec784ea0afa717c50106d62eda6bec3f91af9104e23183f3082501c60e680709b7300ec19780609b570ee41954d89813a372269dc3cb065532461c6840106cd12ae1b584ab1b1214b263fc36118fe32424f2c1ab1ac11b961b58b8a8d77011426583288ca7009c6838653170d143e0f286e50dda116c00386bb0d121b144f2820f0c4a34ea1a4c3f5021211b4031830f07461afc32e86c9069201cc2878db89b13174c2b24d8380ca38ba20ec41d1b1135de3198cd8969b09742cb488185b61a32207c40f169a22024e0c57904c526ee15b8bce927f18dc156830c81b3036449f487b8b622f5c296478788360f12385c7870e391b3623686cc8d07180c341468782be24b22fec041072a36aa21bc39908f205244e043758e163092167c87b06ea187c314862b12dd01c627e85130dca1bb45bd89bb170e000403841af8ace06bc30d867f0e0a360a03ec1e507121a1a003c37b0dca1aec376868916f607944f28b8700fa083c10682cf000e10dc6bb85a50bf916861bd8b7b03ca27945c3807d041e08342d082cf000e10dc6bb85fc9d8b0bc410742318d5208c2328c2d3018a1942761ca97039a279a514c84914522152725ce4b1ae1357e16d861299770df465d481986ca357a400c36306ba0082342c1b31d810a264008289103220341028a9483d71a140f549ab89da15ea0d7c251032206ba42ec6270c3a217243fc4d709a221fa423c84b108e137c40146ad8d5a25324cac35306c610924c5c9951316041c4d549d7952a043408589d69c030d2c1a784588d471a8c5554de395622aac2358aa6833b0b640ce8e008e6b1cd439f485f8c42217a556c84b109a186c4274a8f808a0e4c6f14a298c4e215a39ac73507d21ce2500c7350e7e0f7c39b49df951e277c500810b14512a3e5478aac9d8305b40c34a8f820e04345474e4b86a2392a27cc4ad09f13afe0e78abc8513210c4178289101925de2e484ce90a72154429880492a3039c19e46ad8d5a2542441c8830f9925d60e78aa29107137c3a743d987b225dc4ba44db9106136c4a84ebd85ae09ba75dc4fd0dfd2c0e3758b02996f1c1c65b8d229d73039c2fa4e938a120d9a20bc3f5082e36e2665c46f0b7e36e2662c1311b01301e1c18d231d620f1c1b08c0698a700cc1c18c52976f16545cf85750a4d16c62d8860e83ff06540ff4b9180d60e6c5c8497386a2332a461c8ff04f22492447c5630abe102a446c5630ab60f121ecc3d9111a136444743d989be13744b9432395a2008419180d907b122fe0a2814b1b91228e33586b319c5226e0168cc48e271c4c1b08c6890cf0e341d7486383ea2a3217bc2f710c60a7c14c88f690c70bdc45a829d11350bde1498297051e228a17ac255048108c617b823105e9218614d828911d11e1e3c783e70f0d10d63aa874d040a1d6a218c431117e218c21c88ca886310d4430843110cd10d62198435118523c613d8295051a23c24bece93176e25f44974e97877e1042749c5f71d2d31be3118e92977b0db463745c7836a2ef2164c2c90b8d27961c489e4929711e44a54eab89523aaa64bc09f192d32362008c8c9bfb052c6fe4caf806e32ba75bc5791b69323e0ea8c2081a7034c64748a58726229229bc3850a6d326e1b08c9a9d6b16c41b3443d826a0fdc233843c9d672c7c22b494b87f2252a758c0330c060e5c629c54f0a92078425a8c529d1f0df474741c38076070a174c60d05f60ba2757c40514d13ab60ee8cc69d5705bc26384949d5317745488c6e9d4f047463c4ea583ca337265dc3a519761a7a751c1cd1c293a860c180be998b0ddc6624c9583ba14aa5fbcc9517ee29fa74fcba903ed3a762a48ba90d193a6e3fe8c1086b30d642934cfd865a33f264fc389193d31d66908c7502353a6611a81f685670acc0c34e97976e3a5c4bec62312f93a5e30d892c92fb18a44be4e958c3a248a749c61b0c422492748c21504b2379a343c68700f53a3e23383a3196e2d7a637c5dd18dd3a361cb854c9d1705046764e898bbe336a6ebc44b1bad3a1e0848b729a5b0dec6784cb986da32e2248c19b0922134221ec387079210f469148998336008242cc09f150a01b43fe8a2310b202dc07182411b9205b40c480210b0628fa42cc09f0ffa31c46df83c5076634b2416c85910aa18844244807900e2264416882104f6208a416c28d050220b224ac50309291d661fc8c070eb21a92742cc8500c13a0e4a18869086a2562740c10900dd36060138d809cff140455f4123824631e273ec37d169d2c2e1cb8b0a9cf7166427a4e7982922d1273bccd30d8e2fc273ac50106da3352739c4d10a9939c635f86bd0cba2dec5904e6f99ba000470a4e6d83b60af202cc0590041224e0ed84ad112539ae148827f11dd39a60118cb299cf1afc67386bc9ccf0db463b483990720a144164cfb86da31ac2f18528800f001c0058cfa8c0f192c32385930c0e0902215c74b0855123e24784ce937b26f46ee4d118046359a4e6c4ab1a211b3e011822d005a)))) (q (q (ReplayFast.packedGroup 6 0xd7400e81010eda09f41168a6901e205543a2428f8c5a1eda122c28f0556091439e816715820acc76d862d083e1eda159c28f0556091439e8ac10566107c15bc5d50f750ace14782b182ce3b6c56042af862a1612147c2b10556091439e801315820abc20f828f056d0abe157816700262b0418a801f18b212cc0c442b1855e2b0439e82b102ce004c18a801f056612ce2bb87d70965175631687cc89df13bc3df86230f7513be31686250fb10ade3ea86250f6d0ac6122831506261752122c167048a1df2155c1670ef909161558244855f2fbc3c642ab9582004c55e85bf156d091639e80131582007c12282ab0be20adc15c818b0afa387c2f542ab848a1cf456087c502c21ef2122c2ab00260c541578577048a12ca157c01f18b206245f7879085571cf4009801f0be215d415b82b903160c5425984ef1b51059e0b4815f02ce004c560835d003a055c0b18b99017631c45e587b70e7a1dac3a180f114ee29a451f85c10fa216a462c87d50c421f320b3c167044a0c0400982430ead059e15582af05622b0400e80bb0182059c4e08e92843308642a7464f85b239022b9c16300c108961a682248a23279c75f8aa2893f1f0c28887d084b7220c3e142439d862af2009cee115760d7c1a68013044712b42934013802606941118c1a844b057c03a4223844635fc722822305622eb400981a50a423b84286831506aa0c4427a825b09aa32a416c8de71da2090c3b187c30ae6127c36e864f0449096e11182b11c8a0d7c1a6831500320d5400e82db0b523b44186825b0dce304405f4c1b803e363a111c2230ef92dbe0788a68848b13b43c84223848a088c1758ac106be0d3429387d79ab23b6a3e2c62b0c5a1f5a122cac104460bac76d8ba5178e1ba400e80be84473b847228ac104462bbc61382f11601088e5608223048a160470f8a3e848b004c0d282448ecb0f7c3d34245803e12b40c440139a36004c111c57506be0d3418a831300320d5400e8c590e221b9c6e640139836346c0098ee31dc21434560835f069a0c5418983111ac237fc5b782e50a5613d466c855102fa088c31687b7088e1eac1ef87870f39088e3e287c90eda1d94245824504f215cc1114dff958237fc60d4d6198362b046ff8d1b1dc60c4c2d48be09837306c3be47878afe1e1a68dcee71dc5126e3ec861f0fad004e009874e836b188c3ea40138eba06d4613801281070b9c0fe401398363b8c7228ac100260d547728d61116e020c774849b0fae18b431187bd1a361f6a24dcac1093618a430f8d1b0fb13ba656087810efe186c31387831a361dda6b0c35f069a13bc29348b7946222dc54b4ae5958e2eec16f8b98836b3b8c60d8e4515820d340da81dd023a01d20dac1bf036a0704774808b0efa0d7c256834d0a5605f40e381c106aa0074572854d09d6335c0b0816501752b9657282f1152d2b965728b05134e358451e4ee980260d5404d814301053b9e256835f069a149a772c35f069a0d542a684e50a4d306e3a78ee3183605f400e816302be02ea60dc35f069a306a24dc6290c561eea111c49b0dba193c1114ee39dc22aea5d6c23717593b7676e87cc9dc3135c1af834d176e1f342c58ac09dbf16a451f4edd89ba1d3a76dc7d10f9a18a43be4e938f6e1f4431387cc9c8b02641888095066a1e3271bc40514bd387e2d48dff8faa188c3e64d5989da1e32656c10914d13206105878d17ab13c43a746538356194a3d0c4ed03111e6e0b280bc8f2f1e6c3d0872186260c441f783e30e4234ac3cb4bb98afa12ca5cdc313003a039c6ac495b873201ac2018e92929b038c615494182ee008241cc03b1c8920ce41c8279052220ca49dc06d07fe399a48fc113028217ea47ec5ff0b75238e280838f0a9d029e0538c80919b108c05c8428917b030c6ff80ba913312b44f7486b845a076c08f8e1e908b29fc3638cd2814f029c6a144cd863a13323f7cecf178a152231fc63f16991f862008d428f2b100c6a147939562072455046a9919a234431088c48d1f0bc4458456d847613445d444db8af62ee405f442189b62532179c03b03421342163cce31c6e1ada03ec1cd00fa07940008b9a851f16a42ba86330bd909362108c10800f001c6ee42318fc20fac1f788bc814701b401b80a2819f0ecc1e240b592b602d447e89490f2625241f480b7127502d64ad8949123e18b405a856d049a033c111868f0461033e4ad891f129202d42b6824d04461a3c3548203123e02d4316824d059a0bcc43582c70596238c0408bd5019d02d6147884507de0fa43f780b51275086e12c821b06191e4e1f787ee819f1e543c983e907de0f8c49d87ef12821d4c06783b10156320c120889919593b6633280729daf320c1954ed597561f9a643cc8701053b4e00a80ba826f03c406281369da3094c155830c9d9f15240cf854e9d9b24644ab827f121534d624884d1062a00822aac5bf08e234d2251c5010a91014e1e083c300a5127e24f8555094522de0f28abe916722cc45b4e4b86da28fc4e38b909a93177c11681db1a9135c60ed852898ff17a46b88c7f1c953b2e11681db058934d669a896e9d93259c4b4862912411f2e24287ca91af235c5de4d3782ca01825fec46712dd27361bc846b12dd25c60e68cb292df2ff469b4927860a0bba46bc9cd19811a665bd84fd0d32002c5c348d58716) (q (ReplayFast.packedGroup 6 0x12ee0098ca68943004c5c6449f80262dc21b3c01306cd0f960098b668043004c01043e183b630821eec22d11250cc6039865d0d7e0cc2133c26709fd0d7e37786bc86bb0eec6a1434d85b618dc66c433186ee33c218dc3f919910c561788212862704344ee43118aba102a16ac53d04a2352a157c5cb18850a76009809f0041096e0878b8484a3065c2728bc4848f04d41c3810916f908961db83b918ee25da0d3c583034d068e5c28b9908123af20cdc4e917e5064e009819b034200820b3c01305ca0662080ce5f174633fa06bc0130d1a3ad4309409386ee0c6a00fccff178a397a00ec30f07e6294200cc0390345004e009801d00321e3418883ad0666163c1898787003e00643c681670e5e0f843ce401f8026006418883130f5611fc1e940198126007400980190b1e035c00f87ab0f6e0f941ee872f016e1e7206bc01306260c441e9878301ad00663c6835f06ba0d3400c83110666025c69e4093803a1e34188805f09e60ce200fc01d0f1a007c3d0401d8f1a0d7c1a683110202064c049801d075a149c2718332803b064c00e864b0025064e3cb8100803b004c00e8c7b02010076080874502be0072080c78d062a04041d68193066201741128bb50d95089608081930f1a0cc402f825b1575064e18882470f1a024c275819281271e3408083ad01261f243d8831306221d1c1f78d2b0e55064e08083ad003e138c0c9818882031e3418883330126127c02f82250202138c3e342258f1a004c1888335032612140b08b9a83270d741a68765044a1e02049c0930f2e024c0c98ee71575091e19c878c8127024c55e4193855e1e9c0bf8edc803b1e34009801d018202ec0b3822502c6192a049c4b504a21f340498757030605fc76e874f03261d8c0098619193a1c0c33e86fd0e1e1b7c24b82470e860a742de85170dda1a2416a877d0eba09e42a842d5896a004c30c82eb0c6e083c3ea853505aa155c25d429d8ec61f44399829d02be1cf224fc7710f19122e0438a3c86ab021c5244251855e024c00986190f9a1f0c3ab848b0ad20d543a782511b090d562b480130c3205f43b18c9d04a31c0c36d84a0844b004c189857f0b9a0f120d6c2170a99024e0e381ad04a2024c24f8abc812706b415781c704a212d404984f5157a08940dd8a96844b072c1128aa2855f12d426c4093838e1e340098315003e0c4c1888b33183a2c040e581cf15de28246bd8093066d09461af834d0a5506b60e3835f069a06b429681ad00260c4c2e58d42835b1c840d281c7003e1f346a581ac844b004c18a8313183906b60e38721034a36a43c881930026186412881ad0cfe1c142c6856b0ace08943b6879d016e1d641aa4225838e1e8c2c38cc70a2106b60e381a5055e06b46408b03044a1df2390c7ad0eee1ea40e3878d002618643a784f10e421f323bbc78d17aa1dda3d6c1c70f4d1ea60e387910f4f0d7c1a6852d0f2f31ec009479189ae071c3c6835f06ba0d3400c82af00be34f23aec75d0ef917362e68a3e8f0f12141e247838c0228fa3aec2090eb9103e14b840e8e871d3c3a187c68f0302e4214858682cf0eb40b3477f832a15323b2c31306221d943cb86cb0f760f7469587ac8eef0c545dc477380be08740e2477186220cd20b3c31102cd0abe1578da88edb15f476f44eb862a0c44275476b8b5215d461c45518aa21daa3b2c6cb0f2e35bc1f487648eb30c4c3c3475385022aaa29ac7d50a6a1f1a3a3c7b107c61ea22c3c3130b0e0f123a2c35f069a149c0c1852c8e87064c73247338fa21d8c148877c89b31f343e384d90f851c9e54d81e5146913ae0cb84eb09a11c8e11c823f03891b2e3cb86cb07da0fac3dd46cb8e4e1b2c399435581ae0d543a187a707de1eb21aac7270e660f8c39140d786ba0c4c1aa831107a60f5c06b84588e870f9c1f287ba85ab14d416a47218fa20d7c1a6852d0eae0abc3b1829b048d1b761b08c088d970fa439046bb813a2532326c1270f9518fe1898c908bdb0b6c49f45d588ee35f22e3c3711985161614a8860851f186414744ef871e335a259c1f30b8d126e0228d68870715d431f4269876e09a21c0c3930d750ade1c18eb0856700fc4cd42b1847238aa155c35119350a8e1b68ea8851f0e7c5b1424588ee1d620dac30f0701059e02e833482ab0b5c12982a30619037e32680de8203007c0c440138202004c1228105003a03044e080ba82033164009c16715823b6c080824502aa004c56082b71dbe0aac2c084b282ab0554158410182ce2b0476d816702aa1dfa009c1671582004c3bf87830c361e04080858502ce004c080877f15821e0c30d878105660914082801d1ab50406560816700261dfc3c1861b02021e02009cac1036a2b0414781670566091400982ab045a12ca155c245020a00741554013848a0414009801d055617c2159c4ef0d950a3e24d86290c461f6a0aac28f0203004c153824502ce2b04080822d0be104062c08edf003a041408087830c421ddc20d80bd02ca1dda080c5811dbe0074082835d0202188c2778771083602f411682b302aa1d1a147c245020a059c560801d0622030405d87530b0a106c147877307c61dda2c2c2450967041400e80c10afe0c4c1e242b384fa2dba155c41b01822b0412281670efe0adc20d8013054e041400e82ab01790a9e2c085af054e17b2155c2b7020a) (ReplayFast.packedGroup 6 0x2dcc08286ce825307247624067820e3b62029cab700ce014c0e9872f00c619fc08283770d5d014e02980630cfe1cbc344810914ca101409440678e5e014c03183f10cfd014e031872f00461ccc044805280c7018c4cc405380c61cbc029806715d62bfc4d781c91969019e397805300ce018c08689a71bd6122a033c67f00a6018c39789a5135e269c0e4833080a7018c397805300ce0c5c084819900461cac18c80dd08da226a18bc72f00a61c24031872f06ee17ec4d2406795d61cac4d74053862e2adc08280630e5e014c1bb81090332008c3838067165a090c39e47078e5e0ddc0ed86af9b0e1b3a0ccc98f132601ac09e8c4d013e36fc1ab80fb01c203a40cc8c86862f018c1cf8317066a19fc4d789b508da076c116811f107a05a40b282c50bca22f233fc7090e5d169605284f28693074c71a4063812a018a18cc10d02121d5a031ca970eb2000c397837700c600cc1a485a50cfe3a3c38386bd16f61abc650831902620f1c6908713020e29cc5108a788e272c145108aaa8b4b1cbc2d283f115fe3a3c0838b23080a29c21f8ce8f09150d2604380e700061cbc1bb8dbf157e297c1a4870707e22adc35e84790e251a0e116811f017519fe00185a58d061cba001c09500062a5a096c12d18fd000e0018cd30d7a2dec53f875880070254001453d820a04340848a5d18c6159207bc11f0a7a08b40738a5480072af407b80028a8f0f0421243dd81ce1692001c0031579019e084840514ed000e54b80030eb22adc3978e8f07ba019c245c10d02123abc55540678e5e0ddc0338aa2882b0724551425b83922aa2001cabd000603de54b87070d7a2dec35780f7196e32841e38131157e288420a40f784b61cbc1bb8317091632cc76c8001010e28f40838547145a03dc523448b8392122a12dc5e9024e076c073822d10d602ec162809d01270be46e44003957a1d6455d8a9700661cbc3838e7f1a1e024c35e81e1096a2dec6508abf156e04c40018a5f1732096c07383571b7e19fa3aec0e71b7d1d660438a308eaf29943a7cdbf15291d1e2f48d7084431824110474583b634c23a1c609179d19f61b6867c8ddb0f0409089868d8f118c713467587ea37ba2d3c5050dd912de2818de0861f1b1c68f42d1832634d2133c3b707a505063ef805f0fd503de6ca81150281000e1bb81090006019e0e48ed880071c1c35f86750cba0ddc187810907ea019c74080010006024c07980f7096e169c16882668e7b118c5ff4713872e1c4a338cc2f0ce11cce5228deb197e291c74084051459169618d86a5024239840a283d68adf021c525440f87f208360908bbc836b172c322406389fa07340318377006629fc0f28bf70cd219b429d8e710cba2fd40da8c0f074e01cc6ee85a5041e083430e856f081d1cbe02989e68e570ddc390c02312e11c3e2808b0a8d13008c1bb8d4d0e0e32cc35e82050fe51a0e1bb85fb839a3b620a0ce8b08f205042fd80d31d6510f61f9846313860ea21afc5090d0504ae1af83a880a710f4387802d0d12023c0428053025637c451d412b8d1210f4029808f02533a3c57640538252023c66381c702560dbc23c8a5700a616f44de8af2887b1a2421e808f15e11c3e046808f132e1a2609483770e1e348409883a50d7a2dec3578ca10d1202142028ce3148d1c3e37e870f005a080c09483770e0e337435e8b7b0d5e32846728131078e01dc52f88b71a3e288455c470f8e1e0234042898c8e1f0ddc1d286bd0d5e348c1e38b7b194204c40198cdd03ca04a4046870f132231144cf470f944226da344c08d133110f6756812887e328c452f843d157104a637e8ab7011a023c1f88ea7152e2af438386bd0d5e1afc5fa8033012612d468781e1199e2afc4cc812906960d44634412982522a8c34584fb1d1a338c55c43f1811e0fc41bb8a9d0d120e9435e8b7b14fe2b7a344c3f106ee3a3c1d28377061e1afc35e8b7b0d5e2b5467981e1096a2b742028e8d0d122982208cdf319490fc61f88d39157a02342084705869e0d2c306814b08b9104637e8ab707e226641bb83a50d7a1abc67984b516f6328409886c10cae1afc3648411082b3a3c55c4411880a2f6c52f8ac107ea11c42df8411082a0efc0858dc115451c0e09d8e208dfb02145184509872e1422376c40306cd0fc61f886ed011a2682376c3f1011a021404786ec87e3023c37e8abf010a0c3c3818cbd19a61af45bd86bf0e0a28e40328ca1036a04c453283f117311c1666986bd16f629fc5184703948a334c35e8b7b17e22baa37ecea7010a023c5718a9f1cee28da376c997108a263236fc20511b91b6e0ed8d9a8233027c7098b1f0fca36cc1d981188d970b9c654468989f6019a33fcb1f0aa51426201850906cd014e1cb83f906de01a427285090256014c4b9467d8a02310233cc0a3048117360fb854a8b5732ac07e458d873a0d9a2c3c50b06cd15ae1cb84e90ad1125625e84948ad30e5c5c7836680cf019c65841d783ae174c66d4567816e0622227c36116ed1116222844f0c91004e00989408147004c05145578026256a28cc0130a3115460098678883b004c20e40d5802603520ccc0130331036600980d880b3004c02c40c9802603222a0c0131b1514d60098b908647004c19144ff802639d2279c013191113ae009854089d3004c2d544e58026335226cc0131945))) (q (ReplayFast.packedGroup 6 0x1dfe10d8309182e1abe5ba877e810314341c980431d56026c0ab815901020524654871d0c961abc351878f0f0a1ea63d487d514551ea6086810715251e3e3258ab10f0b11ac764471d8afe2f02357c64b14522ac40aec8331052208c41582c91041032e04e8d1701c6032c06d4043872607540ae80430f5a1f343de44d9867a397a021c15d012a010c0ea87c90d9e08bc1158c830d5e02e438e822b19060754623835309b205cc19e857b0e7733fc58e46af872605741158c830d9e07543e4809500862a9c75587a9017a1b2c17486af0e7613ca357c22b190607543e48c4706a600840b987cb16390ba654186af143905760218aa7072607540ae81f105f632a43028b1f0c161834403815b02c20ba45e88b6305350ba6294824d118d057604a81d502ba12c417446cf92a21b3a174c7df0f92057c0a8815b0f8a02fc0db8e5b19061d0a0aec1d5012a1f7c3e4852912a606340d88e5b16aa231c2bf81510e8503f636c80fc80870e4c0ea809505d212c4021815d015a02e40c080b304561eb4641871d89e60cf42cd878f0e3a0fb43c2415d80860ba425883930a020754755815d046a07c45d487ad1952056c0b081750c0a182c2cb8d4317a202846b980bf0042069c19087e682bb010c17480950726075475587c90fe60c1c0ae8c830fc11fce0ea839300861f2417484b1012a3aac3e281b70362320c5aa87e1817e1ff43e8c1a70b091f161c9821f030a05440ad80111c9e1b2c1328e3b0e8736d406d46cb9d6e1612021c2e9072607543f0817b030208ac3d68c830f9200846b980430d9632a438787428d970e4c0f78e3b028a1f12021c2e90fc205ec0ea839303021eb43e4822b190600846b980430616058c5e787fd0179010e17487e102f607541c981810f5a1f241158c83004235cc2de80950086022410f81e103de38ec5aa87c51a2e1044365815906560efc4af85450c921cec3e886a28fc302541c981d50fc21f7c0f8860d19511fae28f8bd109d2005c0c247e1812a0e4c0ea87df03e232a417d8605163e182c4038d4315562ac4050846b01760cf40b289428fbf1f2405d833d0d9f0e045aa42e980860754623852906a62eec3678dbb05d21f242e487df04810ba60f8814b05d11f7e5aa87768f63180c23f86488d9f075429483930f621f7c0f887cd1952056c0c589890c0a1b3a3efc7b103aa36ec62383530a52025475587c91906172426c824116aa054406d83cf067a1f644c4822f0aca172c5b187db82c2250a3ecc57f1b691f5e4b589670c4624823d8c1d50a520e4c3a887cd0f611f5608589e08fa30de409886c713161f443ea83a308d62a4c0838a2a8fab1af45bd8d8114891f467118a408f9b07c4654860517991ec61c981d51b76311c1a980950f921f1c2e487b08f97201442888548ea337543a847198726152418f845c87cf1cfc39b83e70e311f26007801b013a396c0c2822b048238ec54447c78b921f161208c831a2e0c9c657833c8ea302ec4a9818d018206e43a88585867a0c9a021c405008503363db80cd0b0a23dc14089088f8736d45a947bf813e1ea405387fd0181010e04a8042852b210c406829510691ef60c0852885371ef414d88ff051a249214dc29b052a23ca3dec89f11920a44457404387260754755809f021e010c72381f1027e12c408c8ca88f5b07c43d647bb9312351451747b785d623c406647b1867a1b2a021c09f03aa1ea406080bb067a1d4419380110086396c0c247ad99520b6c10f46cb87261eb40f886ca8f5b36843d5cc8316a51ea604f806d045e08ac36c8c9718fa320c27985288f4f179429745b98b7209ba3d1c3bf0d8f1b1c1d447a1963e1d9c13744578296183422b4045808a0c623c6c78d10ed1e7618c823f07aa2a3a3cbc2e719b11e4636c8c768f1b222430f888a8dc3010437047878cbe195c6834783867a2d4a3c0c0231c2910fe1bc843f07450f1e1e3843a8efb02bc37144278786109a3bbc14518551dc62bb859a8edb2a3c120476587261404158814507a2131c2a28c2b08ba00541a78a910bca15a23b1cbc50a951d5e11c83d48e8b08b408f80e112c11cf618081d51c9a177c0c08d9d03b614043a285df0fde0b1415e85ff1b451b1e35f86c90d8d1cce6d28b0c8e5f0354120472b9446029401047138bbe249a384c1db1b4d1c1e29284e9179d1bce0738b3d021e17d409f88588d9f16a460846af8216276a33fc0330cfd1a861b6853507fa19f425484b11c95105e08484168d2f12b4346c1db0d06006c355468982961bca2b4c5090ad119fe7088c4485ab124416a467b805a2ad231ac02d15a51506459820b12623a54499448b8142027c20543f1911e0d9a14ec06d05390dde31a8cd8866317dc62943199d3e153218bc1390d190c4618885ee856705bc03582b31c0606242a080ad01621042169c39b00d613a45e785ef0ab615d40f58be506721ab20f5c18909220f620c8c5350aae1f8209cc23b178a2ea2031c1db1715014e0848990805b2fec029806306ee0e943978c25004600b41bb86bd0d822dec32b8ad5194204e4026820503220314169867b049e1a5c66881ea80a71cbc0318023197e014a0ccc39b1d3a14d2029c053011228c2029c0630e5e2dcc0298199062e28e454a81070d42299218bc0630e5e1054612419986ee066432b8cde8333018c3978c25038e) (q (ReplayFast.packedGroup 6 0x1d2e03687908e8718dc146472995a22d4a142c14304b7241c47a82851259081e323864b0c0a3012057caa704b602ba0c7cb63031d08161038817040a1ffa103c207103a18a440f44db89b62434475828b11f51c961c982e31b851bbe58f876704d90b2640a880910260b2440546bb9bc625a22b8c8431c3a20d226dc843105e0a14412427f90662084415827f10450fb63cc87b907da1c920d7c803109a212c4278847035e206a24ec0b11a310a5614a878511660a7c149891c88072d8c39d42e98f2627ca0c7c1b5031d0a6e556885d10be216a126c4031bb506d64698c6f12da187c491418f85362ac207ec09f01f902063bc82790ec1003e00783930a02063c01d8ba90102039c0b081b5015a02e417480610af638620dac081001e00ec2808393031e0b8c0b0823d036a017c5a9824d07620f543ec860d1c02149a21fce8311f21d4c485424d801e00ec0da805f16a602040218393031e058411a87c501ce02fc568860d110a16744a1893907d225520dac0810086003c01d85010726063c0b082350f8a039c5d4810500c20634694831f038e0efc3fe895f08ae1e840578bb116c6093439d418f801e00ec0408105072614040218eab0a1a06d4117822b015a02e405982e901aa01842bd808702a2058414884cb1d9e0f642d4818f0aca323421f429180760e4c18c831f0ce1063e299818f0b92132c3e08571093a1ca41f587ae836b06d4007808701ce0204021815f05221aec6e481891a5205b40fb82410e1e38e2148c08102c2057c1c9800f010e039c01d80431d560a440d9805f03ee2d4c6548ad11b9202fc26d83cf0ffa04dc3094291810205840af81b5072614040078087021e09b4073803b020a010c030818d031234a40e3801b02da0efc05781f7063232a418f867104ca1dac39d874305221d2c039865b15da29943778a388e97304c20989f884b72a54555841304b51d0e5748291852224543a1827912591d0e47b88750412236a148c291050a09fc47a42918e860a44483474391d221cc10488d88e771cec46189108e771cec148828512091cee476827f11e5167e4808979050a244a057caa715560de42098ed913fd003e1c985010086003c1718dc30135003e0218081001e08bc11580ad017202cc641857b015d0356293852906a6004a057c3931d56026c0b0806b187a16140098c93079e14a41e88565067a172c5b18945126e0fb43f4400f80860e4c28086cf0d8e003c3e780d51a51003e040810f04da1b3c0da800f015e167a363c23702da032c0c4459f877e0e4c28080430136057c0b0806b008230f401085fd0a8a192436381710a5638042cf46c78bfa1514020826519261d0c19e857f19fe25f4570459f8c9214a42de859f154e2a6c56c86a90d5f07244f5459f8c92167c357827b11ea0a0448346af914222a413c88b08b3f2a545558ab10d8e1aa412dc25b13fd003e040810f0d9e02fc694800f0a020e4c02180cb04b209b4755809b02c230f42c2859f0a9219245b586af154e2a6c56c86cb85e22462357c1610c921abc47c890b04f22462357cab108e61f6a2cfc5450bf9053e6d0814f08a23b3a146cecf03ee153a13dc28d04f623ba217c141154d06d60a88080828739ac4818279122905063c78aaa826f192c2ff8c4281ab1f3c64286ca81030e4c2808eab010208bc06a82e302861abc05080b1015215942cf860b0a9e0b6416e816b0af606d439d81a502fa017c3a58489085e22e448c890b10d2050414981368e971f7442083ed10751cee00a8393175232ac18f84890e0a15a2357c081072614040a1803b01aa0b8c6e1822b045e010c75580fd05d215ec0738061017a0efc1e283b306521abc35187c501c60e8e1bc82e302d6117c24483a30c0a191435e854f0b7a2dec0f086c7148a31cc53846af8f9610fe58e8b2b08262c92174c17302fa00841a9852a82870354280839305c6370c021809a81ab0204115822f0726140475580d5013a02841208565151e3b3c3048ad081ab02041c985010456010c0a180d501ce320c37980870af608bc05e83bf0ffa36d45478671150e07dc098814502ae056465485f70c26192c2de82e90d46038c1fbc6c708ce10fc1fb8a7085d31f2c4248ad308ce2d82071c2e9154d03561158c83045e05cc6e4817d01c6372c2958353013a03543a1415d84820cf41c0414380860204115809b01cb0e4c28080e5013a090464984cb0a99039603585c902861f1a065c7230d5e0712040c0430102032c3de8393089a1cea065c0430726140406580e50e4602045538eab0a1a1b3c7248ed30176030c174800f00360284365826d03161dfc0ae85250afe13a42b240e583121b3c52a40cb81ca372401d80ca81cb062400d816d01762a14072473b990a06246ec833d0d961cea040c3930a02010c04082e30e961ef607380bb0036062402f87bc8f8b0bf46f382db19511ef607380c31da6392401d83930a022ea42868b531d6e1ff43ec83230f42149c306834f0a9e1b5416c897d15621ea40ae474b846a08ec0e28c8510c6026a194c39305c6183438c42e385ce0b8c2a740818102062c00d816d171102061c9850100861b3c72480bb018609b4007801b013a02840c48dc90d961dfc040809b168a1d2c19e832916a615143ec883f12fa1e163d48ab08e970e4c3d8874b0b0902061c986cb0101) (ReplayFast.packedGroup 6 0x3ae5cf80ea83af03440078353069e147c10c81d70962076c75585010e262e7c0758169044e06040b082c4844f00ec0b0816502b20b1416080610e3213cc3f28329088e02943b640eb837a089c17f80ea83af034410c800f069e0d4c1c98713012a1a240eb8b9f0c12350c1e58a8f08aa30bc13c81451b92090417f8264844b259c3a989688433003c068835300760e4c0e2849f15a2017c19341c581ce21aa0aec921118a082c44340eb81d60992068c219001e0574068833d0702071436d4219801e057406882370e122ecc346415d81a20864007815d024610020aec22504320e4c280851f08ca193c2c2815d0a81161617f800e88cb0e4c280851f069e089410c846502ba11742a0cc830b091176171860d08b905761c98501088e0f2c0ae854f1a860b741264465801e147c0ed822705ad089600781db0a020894295800f0246089406882190803064404d435d88021e520aec3d102b90aee5e38ba703190896007822504320d3c0ed8eab072614a42f285d30aca0f2c547845508ae0514120822712a6161213cc22702f61cba112c00f01a208641a7839303ae18343048d4307962a3c22a814504820bfc007821901a2075c30686091a860f2c5478393069e11540a28241044e33ac28f81db1c7d075e1a783930a023b3c700854f18622fa2068c219001e3aac1c9850101a2075c6238d4309620f2c2b4800d0b09034610c800f03b63aac112852901a217942e9856507961c1419e87aa844b0864112800f0a3e076c1c982791952394c0c0827a84f30c040ed81f102c205941628765044e38ea112c00f04321404755822503ae311c6a184b1079615a40068782844b003c10c834f0726076c75582250a5203442f285d30aca0f2c547845508ae2d72112c51f1b6d086610c82bb001e076c13c8e8907261404112852f0ba60ab46af835d0319089600782190576076c13c8e891d560e4c28084b108ca174c1568d5f0d9e06142a485650022005c112858488cb003c13c83a383b6336a1aec25905c1086615d800f03b609e474483930a02075c6af8218857709e400781db0a0214ac15d800f03b609e41d184b108ca0d742e9840b077608b408f872488cb09e415d850114b20fde29a806901350e8e00781db1d5614040368c77080e102436c8d430f4d0d7600781db045a0b5e08f82c48577003c0ed82791d12122475583930a0209e462384b10e96345400781d703b63a2416b810506ba153c0f8827505750d760ed8cd90d262f9c3d642d784f2311c00781d71a86076c74480a10d06047c4a88b6310790b3e5e38bf3031906d645981b5059e0b5c2a0820b18de189c49a42e1889a1c8c0e28b75032a154a089c1db058a0af40c6872304be044c22682750ac2346216bc2d708ca11c457c42d795f611ac57b429196c63b2213dc301057a0b842da83010e6509e6007811f04f2003c11681db0726179428f86ab0ea2006c392427987261404007822d03b614a416284b104f21b3c3b34279801e076c11682c505860b5c3ef400f9d4e003a0a0c27b12310396456889d04f2229a056c03b00420d7463b40439c321522007c0ad01ca003c0218141007605ec14e83930456060c280864f0dde0c343b080870e850506056800f096202ce0b180af82be22f2056c0af01ca003c0c0857b007605ec1c98183008614040a080b3015a02e4030802102c21b8c5c083ed063e08c42a482e90c062ad4233846d1645050600780e5007602bc280839302f60a7437781410a3e0a445e884e90ffa00544c34291801e039401d80af030214041c9817b053a1bbc0a085bd0af608ac25880430b96350c050802100d6039c3d880bd00c20efc6da8a8f07ce038c35183a3052207dc0988ca90bee0fda0a0c22b0306140466d8a9106a613cc050809d1a8609342dd8ad10c161db2057c1410efe003c0218393021e0584057875f0a3e1fac5e88acb09d22e0417487548ebf0e4c00785010dde03345538ab1173e11cc76440af81ca039c0a08393001e02bc2e58d43007612c405080bf076636d428c8327002e017c0c240af8efe058408780e501ce0504082800f00860bbc32382710bfe03346a180a1017e0efc05741418efe04141c980e50076003c021850102f2148c290829d0dde039c0a881610ebe2e7c201824d09623aac1c985010ad20d8c0a08d428807100c217475f85de191c2ff8d43014202fc01083bf015e0206040875e8eff003c07284b101ce22f23b3cdc50e4b030419e80bb07022ecc0c280110f8505061e5845481cb03940af81408ad702b46e241f3963e0a320a0c0430136010403580e5001e050405684f2828314041c980430136039408786ef03e60104035815b001e15ac06681408ad70e4c28084b11d56147c28c856b09d2122c3e880be82832a9c28083930086026c072810f0dde07cc392815b02c2003c3b38989017e061405080cb04c2350c12681408ecf003c28083930086026c072810f0dde01040828eab077e1f4412680ae83e703940af80e5001e0e4c28085230a42060c0bc817f0086026c0b0815b00d6010461e87250a6a064401081f30916027412085b304ca191c5db47618a020e4c3278cdb15220d4c115850119060c3427980a111fa350a367c44d04b2032a072c5010086026c392800f09620394367822b11791aee5588de30d76259c3a9c61b12d5))))) (q (q (q (ReplayFast.packedGroup 6 0x5a45fc8bad01fe28a42cf8bc501c60a3c61184dd12c9096e178825a833b035c043800f00221a4c06b819d02be0b6c0b1828904f30ccc13c4199978a0662144c181058628ca13ccd0100c2094c540419d801e0ccc0ce417b82f62a620cec67b001e0044349824d01ae08e40c08cdb095235b401c82f3033314041a5831882f707244f440af8776159201bc7ef0a960e6c0fb4011801e0ccc007824d0cf62e7c00881db02fe2c6c58a897d175a007a008c24d001e035c5cf84b10cf600440c0805b015e0b5c57e83e505ee09e40b08570802319ec007824d01ae2e7c25884a9002205ec0af815702d2058c1298155195601846808e13006e067417c828907ca038c351846b036905ee33d800f049a035c5cf84b1095205ec57e83e5033209e436c815902c205942d543e594361e4c213417b81ae2e7c008817b1a9500460c2801100c2058c0ad82c5031d044e280834b0fdd035e0898ead06da140406b852685c332142144113801e0cec0894295942a11ac508411382260f9414a800f0cf60b8416d852903b6086c22442e18226140414a85c702d20f94007867b05c2071c0ed842716c606d2170c113049a140414a85c702ae026c1708baf031a2a2c129886306190b860b1868c82270f9414a800f049a19ec08982e1088e05f4224ccff1629111e28085c701360e6c0078447007e01fc642844d0c26157c739444783b6071c349809b0736003c33d842908273b3421742e1852a14a2089c24d0a020a542e3809b07360f94007867b0226104c1708447038e109c244827885c30954170444780d6003c33d8c5515163b04701887f1591104e1168113849a140414a85c701360f94007867b0226104c0e383d3084e09e40b084db15f9109e59f8b4714362d242138ab08853026c0b08d4109b607841ef441382260f940c7c489031d044e1268501052a171c04d839b07ca003c33d81db058a0634082816105c2044c13c83bf167e2d1c2098b4887cb003c19d8bab049a0a541f285010b8e026c1cd800f085215642ad856d0c2510a621485010b8e026c0e38bc70d2639b41cd800f0cf6165c11b82350c26157c268854d03c23b341ef4429978e0b3c0c68559089a184a213c10d06f23b621f2c24d052a07d21efcb0913fa2a545ce89a883eb14042e3809b0736003c2a48ecf0a9e13443e781f505650f4e1cd85010a52152476781db09a2157c3d0429581ae0dc40ee8cda84f302d40da8c6f123506d64a489470c3625120ccc29502c206d206bc67b001e093458a8199066e140404d806b073604e43f780d70a460f4c367801f04f22eb21e9c00f0a0236743f786930cf60cdc73183cf9d9a2bf215ec1610fcd08e615e80cd15f90666126850103320dc40ee852c8333003c56185010472148c0cc809a847312c45a68bc7001e19ec2808d9d0fde1a4c11c424d812a093211cc081047109360ea8d9d001e140429487ef0272184c2b08d1506da0cdc2448b9f0ffa2d8c1e98937128a0f7c49e4239857a2bf209bc0d907b502065e38b4d0199003e00780810726130425185a90a022ea42568eab026e0ac430189cb09ea31642ba8c851a76159209bc3930a0213045d484a3095a316c7558cd906ee35dc31b8df7026e06fc4e583cf1dad02060078501095a149c1a983930982128c5d48eab01020ac43018609139613d462c8d27190a0cac1e585c90b2102060078501095a149c1a98c21072613042518c8f17523aac04085ff01a20c64106ca8f15a21722068c4c107260104259832b15a20f9427a85930b1e09041e7856481030e4c2608ba90c2615842ac879d072613045d4804109660cac4528ad104720f9473d400f801e020427f80d10ba2178c00a83f91d5615941e08c8a81a3003c1b6808109fe005c00a80d112763aac2808d951bfa09b412683f908f2108c52b8dfd02b605443bb8a211b9223340d381888103003c7558081041a178c2e8856502be058c730420d801e02041b6820d076f057c0b48428841b003c0408eab138e057c0b484268103034400780810bc63aac2e88565076e005437640ad846e0c62040c00f01020edc1b1820c8103003c1b685010a4e12c41db80ad001e24ec1c985010b2a111c0c186ef0cce02045584447801e0fde1b68cda876f03441c9803b001e0db42808eab0dce29641fe83fb1a8619f429789c7076e0f9402f8728876f0ff41fd8d43076e08bc1fb440180e6041c53d43f7878616221dbc3fd07f6350c5e3859d0dd2062411b82350f750e8e6998dfd06190ca6327828c81a303441d1800f0a020db462383290bc6149a194c1dd001e0db475583288747003c280836d0a550ca64e382198a6a026a068c4b1001e3aac06889c7001e0db41fb8e6681a3003c19e836d1d560e4c2808d150f161b9a056c00f024e17a4765400f81a2003c05680f683af22ec3f140eb876e1b8a056c0d103ae003c0ed8e8901d6086405682f904f214040b1835d1b9229640a28015185502b604a80ad065206cc1c9803b010e14041ae8a59002a0e8c2e98d43079611743388449051902b675584b10e96076c19481750a0214b42e980ad06c61a2413a8e628653076c280835d14b20b0600b8d4a84f3058c4354219801e076c0eb8e8909120862113c03b070230bc0304219801e076c0eb8e8901a22d8c280852d0ba608640ba87b30159086600781c501a1) (q (ReplayFast.packedGroup 6 0x148c30686091a860bcc052c16304f101fe280807f0a4e01fc68a80110322029203fc14d06da003c19d8035175600441cb867b00fe33fc29481db0369081e0ea8528829b0534008800f022618246a18397006a01fc306836d069e0cec5d5867b040e08dc17f801f0369081e0a48397190e05a47218c92829b003c0088397006a01fc08986090a4612a41a7833b0cf602940cc81ef1ca6057c0ab816308aa069c06980bc814b004425484b1040e026a03fc5010d9e075410a81b118be14a201ac011072e003c28080350c06191c32287ef1d9e152423b857b09a2156c44687f70fea34a201fc0a50ac900d6280807f007e0044293852906a6095c01a814d0976003c03f803f066614a40ed85010a4e0db4007867b05b1095e33d800f0a0201fc2938529002200fc1a9836d03b609ec306833304ae0b6612d8cff036909ee29481d50a02149c1a78397001e3b3c2a4828d09a208f422e856307ad01fe007833300fe021c01f424d80220e5c280822b86ba0d9a103c50100d20dc42b441bd843e07bc0cccb9f0207007c58a407f80220e5c280800f0fde18246a18139007e01fc052c1bd0366372445f8a23185e0f3405280da80ff19ec007803f00220e5c280835d00fe148c1b38b1b173e199a03fc3970a0202543f786091a860d7409c8cdb03320d4c1158a231a0213cc0b281530772115201fc00f0676140403f85c7002200fc03584ff001e0e5c33d85270a520d3c0e381d503b606d408181a5089a1c8c0be80cb0d8e098435684d10ac6157c13781f30a8a37e40128ecd135231444fe41f38292373a081c67b001e01ac27f852903b606d467f8bc7020506d65a58b091686170c4ab41038cf6003c28085c70a5207540a481db038e149c1a78c85151a07841ef81b503b607540e385010b8e003c1cb867b18620f4c170407f802200fc00783970a021fbc3048d43020609442a6806b00fe028424f4103807e1404254806b002212c42b483710a4602241cb800f0fde18246a1835d027219ec0a48103001e140409c822b00d609ec64341039b8a040c13a8e6d058500fe007833b0a0207cc00883970a0200fc007817f04a2336c2a68371042e026a01fc501007e07ce2e380d70a5100fe01f81dd01af075404d403f973e336c1b8800f0cf6026c58a821f03de007a008c00f0666004201ecc851a4e0624168816d063100460f980110a02035c01f85270696193c1a9803d04ae081a0f9c03d010e003c0088501007e149c1a5824d066607ca126c2350c0a15b4322855b0b3507ce33d800f01ae07540ed8501007e149c57e834b06a600f40f9824d04af06f451184ba849b11241268257052b039c680424d9d0a056c26d421984760b6c16c8762807f004406b803d02fe00fc0078333040f0c2417e83ce807f003c199803e83eb20041de403f8cf6003c06b801103b62bf40c184b1007e06d4323403f890a05840b288bc807b035c0ed81d50022003c33d8501007a05fc226817d0a4e0d2c36780cb15fa0984322864b163e003c19b816109b500f600780d703b607540ee80110cf600f401f833715fa026c28085270696193c684830902be055c643807f192604ec13684db013a035201fc03d001e035c0ea81dd002219ec28084a90962148c19b809b00d60e6c35085350fde2c542d986d908160eec31d8e5f0326007a01ec67b001e004406b803d066e00fc2bd8448807f321400785010a4e0cdc1a581db03aa07740e3867b007e19143258b1f085100fe33d800f03b62bf419b803f036b2c7c766403f83aa07d201ec0d703aa077404d839b001e0cdc06b852302f200440ea81dd0cf614043f785ff1a8608641dd803d162a026c4008639007e007a01ec011001e14043f785ff1a86035c0c1817903aa07741d983bb0136200401e803f040e02fa06bc011001e14042948cdb1b3a04e406b8295049a0d4c08985ff1a86021c18481b503310936008852919b60d4c2808d9d001e04e408985ff1a860a5417980d70cf6021c58a8199049a192c199801f02ca08dc68041999a8e06621e7c1631a010bce0de81750e56372214ac0d7001e336c1b8867b066e0a54161c17b11710a566a4801084f7026c03f85a51925093612b81b58142288c27940d7812a003c008852919b6044c06b8b1f0cf60c2c19b83ce81af19ec00785010022336c58a830b066e3674294811302721cf413d8e2d03de15ec00f401180223ab433d800f0586076c57e801106da2b3412680d702d2057c1db8d9707fa0fec4408d43036a0a5412d829b020e11cc53e41b586662eac0da425b978e0ccc5d38ba51d090936126801106da140433d800f0586149c0ed818315ce2c6c5cf897d0d26096c55242c387ee004606b808d00210676179819d0f19004606b8087049a0b0c008867b001e076c58d8b1515fa109c0b4815f02c612cc26e82db1da2086c0f544dd88ca0a6a259cbc7169a15e406144278cf6003c0ed8b1b15fa0a2457382f1084e1a4c2598ec902c20a2e49688370516241a259cbc709121cea213c67b001e109c58d44659406043458844479a4e02ea213c5010a4e25f41a58549051a3b3c26882350ab6165a179c8cb115e187c46442c3802214a2144c28f161d067643886de81ef03dc1f2417b82f62a92008c24d001e19ec008819d038e076c0c18afd16362c543498ae705e2096c0af81571102) (ReplayFast.packedGroup 6 0xf60af8c78803f003c33d8011003e00f403584ff007e00dc044839b070614040438054803f004401e85e906da00dc00f84ff002e028462383a28143003c00883330149007e33d800f002200f42f4803706da007c6238bad0ba2357c1c185010a5602840548bdd0436152c11e8be50ac60f6c199805b02d21f9a054c3830666040a050cbad066e2ebc081401f801e004401e85d1006e357c2f48219003e2eb4110401f8cf6003c008803d0ba200dc6af85010fde0d6c1c180a9012a0cdc58a801f1cbe350c0508192807b00f4043867b001e004401e806b01ee04e406940f7807a021c007867b002200f401f80d3806e02241cd83830a02015619b8ac90d9e33fa01fc51f036900f601b800f0022015407b818b007e034c01f83970a02193c0de8ed1007a005c0c4403f872e140425484b10a421fbc09c8609002e2f44156803f0309062e07b809a8273140425484b10a3e15a207bc09500aa19ec0078011006e0e0c19b8b151cb2029628084a90962147c3c5856880ab003c008803700aa026c05280f701a706cc12c813903b63a4410d82db01a6152a09cc501031630cc156864f061903de052867b001e004401b805501360e0c0de81db175a2c541ec81eb09a202d62af8bce814b003c008803700aa026c10c80a504b209342e9830c814b003c00880370432015429080a50135015604a81d5006e19ec00780110a020cdc58a8055186603dc32782151c35015601b800f0022086466c80550153094410a854a80ab003c280867b002200dc10c8cd90fde0d6c2588b15066e07541c1801f1cbe0c0411f816d034207bc16885ef030a394c0548561093900de02a803719f1015605a800f00aa13fc199878a80ab065c0438197027202d41cb800f002214040f981b300aa076c18c80d397ca156c2af85ee80ab00dc0078139032e07cc0d9818b016a05cc280852b06a6003c02a802101a61c146c441f38cf6003c0088037016a0e5c09c819703e606f458d803d001a2e041998d36807b076c2808707007907ce2808bc317be08d4384876b0519065e09c867b001e0cdc04d8ac9001e004401b80b5040e33fc3568723089a065c5f282f50ac6156c2af85ef03b633344a983971bf215140f94207978e2f0c5ef85750e1206342f785250aad04e601b867b001e075409c81b91af606342488bc702830f6458a4139801e0cdc0ea80370cf6004458a80f717be1ab45f2855b0abe0b542f740f7831a2f1c67f40b581ee0774663803701ee31e40828371188e19ec0078011028216f409c80b5011a03da05ac71517be113466c80b482732cfc5a4843d168d02d619b8207016903de33d800f0022050401b850101ee0db4623825700d60e6c20e8acd010e2f7c19b844d19b204e212bc03701ee0db4623867b001e00442f48279028103de33d800f0022050401b825701ee076c2928b1504f2021c169427996362bf404d8ae705e2017c48c40f781ee021c33d800f0022095c566814117be113466c8489066e302c05ac945122e188c05a40f784ae050401b800f00221404619809b0366062c07b85810bde157c2d484d10a9103de0a0867b001e004401b82570ba626ec244809b17be03dc5b187d70f2e016c0b5418b986614040c584910631095e007814103720cdc2448b631285081e1448acc828300dc280814103630dc464a4141806e19ec00781b10282021c19b8448828306c40a08037001e19ec04d81bd03b62c6c57e8b1515ce0bc4494892b09be21e20dec501186614ac62a8a8b06a61a141688318836335e40084141806e07540c68bc700b100de00780110a0212a4258851f006e0e5c2b4806b028209442a68195063206e419b878a828319ec00780110a42140428f84a9096200dc2b48017030a2f1c1cb87ef0c120b042f7847917022c6a02cc00f0cf6087c04a81ef066e040a01bc00f006e09440c0867b002206c40a08521011a016410385d1049a06f402f8198837b1a4c16e854a833305ec0728afc827302d40cc87d680b3003c00881b1006e05d428085d3049a04e41ad81bd00b21a0a126c50119b209341ad87ee849b0bcc6a14037801e0ccc01b4221978a1732103c52115fa0f940bd868f15cd00de280800f0cf600440a08037040e088411d801f049908861038501001e19ec0088141006e06c4110824d96962bd43658b088443007c11b8294840f19ec0078011028214842808037162a0b5472f41b1801e004428f81b5028206c4226825119b22f642a541b18a02003c33d8011028200dc28f81b1036b14041cd8535062e1fba0d8c3370362336411d810283630cdc04d8c790e2a02d458d87db0333189448c403797862b0c11b823519b200da0a0c67b001e004429081410372087c0f78333037206620a0c1410362003c1288011011214040da823d027207c4023835b0a96127c2d481bd8142350a0dac00f04a233640c8c2170a95050633d800f066e004429081bc80ff0504072403588e211ac5a04011801e14040088397006a01fc301864f0fde342410386f90519044e4fe8a6b02122c1a03fc50100fe044c293407f80fe021c089807f006a0044126800d096212a40078501007e05361998572807f0e5c0d9825117ba08842a9860d007d044e03f80870226003c0088397006a0d4c10385010c9e14a476881db043600f2089c35300fe00d4008800f0226))) (q (ReplayFast.packedGroup 6 0xcf400c821f01962cda00ccd9303020c9468180cd085604542db4003800600f40018019020202940b4809b02ae057c5d5800f1bca02c405940a5801e000c00c81d50a5212c46a98b4d00bb087404a83371cbe0202001c0190202003c001837118f21c5404681dd011e21ec29681110a52141413984b103f60cdc02e8412800702940ea8019001e032430a85b10c1e08ec11a85590b66134c2cb809b001e0e7428680b30cce0d9c291800307b2017c3564003962a000c58e40c9814a075404d8019019202940ea809b00322e7c12d40d5954e00b457e40a580320404052809b015214a4007850d01ae03540c080cd1932032206ac0190202029404d80a9001e14a46a984b10952143406a861518760b9c6ba80b3023204e4559800301c6214c164820515dd035e57e8003154d035600c8101014a026c05480c992fa02ce2868acd00062b62052c529012a0cdc054800f1aa6020472f8181031e30ec11c80cd005a2a9a040c63516290066080800f00320dc463c871503ba023c43d852d02be044429485b7096207ec02e897d085e2a84066818116c6057202ecacb01022ac454a8de303390066080801900ba0354059810303aa2eb400781fb00762eac6f280c90436029411e8d55064e31845b640c982d21aec0af804916c606bc06486f30f5103260af816902ae02c606480b08167006406a84b1030602ca06ac05d001e040400c8d9d0a5212c401d809502be058c5d68ba106562b446da80bc80bb035c02e40b18536038c351846b0449017604d8d9d00320c1c17d8c83067a0c9c56882fb060e35cc6ce815702be1f1a00cc10101b204dc00c805d036605c4081800f0076017c6aa8327091e149c1a9832280bb003c0a084890076039c379805d02ee035456880b10dc5035640c80d480bb12242018d290ffa09ca00cc00f01b204dc0a081d5020205e4291851b095212c40bf81830912100c01d81fb00ba0d6c0108ad101ce018413284cd0032053416f877d02d5053633c826c80bb00ec0a6805d02e608ec5d0832b15a236d405f41738b7209b40368366829b00ec6b64141973e040c5d38bc70076062443e85950b3a0cac2ae8756826f035c06c410386960d6206cc101001e367429484a909620364081803b026e2db45f9818106561fe40c741378b2a2d8c2448ec902ba2a82081c09b01b314a425884a91b3a04040078d7302062fcc0c080d9026e25f461d80cd1bc61224764413795222ac406682f705be2e64095cad90247293c5988b29025629ea081c0950a5212c4254800f043e35d46708103046a165c4be84d9166d040e00785290952087c6708d751ae612c45488101020625f409184a90f7e1e144298b36824715ac2e482008203048c6db809b026e0be40b181011b92027604e8682820304dc17f8123020236dc04d82f91446053209bc1db0a5204dc0c082d6827305841484137824636dc0e2809a8207383c2cb4101824636dc007810103b614a42588c6d06ca12a46ce809b007607145b68dab093d04066db81db0a5a0d4c29484a91b3a003c04d803b038a2db46f4849e81b305d40db8b6d1cb6036476b40f78b6e1bba069c3571d39032e26b81008193043c0d140a9973e0aea031c4ad00c5029612c8772802338bc00840a387220ac2050c4a5092901fe12985ec80b712a425b4059894a12aa02ac36d0dcd00fe0328698806f0df476c401f98b22e0c0df818c801f19ec0078ab2802319ec0078b150cf6003c00f80110bba177c01b80550c82016c01f8501036218dc2eb805917ba058c0bd870f02be2c4c03f88bc80b7021c007801f0022015431b850107363b3c2a484d10fde0bb401b86cf0565016633d800f0a02007c0d8801100aa0e0c2ef85dd02be1f2c2328afc80ab007c05087b10cf6003c008801f0bbe140401f81b1006e05ec02a80590bae17740518333117205840be805b1179028e33d800f0022007c2ee80370a0200fc0d885df02f62c54050805900aa19243028dc906661e2c35688b909222f942a1852501460fc2050c0550022007c2eb87f480ff14040be81730a5630cc1a9828d0ada0b8c2b181370861016602a8037003e004403f87b1001e0cdc02a8501006e113433d801f00b20e6c065825f04aa00442ef803f0362172c3d0807f0bba06642928535162a0cdc3568be51c92223a03fc44d0e4618cc13087cf16ea06542a540558cf6003c01f8055162a0ccc67f40598a0200fc0d880370135015601f800f0022007c280863300aa00fc0078011003e18cc01b85d70af6166c0c48237046a12442e6405587360bb476785490566134201fcea7001e0ccc33d800f0022007c01b85df0a420b0a01bc01f0616007c28081d5006e30cc62383530cf6003c02a870f0c0615242488d7b066e2c5410b803e80ab007c0ea8037186619ec00780110bbe177402a81b91af61244251876b0281015600f850103aa00dc619867b001e00446238353066e2c5401f80550d5a124410b854f0c0a0ddc72d80c901b21f9a02ac011003e18cc10b8ca8807f315454582d1084100de04a867b001e00440ea801f0bbe0cdc01b8175030209447068ac7007e01541ad8afd1cb6201c06480d905790156007803704a214040d6403f803e003c01b8251002218cc0c840378cf6003c19b81d50022007c2ef821f03e22bf402c8ac70af601fa00fc037003e) (q (ReplayFast.packedGroup 6 0x1ed4345816902ca05643bd872d0e82092c16686a7025601ec0f18650826f0de40918b7b13322aec5188d1f16b2258c0d58d8314be04c40f088b700a213ec088839301ba153c6df8b1f170904ae5248c37131d048e0168ab280fb0c94681807c823300b4501410193ce040455a8ab9156e07341d486bf0cba01cc08481038de6297a080c9e715722ad41bc8101135e008c5fe410186f2118c4b78023133103fe324861705ce05aa078cc970e0503b623380e58dd6077c46240d98c96191c2bd85ff1d8d035e0868b97062503564378897041222c2066c54d05c62efa065cc2916ad02d60e080e71b7101f65688df480e301f40d281e5039a01c424b84f7096a14e437886f70cba19bc59040b1800e0e9436280b10d7902ce2d08ddc8163303c37a85a0814f073468840938b62183c2d9836681030e5402085f906f211ac35e80930a6e1ae40f084b5168a1104195405795722ad402b8619001e020430a8de517ae35d40438147168a14c419a895512ae18a448c408180ba11ac2fc805712d6029c0438080814f11ac02083951a8207841d58093872a010423583850bf21b1435e85370dea1ae425a8a2706560d1c1e34081866a256202ec00f157d016e0078ad680af18640014035849233ba001cea70005007e11881d68007000c56040198032204445082831151006600c8299050e23ba00cc8310502209a001c05d000600642f4812101ce398401a81c100be007c0b48a33047a0f5476a401f8006006402e803500be003c00f8bd7016100d600c801f024201740738e610006178c2f485d106da00d40078bd700b605a45d6865518da350c2b28c6b088e3784768823d012613e402b80808127195407384d30076020624e8e0280b7006400f812100ba039c73080030bc617441b6800f17ae00f420d8419017a0054655805b1b7231b42c6405b8666350c625851d06ce0c7402d8564803f048402e80e71cc2000c2f185d118da350c2b28de10336316400f403d8fae00f4316862512f500f63eb892f0c4224aa00fc05d0006003c01e84ad003e062428e801702de0204627403d8bc6165200cc05d006a000c0078019054a05a40af815702c62e1401e8093014e017c5eb80d6814f2eb4007803d014e12b46dc84f5088e02d426a40a796c62eb42f3800f014e111c5e7855f099e0f644ef8848814f12c41e28dcb1a31024e0b1886b013a024a01ec3830d2e029a00cc05d001e000c5eb80e7007a0064053c5750bde2e0c2ca8c59037e12b43fe8d28807b047c2e9803d0d1902061ce87111b71017604d803583aa00d4256805d19f60754256836d199a048473083c102ca109202ec003006a07540dd84ad199a020410f805d014e31245588e510f5204aa053ce17006902060dd84af0602179c0b1815f078a312a02ec03503aa12b4007800317ae007c00c403583aa000c007805d0bd2178c0668035059e020417d80d4810307541b6852b0a0630cc2f182cf001e025459b808116da02ca01ac00300ba03342f185e90ba2003c01a82fb0706025459b833d146612a41b681d50196394c0af89c70a8e350a01ac00300ba029c2f480cd156207540078bd7012a00d459b80d90302201c20f8151067a2ac421f80e481b3075404a800f043e0cf406540cd800603341c1800f17ae025419e80d792aa25640b4862112850336066800281670cf43564081812a02cc0c3833d1aae0202053c5e90ba22eec08a83ff014d033600781d5012a00d45eb833d016324644aa862312b10176058805d019a000a06acb37146639741ec40cd95620754007809515b203346668ae51676334c35f865d134639443d48b7313e5033656c8ab117a216bc2d68e510f52048a058c05d012a000c0078ad901621b6c0d28b3b19a61b044d1865700a2037434640b18ba6075418080951676334c36086571346047c1168e63007a347410f818505ba307a02ec00f00062f5c05880cd09120754619838305f60c1c0078655043a055c0af8c55030e1f1c43e805c819b000c058838306020a940ea800f17ae12a42588bd10b5a03340b4815702be03fc071882c819b0c042f38383054a2f5c24483010d52055c0af80ff051e243c436884901e20a1c554853d13a902ce10f8ce107b102c6001800f17ae075401a8018807b08b405d80c3076a350a01acbdf1caa2f0a00ccb6309121f5a001c003016600f2001c00f000612b401a836d0a4e16c41b08c21191e077408183e10136070400c80d5019a0edc178897d125a24bc30e892102c2059462c8446806b000c610800f191e07741f080d7016200f406a81fb02d2057c01a8ad70e4e2d8c4724035805a00d4232884881af000c1f08c8f001e02cc01e80d5019a0bc40fd88b711bd033657480c9805a2b9a059c0030163308464781dd095a040c04d8019865e00ec41c81c100c213e40768beb16d1000e0018ead0032000c1b683b7014b0db41b083fd07f6350c293401980322b0201ecacd005a2b6200cc0190006040401e836d001e25f443d85b10a4e05fc0c18c3b1aea048405281430515029654a8b010b1624ac448820911cd00f600c803d173e096c04d403d801e00640a0809a8033000c1b68101001e075404a887b0a5a006419b803d15623b34282826f05be34842db403d815225f200cc00306da07542968529001e21ec5488d9d012a0404054897d1562) (ReplayFast.packedGroup 6 0x162c3618c2c80631704178837d08e625bc1d380010d7e1b1435e865d17ea303c3698b7b1a0a35ac28b82130c6201e426f813114ea348459240078be21194003402f8c32101408d8e490d263164153815512f9001e3438856800702345608a9700062ad4003800f0072018401d847f010e039c2028a0d141227444ec840f009228146698ea508da1af4018802f12861fec5bd805f193e221c09981a901be08ca030c39108fe03b201dc003156a001c00780e7010e28c4202847f007607946698ea51c4639c435f80010262071c32e806f020a0a8c0b5830500f500ee1be840514f2352458281c900cd00e655a802d14062ad4016800308fe001c007808701ce1014030803b006e07946698ea51c461afc7388001026219740e4806f020a235c01c816a80c3000c0738ab508fe003c04383330076342c35e8b7b006e2e1c0f2802511c201845f181ff05ca221201dc02d148500e61828112806f00b458c40078006001c5508ab5006e00e404380e708fe047c182816b026228e457585e105de22dc7114039881a039c23f811f060a05ac0a580c901fe192c2ed822d117900de0038af10006001c55a89e3010e2a5451c840506fa29943328d0480330bfc17c8240800f2b0455a80070006006401d847f060a00dc073811f02d6052c01c847f01ce05ac0a58131010e03fc52d87b101362d9201dc03b08fe0c14073811f02d6052c01c8a048077039c23f811f060a05ac0a58087007602c401c8a44816311fc18280e7023e05ac0a5803908fe039c0b5814b039a021c07f80c70f6239c40f28b268077039c23f811f060a05ac0a5802d162200e62f080d88033000c0038ab500321034073847f023e0c140b5814b006e00ec1c880ff0c9619242ed8451117a0c9c15a805f08da057201bc02d162d006620683730006039c23f8007023e0c140b5814b028a2ad40438019023200ec1c880ff0c9619243d884450b9e176c22888bd064e0cac11482b500be2fb412084350992161a00cc40d0006039c23f8007023e0c140b5814b010e073400c803b072203fc32586490f62176c22888bd064e0cac15a805f17da035200ccab5000611fc003811f005a1014537810908da2122003c0071672001c50780071562072c55a8003010e1014200865d0d7e342c527400795462ad4001800713e210140e48a770ade041c01b4007800e000c55a8087039600640598a0513a200e41be80b1141902ce05981cb010e3414083865d0d7e077c4088121018f342c52240b3880a27640e58405010e29c401c8a2d14f2079473740398242039c730803f072211fc20286031bfa1a9418d8157117e040411385d9063e271200cc1cb156a001c0168003010e012c00c89d314260e941ee86bf0d8a1af450c8bf5181e1bd4059401980062ad4202802d14de012c08385fa800f2ad40018007155e11fc0724007881a0dcc55a8003010e04541fa810b02560e4400c80071606282c01b856e800f072c2e2803913a2001c506403988da035a00cc40d08fe101401c81df01ee006406381268033072c00c412b80062ad42068373022a042c0168087026a2c5c4df85c5025504d601689bf081a11fc01c81df024d0456202811514ee276475d8a78822b101408a8391081a11fc01c81df14c603dc53b8019881a171400c8755119e08bc28485f28257290c0038b18824f11b440740e588da039208ac02d14dd03b6197883901da3552080c6470c9609c42bd828481ff0e44073816b028a070c2bd80c30af222f2076c3d1079612fc2628c17055e181a071c40501c503663238601060a10141168ec681a30c7c2a440ab942e0a3201cc15102be1bec1b1835e800702344f38087000a00e40018121014b17740528bbc80732ad401c80ab005a02d457340ab80722bb401c8aa1156a00140078aeb14722bcc69686bd1b32039c0558a6480732ae455a8005001e0de42338d0d0d7e1af432e8b7b00061bcc6a4807b007236b4039800103922e1c51e40ab9d72043c724857b02ae056407f409b83ca388a03dc07b15fe041c538407b821a32b201ccd3f149a29e45978b2714da04d467383a8800b2a5c0028abc8017072c551400580f602140028ab500722ae44cc8a3106f20e941878a5e800b001403d836f07fe002c3268ac080172b04002800b00f72ad455c83790072001404d80d1015601ec4dc8721141d01ee4f385e1090a0c14323812706f2073403d8c3b180101ee016807b1cd226b2055c13d1bda2b042428d130156381a068cab515720de401c8b0301a226e47348a0e81a300142428ab501da2ae204dc039013501ee2f08485060a191c093806b0c0a17fc13a80d911560afc5a8818301a100e6046808715722ad401c846713ce0de41d386bd16f625bc0008a31188a297a01cc75d156a001455c808716060de401c8467074e1afc32e80e5090a283c2008ab080732c0c08a83ff0276077c03d8865027e055c4588dc910de082444b8be9007205b414e407b826233b46de81010d26234421c807a820304c46768485118a10cc03dcad1118100fe0e08db8801704941b7848507fe31d2002cabd156e2ae455a8101011a00140428a31005a2acc1d486bd16f60fcc1bc803f13322afc0138d1f16b201ec52f813103c204442278b5a800b2ae404283a90d82195c35e8b7b0d7e2fd41f9846306f204dc00283450016)))) (q (q (ReplayFast.packedGroup 6 0x2c018805b166900c603880188037002c1cf8e790bfa151421b401993ce001609180350092080c286839f00320dbc09286fd06fa00c40d583a50d8a1af43608075181e2dec32b81c7042633d402882eb026203743e98005025e0c545514019806200d40d586fd06fa01241d286c10cae014406e86bd16f633d4098805d156e1afc364850d00160e7c19e85f5070211b452f80190cea2a8a00cc11d03b20274341822d1b82006400d82c5111a2ee435540319576002e0208123010a00e401a8049040614341cf805d098200c41c98ab91462012c097800b08ce343456086bf0d8a00fc551404b80722ae41bc8b51006a080c1cf80490a1a00c402583a70d7e1af43648b7b1a3e33d40988ab71582297c34e8111077e03f4117811680730104030812f010a048c01a82030092143401c812f00d20fe41c8836f06ce07ec24d894b024a295c27485510a161b5425f84a70926028c12089cb1ba5018655b86fd02460174260804908da377c35f86bd0d821b245bd8657080a33d452f813107ea19d45ed8aa3158237042df8e9680bb021402e8034809700d410180490a1a0e7c1478004808300b455989e7009200d4020804b006a01240e68b570cba1afc6858e6906f2291a025c0a716ae197435f81cd0406342c73483ab01ea2934380845f0b7a377c6168a45149e0fe402584228083279c024803516ae197435f81cd04060104734850d073e0de40188c2d166101060398049006a39e40e68b570cc6303c0f0820f0292197435f8041072a01ac28682031cd20eac07a87010b7a18ac03c84c100c238243f8846d165101e622f8b3b08da2c9c1fc84370baa365c4668271160a077c3db407393ce01c602480a70069012609180491331019e18f845280c3375c275405f84d205aa024c0491d4e2af2024cabd006a01241cf800f00bb2afc73b8a3080932af41cf800f00922afa02dce69173a34fc0f08e78809301241bd803513ce2ae41d28e69010210546a48ac080930dec1d286bf0cba279c01a8203073e012455b8e871c6d00fe5fa8c0f0da617041788515041e18bc27d803e80af262c084810b1305012621b80491449012e18d83b1090a0e5c30186a51bfa012c2ec80aa80970ec45bf8603072e0bbc32183090af2285c0a7404987f20db41cc806b06ce140c2d3800f1cf20f2c1728c6d0c22294c0fc8cb9033e15e40d384f50bf900e61b7812514ae252c03483970aa209141b7806909ca141c1c98125129611e452b82ab0aa20f2c18d4035952e00d44cc40379b62264a01ac08f011228c401a89e7006e0df43c089750602012201ac089157e012c01a8ab713ce28c402b850d06f6008c013803904ee1e046698cbb1aa21af41278b7b1cfa01e40f381e9018a074434a86808073015c6b28b73020a075461282a315762a8c5608293053e00e202bca3119a61af45bd802306f632cc0e38d51034a39f40f080570602087a02bc37b0a2232ca025cabf1462279c26b837b0046359c66986bd1c4a1b02024c0231966071c01380231aa2337472b8d5c806b00d454b403f83c2374201dc1cf01ad00d60478034806f0e7c0078abc806b00d44f3899900760dec01b8aa2807702241cf805d0a22309432e86bf007600fc6c68a4a807f309432e86bf004633c42e28c148077363451e4037821a33da01ac9e70112074c6db83010b7a398c01b8999006a0dec67886bf0cba3a1c52f4037805a10146d980370f462c4a01acdb703a60c0473185af081a1dbc01a81bb1c2e12bc18185ea806f01b404f8dbf04d617245aa40359b6e16f408f839f006a003c1a481a5004635445184035804629e41fa81090d9900c630c8004805f1bfc1a380d6800f19bc71e4003806a31ca000ca97000e003c0018057010e00dc000847903f622dc23988e4800302344f38003000e003c0438031006e00bc5188ab718321afc35e865d16f62e1c0008e81020500be0438a4d141a0df430c8b2708e60e8435f80e70de6197401f8a79166a2f242c5802e806f00c4003800300ae0e44043800f0c3200dc01d836d08f20fe40fd87270eb6169c1b385030dba0f2c09084a080770234003800300ae00dc4f58007010e1c9c00180310c3200ec0248893065e070462c84f88093076c0078619015207ec569858b11cd00ee55380e305e207241a18072806f016c003403180622a640168a9b0063048c0438a350006001c02b80311b2a2a9c178808d00b62c3c0f28a7f0cda303c357820e80632ad4043802d1486001c007800300ae2ad4016808d140600dc0168405158a00b460c86bf0d7a19745bd8b8700023a045374007811a2a5c0038abc805f071c0548955005e259a003c00713cd00be02f81691122082c4954007956a001c05a8122800f1d6455a8007000600c41be81cd0c322aec239858b185a1afc76c802f0cba0414073822d1792030c55b86e908f2259a018cab506fa001c0018ab908e627341d380010d7a2dec622802f8eba297a003cab500062c0c018800713f600b4501894f010e28344e8850f1c61001e0188ab5005a001c57e832f129e021c58280711479001e55a803100060bc4003803f02ca058c2398920800f000c55a85c105e200b430c804b000e11cc1d386bf0cba039c0178d0514dd00c655a8003006227ec50482f10b8200e2018caa3156a2c0c00182f10b8200c41aa803988e6) (q (ReplayFast.packedGroup 6 0xbe280800f071e006c00c802b8652192200ec76b0039009e007838f0a0215245d48d9e80471a4c3b78058804318cc00ec4e7005900662eb800f071e1404319859b00b23b3c74c400b86ce083418c8321015e0082003c0050122001a004c3970c061bec0058b0a800f2af44f380090056001400c847d006600740038023006a19845ca840514be332c5604023934a26e40e6846f0b7e23140178969134e0ae41548849123e014a003c47d16fe01a44cc8027004600d432f86610cae2e5434f800714de105c01c85bd124e2bf201acec3184900ce00e8ab713ce00240158005003211f41b48cfd04862664612865b08ea2aca00ec9e7001200ac0388a968033279c0028019006a00ac0048ab9071e00ec26b8ab3079200cc1c38065003a2d7a01dcabd15662d7c33f86b10d6e19743378ca1026200ec5ab899880773484532401d8d621ad435b865d0da21964337801d085a26ba00ec3f308c2007421d84fb066100d655e802b0032279c0028009006a26c45768063165500d601a8b1515de26cc5af8e3316ad00d601a8999004e008c0318aeb15ce0fcc2308247058e00ec53280dd0e9d00d655d80351362018c576403595760ce42408483006a01145508b1b0dae26e2022c469143d00664f3800500ee01bc00c8099008a1304196838f00d5006655d8abd0132025c4cc802700c6008c5768aeb048e0fcc2308a650076043c00c406f957a0014241836919fa026404b89e7048601bc038c99900c62aea037c9a515da009c612865b16f636c46228a64806b048401a404599fa0d44022406b82ca058403e4069981a33f2033c11f19d1018e0118b5703561e1a003c38f000d01861c784c1065a0c942a48d03187d01161c784c1008a1c5a001c06d00061462024c0dd077e0fac1f640418896034201fc0670a9100de221844b0dc500a605685988037003c1c785010a920dac29386470c86138c12e877080173b3c5f440078c0611ec15b8c0706c21adc00384588003000455f4003880e10246a18ccc800300ac03b800b0006010400d83890a6622dc000802306ea2d3c0e386690cd61974359806f1d02041408681fb1572338c55980190ca62aec52f84ad09363334024401994ca2a54036809f0e8a03ec6d740018056000404b899880030004014400b801602444f3400b80823a9c005400380ee0064004800500c202640018ab700ee01042568533116e120c090874711aa330401b803f18ba19b43358c0f0d66338c57e8129163500fe4d389ad13720724178895c806f269457388a318b9000e03b8019001200140308099000600fc57540038a6601dc02088b7024200dc0118c5d0cd61acc67180630ca62c540528db1166e000c53a4063824214cc03b8041116e2b9c0528db11542000c5324037824214cc03b8041116e26cc4d280a5097226e44d68003006d0186002800900ee0064020801b0a662c8c4d8812100460294598809915da22dc5f886530cda2cac60784ad0e8e04a4555403f935e00fc5924041800a0244031402b8132001200dc02b13ce01040f2800508fa0e34004838900c2018c25688d513320dd40e388b5199a13ec00d8ab280c7279c02081e5040600241c4899904860dd2030c9e7008200244cc80230ca62aea02bc0ef00ad00d65d2803480bb0d8406940318062018a016c02d0945016e0188cda80b3238c00740518dca003a026c4ef001d00761bf801c8097016445a4049821e03c2020c00501322a5a01fc0230ca500e62e28417009900d65e386e9018500c61b5800e805b0e3c007401b806600b456a4019803600c40488018806327b400dc01b00570244002401b939e00ac00580091302006c04c8483140e00c401c8035140500e6241836907160cb41d7403186d214cc01889f707160cb47058039154100c6671867f0d6e371c3378cc4803700ac005812109060da429983f9071a364452b83c100622ef466b832d00360f5c11e814503fa358a00dc01b08a900c600580990906278c01f8031140500fe005802b06d2120c196886680630e341fc8031141500e62fc84690f12024c4a440359c2229fa018c4fd03ca00cc53f802d8a7619ac2fb86b31a4a114a002c0051569002604b8008805700ac04889ed0056024401589ef013200b44e781e5012e04844c289e517e206ac0e3866d181e084412180a5025a283c17889fa805b02644fa400388d2000a015c0050a66002c046808f03f61c9c19e88e0805300144ce402587220fe41b3401b8106114a00cc005159d002e00289ea80130254000400580120e7c000800480130254002c999009200d4016800b000a00245018b15039a06ac7348d4f173a31441bc8a4303c200946fc8b12801300d40248019039a008c5ab865f0cba195c35f8009035619dc6a78b9d186e334c028824b059600a401581ec801300d402480190012002c52480231d450026024803500322d5c32f86570cb62de4331845b004607341ca801b035619dc73480cb173a30dc028824b067e0d041bc8c1503c20b2c00480290056144c3158b451cf21b8424c813114e619cc07c869b01e60a5c38685a28037012401a801916ae197435f800b00363434595401b80620e54024803500322d5c32e86bf0cc6303c01181cd00160e7c73c85fd003614fc2a28b2519660eac2aa8c1508be2cdc2de82a0806300d40248019039a) (ReplayFast.packedGroup 6 0x1440e382b51da6037401e403b86c601b400a804702b62f4c027803b1402012c3c2403f8242178c2e88895132900e6003802b001e000c1c780990026005c050800d0e2e0d8c03680150a0201dc01c85df0bba172c2eb80f700861924302804518ce010401f815b02a202e406d871b0a4237ea022c363002a01140ad804787da011c3cf83ef0e3d011e02483e90e61011601d856480870d341944041838e12b4028403f80da00fc55b84610d461cfc1f18736807f01b439c87690f4a1dd435183c904fa2bf201dc0bd17a6315a01cc00f071e0dac280805b0a4e192c1db80688057001c00780030026003438b8015075a05840b280bd18ce1c2a009c007001e0dac0018097071e140403b836700c2099c01184e90072013401d806309161b8c0ad80e10056017426184e3008e004c028403d93e6300c4dc4025807a0092015c0070072003c1b58501071e0d9c001806104ce008c01d80630dc603a407084e90916026403b802b0c0a2d5426181670a9900ee003800f06d614041c783670bba017425e80548073001c007838f06d6008c274850106ce120c243806309161e6c01ac10f023e0c42012cc531635008e003800f06d614041118003800e1404007838f06d601dc001847d10ce025c19c8023002a0d8c01f86090c06009401a803b024200e201dc57f0d1236d46088455151e054c0a28067048100e6007838f08fa0dac433850106c600fc0068099078200e4769807f0e3a1f4c22887ec80733654007838f08fa0dac433850106c600fc3488603002e02640b18153016e2e045108ab1063e201c2a683190a4206540c44035804a003c23e836b10ce025c19c838f0a020d8c01f86030c12005461a8c8d006a056c4dd80be806b0d8c61a804f1a860142012c00f08fa0dac1c7850106c6016c29380250b0600d409081511b6a115201ac00f06d61404293858308fa219c04b8339071e00fc3018a571b6a34bc0224025802a01940ad8ea08047003c23e836b10ce025c19c8501071e0d9c012802300c600d40208457151e2d5201ac0370085008e280800f06d60e3c11585268007014c01c803b0006008c01a8059023e056c74d805680b300d40018023000e014401d803900a6013c3fe81db1821013e0368015018202f40b182b517021e1439a4035800e000c01180170076014c0078097006a04140ad80570172013c0c44057802a001c028804d001e025c19c86e307da02fc18f817d07b22b6c2308b2a806b001c029804d001e025c19c800300a2026401180390bbe3aac2eb85cb00da005c01d8565006a1f64547805707ce1a8c3d98461156d015e5d98566806b01b400b800d002a03040fa817d063e0f644ef87348047001c0018051007600e4029804d001e025c19c838f06d6140403b83670046017418f80630dc6056c00380390076000c028800f071e0dac274850106ce122c03b80530046013404b833900ba0c84009c1db00263a6c0604023801e0e3c1b584e9009a025c19c80990bae002a00fc05f0dc5002e007836b0a020e3c1b38eab001605dc5c98e4e800700ec01c800700a6003c04c852100ae000c011811f02b6057c74d801f17020ba2011c06d008a058c5c080230bce3a6c3c28b691401008e2e980230069000e2908501001e0e3c1b5836709d2122c5e8811f045a000c4e480c080af00e400385210076014c026800f012e0ce404c8077005e177c3028059002e015c3ec8a8f03ee01ac08280b9030a013e0d289e7009e2662035cb5500da005454383e70e4610d454a806b13ae01ba02bc0390afa001c03b800f071e014c04c85df009a025c19c803b00b212a42e585010a4215941b1806d005e18dc62b831f0a9a0c640ca874900e6015c0ad8aeb07da1184576405780e2015a039c77904161d52038ca9515de214c086806f820e299a02bc89910a601ac0d5805712fd01ae4eb89f880b3003c04c804d012e00bc30285cb0672003c1b58501071e0d9c2be852109520834001856516aa2724075403b8072001c029804d001e025c19c81210bc6174401d899507823aac2b2403b8ba2178c2ee800f071e14041b5836707f6017426385648073001c029804d001e025c19c838f01320dac280807700b6149c02c80690072043c08f815b02be00ec5c080f716522ac40c1873b08c22cc201dc04d001e0e3c1b5850106ce0174447831f096205e437187fd001500e6280800f06d60e3c02d852700b201a401c8163008900e6280800f06d60e3c02d852700b201a401d806d170201943fe802303b600e2032c0150306030201dc059001e0dac2808527071e0d9c0328501001e0e3c02d836b0a4e01641b3804d012e0ce4034805d063e076c04c86e301c203a40c18dd9001e0dac280838f06ce01741908527091a132c258829d001603dc120860b007501a6325815f02c6060c76980c306ce01962c180ce80b3003c02680970672026470283c30242003c71483fd06c60dac280852700b60e3c25481790015014e0b08007001e121c241838f06d61404029852702ca0162031c57f019d01663468e9b018602f45e7801509d1014e007848709060594022c00f071e0dac25888bd045a060c02d8bd10ffa3194274403b80b625f401cc18315621e1413f403583b6398a019c00f06d6219c00886030032006a016c00f071e0dac28084e709da00b45d48d770a4d))) (q (ReplayFast.packedGroup 4 0x140403b8367001215d4274800b0132013400984ff0066033c00e8021023e316438880c28027001c007800306d614041c7836700ee0024274800b009a0264016800d80320042005c575090611f424382630c7a033c01a80c28013003c1b58501071e0d9c02d85270aee002404c804d012e13b40088033005e0ce42ff800a8013003c1b5850108fa121c5db84e100b9000e0038501001e0e3c1b580770006003404c847d10ce004c00a801706c600240508689004600fc00d87fd0afe36d46088455023e055c0a9814517023b4c0338aa1056a0904066819500e61d3200dc04702b6058c0278b8100a22a8427880730e91004e003800f001a11f41b5800311aa0e3c280836709fe004c00d8063003e056c0af80370049007e003800f06d614041c78367001a13fc00d80630026169c00f816301860ab45e7401f800e003c1b58501071e0d9c00684ff0036018c009863f0b4e000c23e88d5003e03840748d2b08ae009c5e88241098615340ca84f4804f001c01880028037001c006800f0a020dac31f838f0b4e000c5f08526802713fc007836b0a020e3c1b3847d10ce180c3d8801b1d9e0bf40af816300c61042006c007001e000c04b8501071e01dc009800d002e1c5c050802b0132013401c802300862e0401f803b0ffa304408f802709c6) (q (ReplayFast.packedGroup 2 0x2440074003800e003c1c7850100ee000c0048015002215d40058099009a003427380210051004600480150006001c007836b0a0201dc29385770016026402684ed13560044019859b0fee00bc769825d00ce1a440908ab715462ae4230873a8017003c243826318b2058405d40098006001c007838f06d6) (ReplayFast.packedGroup 0 0x40458004800328c400080070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22533 : (runProg 6 (evenMask 217) (s22533,get4 s22533 0) p22533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h44 h56 h72 h74 h80 h82 h85 h98 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6409 u21 21) u34 34) u85 85) u98 98)
  have u89 := (R (R (R (R Z6410 u21 21) u34 34) u85 85) u98 98)
  have u59 := (R (R (R (R Z6411 u21 21) u34 34) u85 85) u98 98)
  have u123 := (R (R (R (R Z6412 u21 21) u34 34) u85 85) u98 98)
  have good : Claims4 f s22533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5078 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1200 u85 85),Z6988,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u101 Z2313 101),Z3240⟩,⟨⟨(R u72 Z334 72),(R Z5377 u36 36),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1505,Z7368,Z1505,Z1505⟩,Z2475,Z3530⟩,⟨⟨Z669,(R (R Z5647 u56 56) u120 120),Z669,Z669⟩,⟨(R u80 Z1646 80),(R (R Z7693 u34 34) u98 98),(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u101 Z2729 101),Z3861⟩,⟨⟨(R u82 Z924 82),(R (R Z6718 u21 21) u85 85),(R u82 Z924 82),(R u82 Z924 82)⟩,(R u37 Z1970 37),(R u121 Z2979 121),Z4548⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z5115,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1307,Z7013,Z1307,Z1307⟩,Z2374,Z3270⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z5439 u56 56) u120 120),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1526,(R (R Z7577 u21 21) u85 85),Z1526,Z1526⟩,(R (R Z2565 u18 18) u34 34),Z3602⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R (R Z5734 u56 56) u120 120),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1801,(R (R Z7747 u34 34) u98 98),Z1801,Z1801⟩,Z2797,Z4088⟩,⟨⟨(R u91 Z982 91),(R (R Z6816 u21 21) u85 85),(R u91 Z982 91),(R u91 Z982 91)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),(R u57 Z3106 57),Z4612⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5154 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7122,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2407,Z3306⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z5484 u56 56) u120 120),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1550,(R (R (R (R Z7596 u21 21) u34 34) u85 85) u98 98),Z1550,Z1550⟩,Z2626,Z3691⟩,⟨⟨(R u80 Z754 80),(R Z5767 u36 36),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u37 Z1880 37),Z7782,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2847,(R (R Z4239 u56 56) u120 120)⟩,⟨⟨(R u82 Z1031 82),Z6854,(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R u74 Z2150 74),Z3173,(R (R Z4678 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5214,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1429 91),(R (R Z7328 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u44 Z2436 44),Z3376⟩,⟨⟨(R u80 (R u74 Z592 74) 80),(R (R (R Z5547 u36 36) u56 56) u120 120),(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R u91 Z1592 91),(R (R Z7629 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2675,Z3786⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5799,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u101 Z1901 101),Z7833,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2940 121),(R (R Z4454 u56 56) u120 120)⟩,⟨⟨Z1148,Z6931,Z1148,Z1148⟩,(R u44 Z2227 44),Z3200,Z4957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5090,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1206,(R (R Z6997 u34 34) u98 98),Z1206,Z1206⟩,(R u101 Z2322 101),Z3251⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z5401,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1509,Z7375,Z1509,Z1509⟩,(R Z2482 u108 108),Z3546⟩,⟨⟨Z680,Z5661,Z680,Z680⟩,⟨(R u80 Z1651 80),Z7701,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u101 Z2740 101),Z3868⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z6723,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,(R u37 Z1974 37),Z2998,(R Z4562 u36 36)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5124,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u74 Z1345 74),Z7023,(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2379,Z3277⟩,⟨⟨(R u74 Z488 74),(R (R Z5450 u56 56) u120 120),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1535,(R (R Z7582 u21 21) u85 85),Z1535,Z1535⟩,(R u82 Z2574 82),Z3615⟩,⟨⟨(R u74 Z714 74),(R (R Z5739 u56 56) u120 120),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1814,(R (R Z7758 u34 34) u98 98),Z1814,Z1814⟩,(R Z2801 u120 120),Z4102⟩,⟨⟨Z1007,Z6830,Z1007,Z1007⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),(R u121 Z3132 121),Z4632⟩⟩,⟨⟨⟨Z141,(R (R Z5174 u56 56) u120 120),Z141,Z141⟩,⟨(R u27 Z1399 27),(R (R Z7133 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2418,(R Z3315 u120 120)⟩,⟨⟨(R u91 Z541 91),Z5492,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1554 27),(R (R Z7601 u21 21) u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2636,Z3743⟩,⟨⟨(R u80 Z759 80),(R Z5773 u36 36),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7790,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2853 u120 120),Z4278⟩,⟨⟨Z1109,Z6860,Z1109,Z1109⟩,(R u44 Z2175 44),Z3181,Z4700⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z5273 u36 36) u56 56) u120 120),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1470 u25 25),(R (R Z7343 u34 34) u98 98),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u44 Z2441 44),Z3384⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z5587,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨Z1603,(R (R Z7644 u34 34) u98 98),Z1603,Z1603⟩,Z2682,Z3814⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5848 u56 56) u120 120),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R u101 Z1933 101),(R u57 Z2948 57),Z4486⟩,⟨⟨Z1168,(R (R Z6962 u21 21) u85 85),Z1168,Z1168⟩,(R u44 Z2235 44),Z3204,(R Z5014 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5098 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z7001,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R Z2350 u38 38),(R Z3259 u123 123)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5412 u56 56) u120 120),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1513,Z7386,Z1513,Z1513⟩,(R u121 Z2529 121),Z3570⟩,⟨⟨(R u80 Z699 80),Z5691,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7735 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2771,Z3881⟩,⟨⟨(R u27 Z941 27),(R (R Z6766 u21 21) u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1995 101),Z3093,(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5134 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1363 27),(R (R (R (R Z7097 u21 21) u34 34) u85 85) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2388,(R Z3290 u56 56)⟩,⟨⟨(R u74 Z495 74),(R (R Z5460 u56 56) u120 120),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1541,(R (R Z7587 u21 21) u85 85),Z1541,Z1541⟩,(R u82 Z2585 82),Z3644⟩,⟨⟨Z724,Z5750,Z724,Z724⟩,⟨Z1863,(R (R Z7762 u34 34) u98 98),Z1863,Z1863⟩,(R Z2805 u120 120),Z4110⟩,⟨⟨(R u82 Z1016 82),(R (R Z6843 u34 34) u98 98),(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R u121 Z2093 121),(R u121 Z3142 121),Z4656⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z5179 u56 56) u120 120),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1403 27),Z7139,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2427,Z3341⟩,⟨⟨(R u91 Z550 91),(R (R Z5505 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1565 27),(R (R Z7607 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2644 u123 123),Z3754⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R (R Z5779 u36 36) u56 56) u120 120),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u101 Z1892 101),Z7806,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2857 u120 120),Z4302⟩,⟨⟨(R (R Z1117 u18 18) u21 21),(R (R Z6891 u34 34) u98 98),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,Z2214,Z3192,(R (R Z4716 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5333,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1496 u89 89),(R (R Z7356 u34 34) u98 98),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2449,Z3437⟩,⟨⟨Z621,Z5596,Z621,Z621⟩,⟨Z1621,(R (R Z7649 u34 34) u98 98),Z1621,Z1621⟩,Z2689,Z3820⟩,⟨⟨(R u82 Z910 82),Z5852,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u101 Z1941 101),(R u57 Z2954 57),Z4512⟩,⟨⟨Z1183,(R (R Z6968 u21 21) u85 85),Z1183,Z1183⟩,Z2276,Z3208,Z5021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5105 u36 36),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u72 Z1235 72),Z7007,(R u72 Z1235 72),(R u72 Z1235 72)⟩,Z2358,Z3264⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z5431,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1517,(R (R Z7569 u21 21) u85 85),Z1517,Z1517⟩,Z2552,Z3578⟩,⟨⟨(R u74 Z703 74),(R (R (R Z5713 u36 36) u56 56) u120 120),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R Z1787 u36 36),(R (R Z7739 u34 34) u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2784,Z4050⟩,⟨⟨(R u91 Z973 91),(R (R (R (R Z6808 u21 21) u34 34) u85 85) u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1999 101),(R (R Z3101 u108 108) u123 123),Z4594⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5146,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1381 91),(R (R Z7108 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2401,Z3296⟩,⟨⟨(R u74 Z504 74),(R (R (R Z5469 u36 36) u56 56) u120 120),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1546,(R (R (R (R Z7592 u21 21) u34 34) u85 85) u98 98),Z1546,Z1546⟩,Z2600,Z3661⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5757 u36 36) u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z7767 u34 34) u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R Z2829 u56 56),Z4162⟩,⟨⟨(R u82 Z1027 82),(R (R Z6847 u34 34) u98 98),(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u121 Z2106 121),(R u121 Z3150 121),Z4662⟩⟩,⟨⟨⟨Z175,(R (R Z5189 u56 56) u120 120),Z175,Z175⟩,⟨(R u91 Z1425 91),Z7144,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2432,Z3359⟩,⟨⟨(R u91 Z558 91),Z5509,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1584 91),(R (R Z7611 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2649,Z3776⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z5785 u36 36) u56 56) u120 120),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u101 Z1896 101),Z7810,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2931 121),Z4358⟩,⟨⟨(R u82 Z1138 82),(R (R Z6922 u34 34) u98 98),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R (R Z2221 u108 108) u123 123),Z3196,Z4728⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z5369 u56 56) u120 120),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1501,(R (R Z7360 u34 34) u98 98),Z1501,Z1501⟩,(R u80 Z2465 80),Z3465⟩,⟨⟨Z644,(R (R (R Z5613 u36 36) u56 56) u120 120),Z644,Z644⟩,⟨(R u80 Z1635 80),Z7662,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R Z2699 u120 120),Z3830⟩,⟨⟨(R u82 Z916 82),(R (R Z5869 u56 56) u120 120),(R u82 Z916 82),(R u82 Z916 82)⟩,(R u37 Z1960 37),(R u121 Z2975 121),(R (R Z4538 u56 56) u120 120)⟩,⟨⟨(R Z1196 u85 85),Z6976,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u101 Z2304 101),Z3219,Z5033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5081,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1201,(R (R Z6992 u34 34) u98 98),Z1201,Z1201⟩,(R u101 Z2316 101),Z3245⟩,⟨⟨Z352,(R (R (R Z5378 u36 36) u56 56) u120 120),Z352,Z352⟩,⟨Z1506,Z7371,Z1506,Z1506⟩,(R u80 Z2476 80),Z3539⟩,⟨⟨Z670,(R (R Z5648 u56 56) u120 120),Z670,Z670⟩,⟨Z1647,(R (R Z7694 u34 34) u98 98),Z1647,Z1647⟩,(R u101 Z2732 101),Z3862⟩,⟨⟨(R u82 Z927 82),Z6720,(R u82 Z927 82),(R u82 Z927 82)⟩,(R u37 Z1971 37),(R u121 Z2980 121),Z4552⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1330 u10 10) u25 25),Z7014,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2376,Z3271⟩,⟨⟨(R u65 Z443 65),Z5441,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1527,(R (R (R (R Z7578 u21 21) u34 34) u85 85) u98 98),Z1527,Z1527⟩,(R (R Z2567 u18 18) u34 34),Z3603⟩,⟨⟨(R u80 Z711 80),Z5735,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1811,(R (R Z7754 u34 34) u98 98),Z1811,Z1811⟩,Z2798,Z4092⟩,⟨⟨Z985,(R (R Z6817 u21 21) u85 85),Z985,Z985⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),(R u57 Z3112 57),Z4616⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5155 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1394,(R (R Z7128 u34 34) u98 98),Z1394,Z1394⟩,Z2411,(R Z3311 u120 120)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5487,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1551,(R (R Z7597 u21 21) u85 85),Z1551,Z1551⟩,Z2627,Z3692⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5770 u36 36) u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u37 Z1881 37),Z7783,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2849,(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z1035,Z6855,Z1035,Z1035⟩,(R u74 Z2162 74),Z3174,(R (R Z4680 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5215,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1430 91),(R (R Z7329 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2437,Z3378⟩,⟨⟨(R u74 Z593 74),(R Z5550 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1596 91),(R (R Z7630 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2676,Z3809⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5820,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u101 Z1902 101),Z7836,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2942 121),(R (R Z4456 u56 56) u120 120)⟩,⟨⟨Z1154,(R (R Z6959 u21 21) u85 85),Z1154,Z1154⟩,(R u44 Z2229 44),Z3201,Z4959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5091,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1212,(R (R Z6998 u34 34) u98 98),Z1212,Z1212⟩,Z2325,Z3252⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5402,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1510,Z7376,Z1510,Z1510⟩,(R u57 Z2490 57),Z3550⟩,⟨⟨Z681,(R (R (R Z5668 u36 36) u56 56) u120 120),Z681,Z681⟩,⟨(R u80 Z1652 80),Z7702,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R Z2748 u85 85),Z3875⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z6725,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,(R u101 Z1985 101),(R u44 Z3069 44),(R (R (R Z4574 u36 36) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5125,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z7026,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,Z2380,Z3280⟩,⟨⟨(R u74 Z489 74),Z5452,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1537,(R (R Z7583 u21 21) u85 85),Z1537,Z1537⟩,Z2578,Z3619⟩,⟨⟨(R u74 Z715 74),(R (R Z5747 u56 56) u120 120),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1817,(R (R Z7759 u34 34) u98 98),Z1817,Z1817⟩,(R Z2802 u120 120),Z4104⟩,⟨⟨Z1008,Z6833,Z1008,Z1008⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R u121 Z3136 121),(R (R Z4636 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5175,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1400 27),(R (R Z7134 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2420,(R Z3316 u120 120)⟩,⟨⟨(R u91 Z544 91),Z5493,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1558 27),(R (R Z7602 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2639,Z3746⟩,⟨⟨(R u80 Z760 80),(R Z5774 u36 36),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u101 Z1889 101),Z7793,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2854 u120 120),Z4286⟩,⟨⟨Z1110,Z6861,Z1110,Z1110⟩,Z2207,Z3186,(R (R Z4710 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5276 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1476,Z7344,Z1476,Z1476⟩,Z2443,Z3385⟩,⟨⟨(R u74 Z605 74),(R Z5588 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1606,(R (R Z7646 u34 34) u98 98),Z1606,Z1606⟩,Z2683,Z3816⟩,⟨⟨(R u80 Z826 80),(R (R Z5849 u56 56) u120 120),(R u80 Z826 80),(R u80 Z826 80)⟩,(R u101 Z1934 101),(R u57 Z2949 57),(R (R Z4500 u56 56) u120 120)⟩,⟨⟨(R Z1170 u21 21),(R (R Z6963 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u44 Z2236 44),Z3205,(R (R (R Z5017 u36 36) u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5099,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7003,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R Z2351 u38 38),(R Z3260 u123 123)⟩,⟨⟨(R u72 Z395 72),Z5415,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1514,Z7387,Z1514,Z1514⟩,(R u121 Z2532 121),Z3572⟩,⟨⟨(R u80 Z700 80),(R (R Z5702 u56 56) u120 120),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7736 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2776 u38 38) u56 56),Z3883⟩,⟨⟨(R u27 Z945 27),(R (R Z6769 u34 34) u98 98),(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1996 101),Z3096,(R Z4586 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5136,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7098 u21 21) u85 85),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2389,Z3291⟩,⟨⟨(R u74 Z497 74),Z5461,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1543,(R (R (R (R Z7588 u21 21) u34 34) u85 85) u98 98),Z1543,Z1543⟩,(R Z2588 u98 98),Z3645⟩,⟨⟨Z738,Z5751,Z738,Z738⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z7763 u34 34) u98 98),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,Z2806,Z4112⟩,⟨⟨(R u82 Z1018 82),(R (R Z6844 u34 34) u98 98),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u121 Z2096 121),(R u121 Z3143 121),(R (R Z4658 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z5183 u56 56) u120 120),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1421 91),Z7140,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2429,Z3351⟩,⟨⟨(R u91 Z554 91),Z5506,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1570 27),(R (R Z7608 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2645 u123 123),Z3756⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z5780 u36 36),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u101 Z1893 101),Z7807,(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2858,Z4342⟩,⟨⟨(R u82 Z1132 82),Z6892,(R u82 Z1132 82),(R u82 Z1132 82)⟩,(R (R Z2217 u108 108) u123 123),Z3193,(R (R Z4718 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5340,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7357 u34 34) u98 98),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u44 Z2452 44),Z3441⟩,⟨⟨Z640,Z5601,Z640,Z640⟩,⟨(R Z1629 u16 16),(R (R Z7650 u34 34) u98 98),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2693,Z3823⟩,⟨⟨(R u82 Z911 82),(R (R Z5853 u56 56) u120 120),(R u82 Z911 82),(R u82 Z911 82)⟩,(R Z1957 u98 98),(R u57 Z2955 57),Z4524⟩,⟨⟨Z1193,(R (R Z6970 u21 21) u85 85),Z1193,Z1193⟩,(R u37 Z2278 37),Z3209,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5108,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1238,Z7008,Z1238,Z1238⟩,Z2367,Z3265⟩,⟨⟨(R u72 Z402 72),Z5432,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1518,(R (R Z7570 u21 21) u85 85),Z1518,Z1518⟩,(R Z2562 u34 34),Z3579⟩,⟨⟨(R u74 Z704 74),(R Z5714 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1788 u36 36),(R (R Z7740 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2786,Z4062⟩,⟨⟨(R u91 Z977 91),(R (R Z6809 u21 21) u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z2000 101),(R (R Z3102 u108 108) u123 123),Z4596⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5148 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1387 91),Z7113,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2403,Z3297⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5474,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1547,(R (R (R (R Z7593 u21 21) u34 34) u85 85) u98 98),Z1547,Z1547⟩,(R Z2616 u59 59),Z3663⟩,⟨⟨(R u80 Z751 80),(R Z5760 u36 36),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1869 u108 108),(R (R Z7768 u34 34) u98 98),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R Z2830 u56 56),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨(R u82 Z1028 82),Z6850,(R u82 Z1028 82),(R u82 Z1028 82)⟩,(R u121 Z2109 121),Z3155,Z4664⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5190,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1426 91),Z7160,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2433,Z3372⟩,⟨⟨Z560,Z5519,Z560,Z560⟩,⟨(R u91 Z1586 91),(R (R Z7619 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2651,Z3780⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z5787 u36 36),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u101 Z1897 101),Z7811,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2932 121),(R (R Z4406 u56 56) u120 120)⟩,⟨⟨(R u82 Z1139 82),Z6924,(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R Z2222 u123 123),Z3197,Z4732⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5370,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1502,(R (R Z7361 u34 34) u98 98),Z1502,Z1502⟩,Z2469,Z3508⟩,⟨⟨Z665,(R Z5615 u36 36),Z665,Z665⟩,⟨(R u80 Z1640 80),Z7673,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2700,Z3854⟩,⟨⟨(R u82 Z918 82),(R (R Z5870 u56 56) u120 120),(R u82 Z918 82),(R u82 Z918 82)⟩,(R u37 Z1961 37),(R u121 Z2976 121),(R (R Z4539 u56 56) u120 120)⟩,⟨⟨(R Z1197 u85 85),(R (R Z6982 u34 34) u98 98),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u101 Z2307 101),(R Z3233 u59 59),(R (R Z5038 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5084 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1202,(R (R Z6995 u34 34) u98 98),Z1202,Z1202⟩,(R u101 Z2317 101),Z3246⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5379 u36 36),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1507,Z7372,Z1507,Z1507⟩,(R u80 Z2477 80),Z3540⟩,⟨⟨Z671,Z5656,Z671,Z671⟩,⟨(R u80 Z1648 80),(R (R Z7695 u34 34) u98 98),(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u101 Z2734 101),Z3864⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R (R Z6721 u34 34) u98 98),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,(R u37 Z1972 37),(R u121 Z2981 121),(R Z4554 u36 36)⟩⟩,⟨⟨⟨Z88,(R Z5117 u36 36),Z88,Z88⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),Z7015,(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,Z2377,Z3274⟩,⟨⟨(R u65 Z447 65),Z5443,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1530,(R (R Z7579 u21 21) u85 85),Z1530,Z1530⟩,Z2568,Z3613⟩,⟨⟨(R u80 Z712 80),Z5736,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1812,(R (R Z7755 u34 34) u98 98),Z1812,Z1812⟩,Z2799,Z4094⟩,⟨⟨Z989,(R (R Z6819 u34 34) u98 98),Z989,Z989⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R u57 Z3117 57),Z4622⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5156 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1395 27),(R (R Z7131 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2412,(R Z3312 u120 120)⟩,⟨⟨(R u27 Z518 27),(R (R Z5490 u56 56) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1552,(R (R Z7599 u21 21) u85 85),Z1552,Z1552⟩,Z2630,Z3694⟩,⟨⟨(R u80 Z757 80),(R Z5771 u36 36),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u37 Z1883 37),Z7784,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2850,Z4244⟩,⟨⟨Z1040,Z6857,Z1040,Z1040⟩,(R (R Z2164 u98 98) u108 108),Z3178,Z4684⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z5218 u56 56) u120 120),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1446,(R (R Z7333 u34 34) u98 98),Z1446,Z1446⟩,Z2438,Z3380⟩,⟨⟨(R u80 Z596 80),(R (R Z5568 u56 56) u120 120),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1597 91),(R (R Z7633 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2677,Z3810⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R Z5843 u56 56) u120 120),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u101 Z1903 101),Z7840,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4460⟩,⟨⟨Z1158,(R (R Z6960 u21 21) u85 85),Z1158,Z1158⟩,(R u44 Z2230 44),Z3202,Z4963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5092 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z6999 u34 34) u98 98),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2329,Z3257⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5404 u56 56) u120 120),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1511,Z7383,Z1511,Z1511⟩,(R u121 Z2516 121),Z3551⟩,⟨⟨Z691,(R Z5670 u36 36),Z691,Z691⟩,⟨Z1654,Z7721,Z1654,Z1654⟩,Z2753,Z3879⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R (R Z6735 u21 21) u85 85),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,(R u101 Z1986 101),(R Z3074 u59 59),(R (R (R Z4576 u36 36) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5127,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R (R Z7058 u34 34) u98 98),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,Z2381,Z3283⟩,⟨⟨(R u74 Z491 74),(R Z5454 u36 36),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1539,(R (R Z7584 u21 21) u85 85),Z1539,Z1539⟩,(R u82 Z2580 82),Z3620⟩,⟨⟨(R u74 Z716 74),(R (R Z5748 u56 56) u120 120),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1850,(R (R Z7760 u34 34) u98 98),Z1850,Z1850⟩,(R Z2803 u120 120),(R (R Z4107 u56 56) u120 120)⟩,⟨⟨(R Z1011 u18 18),(R (R Z6839 u34 34) u98 98),(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R u72 Z2055 72),(R u121 Z3137 121),Z4640⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5176,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1401 27),(R (R Z7135 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2421,Z3337⟩,⟨⟨(R u91 Z546 91),(R (R Z5503 u56 56) u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1559 27),(R (R Z7604 u21 21) u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2641 u123 123),Z3749⟩,⟨⟨Z770,(R (R (R Z5775 u36 36) u56 56) u120 120),Z770,Z770⟩,⟨(R u101 Z1890 101),Z7803,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2855 u120 120),(R (R Z4298 u56 56) u120 120)⟩,⟨⟨Z1111,Z6862,Z1111,Z1111⟩,Z2209,Z3187,(R (R Z4712 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z5294 u56 56) u120 120),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1494 u85 85) u89 89),Z7351,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u44 Z2446 44),Z3388⟩,⟨⟨(R u80 Z608 80),Z5591,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1608,(R (R Z7647 u34 34) u98 98),Z1608,Z1608⟩,Z2687,Z3817⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5850,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u101 Z1939 101),(R u57 Z2950 57),Z4504⟩,⟨⟨(R Z1174 u21 21),(R (R Z6965 u21 21) u85 85),(R Z1174 u21 21),(R Z1174 u21 21)⟩,(R u44 Z2239 44),Z3206,(R Z5018 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5100,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1232,Z7004,Z1232,Z1232⟩,(R Z2353 u38 38),(R Z3262 u123 123)⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z5417,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1515,(R (R Z7567 u21 21) u85 85),Z1515,Z1515⟩,Z2537,Z3575⟩,⟨⟨(R u80 Z701 80),(R (R Z5703 u56 56) u120 120),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7737 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R Z2777 u38 38) u56 56),Z3890⟩,⟨⟨(R u91 Z967 91),Z6773,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1997 101),(R (R Z3099 u108 108) u123 123),(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5138 u36 36),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1379 91),(R (R Z7099 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2392,Z3293⟩,⟨⟨(R u74 Z498 74),Z5462,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1544,(R (R (R (R Z7589 u21 21) u34 34) u85 85) u98 98),Z1544,Z1544⟩,Z2594,Z3647⟩,⟨⟨Z739,Z5752,Z739,Z739⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z7764 u34 34) u98 98),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,Z2824,Z4154⟩,⟨⟨(R u82 Z1019 82),(R (R Z6845 u34 34) u98 98),(R u82 Z1019 82),(R u82 Z1019 82)⟩,(R u121 Z2100 121),(R u121 Z3144 121),(R (R Z4659 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5187 u56 56) u120 120),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1422 91),Z7142,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2430,Z3352⟩,⟨⟨(R u91 Z555 91),Z5507,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1571 27),(R (R Z7609 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2646 u123 123),Z3757⟩,⟨⟨(R u80 Z810 80),(R (R (R Z5783 u36 36) u56 56) u120 120),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u101 Z1894 101),Z7808,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2916 57),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u82 Z1134 82),(R (R Z6919 u21 21) u85 85),(R u82 Z1134 82),(R u82 Z1134 82)⟩,(R (R Z2219 u108 108) u123 123),Z3194,(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5350,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7358 u34 34) u98 98),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2463,Z3443⟩,⟨⟨Z642,(R (R Z5604 u56 56) u120 120),Z642,Z642⟩,⟨(R Z1630 u16 16),Z7656,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R Z2695 u120 120),Z3824⟩,⟨⟨(R u82 Z913 82),(R (R Z5857 u56 56) u120 120),(R u82 Z913 82),(R u82 Z913 82)⟩,Z1958,(R u121 Z2973 121),Z4526⟩,⟨⟨Z1194,(R (R Z6972 u34 34) u98 98),Z1194,Z1194⟩,(R u37 Z2285 37),Z3210,Z5026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5112,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u72 Z1244 72),Z7010,(R u72 Z1244 72),(R u72 Z1244 72)⟩,Z2369,Z3267⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z5433 u36 36),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1519,(R (R Z7574 u21 21) u85 85),Z1519,Z1519⟩,(R Z2563 u18 18),Z3595⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R Z5715 u36 36),(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1797,(R (R Z7744 u34 34) u98 98),Z1797,Z1797⟩,Z2788,(R Z4082 u36 36)⟩,⟨⟨(R u91 Z979 91),(R (R Z6810 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2009,(R (R Z3103 u108 108) u123 123),(R (R Z4608 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5150 u36 36),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1388 91),(R (R Z7118 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2404,Z3302⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5478,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1548,(R (R (R (R Z7594 u21 21) u34 34) u85 85) u98 98),Z1548,Z1548⟩,Z2621,Z3689⟩,⟨⟨(R u80 Z752 80),(R Z5761 u36 36),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1870 u98 98) u108 108),Z7773,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R Z2831 u56 56),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨(R u82 Z1029 82),Z6851,(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2112,Z3158,Z4668⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5191,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1427 91),(R (R Z7321 u21 21) u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2434,Z3373⟩,⟨⟨Z565,Z5535,Z565,Z565⟩,⟨(R u91 Z1590 91),(R (R Z7623 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2656,Z3783⟩,⟨⟨(R u80 Z815 80),Z5789,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u101 Z1898 101),Z7815,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2933 121),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R u82 Z1140 82),Z6927,(R u82 Z1140 82),(R u82 Z1140 82)⟩,(R u44 Z2224 44),Z3198,(R Z4911 u36 36)⟩⟩,⟨⟨⟨(R Z324 u8 8),Z5372,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1503,Z7362,Z1503,Z1503⟩,(R u80 Z2470 80),Z3512⟩,⟨⟨Z666,(R Z5616 u36 36),Z666,Z666⟩,⟨(R u80 Z1642 80),(R (R Z7688 u34 34) u98 98),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u37 Z2703 37),Z3858⟩,⟨⟨(R u82 Z920 82),(R (R Z5871 u56 56) u120 120),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u37 Z1962 37),(R u121 Z2977 121),(R (R Z4540 u56 56) u120 120)⟩,⟨⟨(R Z1198 u85 85),Z6983,(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u101 Z2310 101),(R Z3234 u59 59),Z5039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5089,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1203,(R (R Z6996 u34 34) u98 98),Z1203,Z1203⟩,(R u101 Z2320 101),Z3247⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5399 u56 56) u120 120),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1508,Z7374,Z1508,Z1508⟩,(R u80 Z2481 80),Z3545⟩,⟨⟨Z679,(R (R Z5659 u56 56) u120 120),Z679,Z679⟩,⟨(R u80 Z1649 80),Z7699,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u101 Z2738 101),Z3866⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z6722,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,(R u37 Z1973 37),(R u121 Z2982 121),(R Z4558 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5123 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1344 82),Z7022,(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2378,Z3276⟩,⟨⟨(R u65 Z450 65),(R Z5444 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1533,(R (R Z7580 u21 21) u85 85),Z1533,Z1533⟩,(R u82 Z2571 82),Z3614⟩,⟨⟨(R u80 Z713 80),Z5737,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1813,(R (R Z7757 u34 34) u98 98),Z1813,Z1813⟩,(R Z2800 u120 120),Z4096⟩,⟨⟨Z995,(R (R Z6829 u34 34) u98 98),Z995,Z995⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),(R u57 Z3123 57),Z4624⟩⟩,⟨⟨⟨Z139,Z5172,Z139,Z139⟩,⟨(R u27 Z1398 27),(R (R Z7132 u34 34) u98 98),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2414,(R Z3314 u120 120)⟩,⟨⟨(R u27 Z524 27),Z5491,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1553,(R (R Z7600 u21 21) u85 85),Z1553,Z1553⟩,Z2632,Z3696⟩,⟨⟨(R u80 Z758 80),(R Z5772 u36 36),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u37 Z1885 37),Z7786,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2852,Z4252⟩,⟨⟨Z1095,Z6858,Z1095,Z1095⟩,Z2170,Z3180,(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5221,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1469 u21 21) u25 25),Z7337,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u44 Z2440 44),Z3382⟩,⟨⟨(R u80 (R u74 Z602 74) 80),(R (R Z5581 u56 56) u120 120),(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨(R u91 Z1598 91),(R (R Z7643 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2681,Z3811⟩,⟨⟨(R u80 Z822 80),(R (R Z5847 u56 56) u120 120),(R u80 Z822 80),(R u80 Z822 80)⟩,(R u101 Z1904 101),(R u57 Z2947 57),Z4470⟩,⟨⟨Z1167,(R (R (R (R Z6961 u21 21) u34 34) u85 85) u98 98),Z1167,Z1167⟩,(R u44 Z2233 44),Z3203,(R Z5013 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5095,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7000 u34 34) u98 98),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2345,(R Z3258 u123 123)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R Z5408 u56 56) u120 120),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1512,Z7384,Z1512,Z1512⟩,(R u121 Z2525 121),Z3564⟩,⟨⟨(R u80 (R u74 Z698 74) 80),(R (R Z5689 u56 56) u120 120),(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7733 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2762,Z3880⟩,⟨⟨Z936,(R (R Z6738 u34 34) u98 98),Z936,Z936⟩,(R u101 Z1987 101),Z3089,(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5128 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z7059,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,Z2382,(R Z3288 u56 56)⟩,⟨⟨(R u74 Z492 74),Z5457,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1540,(R (R Z7585 u21 21) u85 85),Z1540,Z1540⟩,(R u82 Z2582 82),Z3642⟩,⟨⟨Z717,(R (R Z5749 u56 56) u120 120),Z717,Z717⟩,⟨Z1854,(R (R Z7761 u34 34) u98 98),Z1854,Z1854⟩,Z2804,(R (R Z4108 u56 56) u120 120)⟩,⟨⟨(R Z1013 u18 18),(R (R Z6842 u34 34) u98 98),(R Z1013 u18 18),(R Z1013 u18 18)⟩,(R Z2058 u120 120),(R u121 Z3138 121),Z4654⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5177,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1402 27),(R (R Z7136 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2424,Z3339⟩,⟨⟨(R u91 Z548 91),(R (R Z5504 u56 56) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1560 27),(R (R Z7606 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2642 u123 123),Z3750⟩,⟨⟨Z776,(R Z5776 u36 36),Z776,Z776⟩,⟨(R u101 Z1891 101),Z7805,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2856 u120 120),(R (R Z4300 u56 56) u120 120)⟩,⟨⟨Z1115,(R (R Z6888 u21 21) u85 85),Z1115,Z1115⟩,Z2211,Z3188,(R (R Z4714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z5323 u56 56) u120 120),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7353 u34 34) u98 98),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u44 Z2447 44),Z3390⟩,⟨⟨Z618,(R (R Z5594 u56 56) u120 120),Z618,Z618⟩,⟨Z1617,(R (R Z7648 u34 34) u98 98),Z1617,Z1617⟩,Z2688,Z3818⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z5851,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u101 Z1940 101),(R u57 Z2951 57),Z4506⟩,⟨⟨Z1181,(R (R Z6967 u21 21) u85 85),Z1181,Z1181⟩,(R u44 Z2242 44),Z3207,(R Z5020 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5104,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u72 Z1233 72),Z7006,(R u72 Z1233 72),(R u72 Z1233 72)⟩,(R Z2354 u38 38),(R Z3263 u123 123)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5427 u56 56) u120 120),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1516,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),Z1516,Z1516⟩,Z2541,Z3577⟩,⟨⟨(R u74 Z702 74),(R Z5710 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1765,(R (R Z7738 u34 34) u98 98),Z1765,Z1765⟩,(R (R Z2779 u38 38) u56 56),Z3891⟩,⟨⟨(R u91 Z971 91),(R (R Z6806 u21 21) u85 85),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1998 101),(R Z3100 u123 123),Z4592⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5144 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1380 91),(R (R Z7104 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2398,Z3294⟩,⟨⟨(R u74 Z501 74),Z5463,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1545,(R (R (R (R Z7591 u21 21) u34 34) u85 85) u98 98),Z1545,Z1545⟩,Z2597,Z3651⟩,⟨⟨(R Z747 u16 16),(R Z5754 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1867 u98 98),(R (R Z7765 u34 34) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R Z2827 u56 56),Z4158⟩,⟨⟨(R u82 Z1026 82),(R (R Z6846 u34 34) u98 98),(R u82 Z1026 82),(R u82 Z1026 82)⟩,(R u121 Z2102 121),(R u121 Z3149 121),(R (R Z4660 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5188 u56 56) u120 120),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u91 Z1424 91),Z7143,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2431,Z3353⟩,⟨⟨(R u91 Z557 91),Z5508,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1580 91),(R (R Z7610 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2647,Z3763⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R (R Z5784 u36 36) u56 56) u120 120),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u101 Z1895 101),Z7809,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2923 57),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨Z1136,Z6920,Z1136,Z1136⟩,(R (R Z2220 u108 108) u123 123),Z3195,Z4724⟩⟩,⟨⟨⟨Z300,Z5366,Z300,Z300⟩,⟨Z1500,(R (R Z7359 u34 34) u98 98),Z1500,Z1500⟩,Z2464,Z3463⟩,⟨⟨Z643,Z5606,Z643,Z643⟩,⟨(R Z1632 u16 16),Z7661,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R Z2696 u120 120),Z3825⟩,⟨⟨(R u82 Z914 82),(R (R Z5863 u56 56) u120 120),(R u82 Z914 82),(R u82 Z914 82)⟩,(R u37 Z1959 37),(R u121 Z2974 121),Z4528⟩,⟨⟨(R Z1195 u85 85),Z6973,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u37 Z2291 37),Z3211,Z5029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5113,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1249 u120 120),Z7011,(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2371,Z3268⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5436,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1520,(R (R Z7575 u21 21) u85 85),Z1520,Z1520⟩,(R (R Z2564 u18 18) u34 34),Z3596⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z5716 u36 36),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1799,(R (R Z7745 u34 34) u98 98),Z1799,Z1799⟩,Z2796,Z4086⟩,⟨⟨(R u91 Z980 91),(R (R Z6813 u21 21) u85 85),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2011,Z3105,Z4610⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5153 u36 36) u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1390 91),Z7119,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2406,Z3303⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5481,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1549,(R (R (R (R Z7595 u21 21) u34 34) u85 85) u98 98),Z1549,Z1549⟩,Z2623,Z3690⟩,⟨⟨(R u80 Z753 80),(R Z5765 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u37 Z1879 37),Z7775,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2845,Z4178⟩,⟨⟨(R u82 Z1030 82),Z6853,(R u82 Z1030 82),(R u82 Z1030 82)⟩,Z2117,Z3172,Z4672⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5192,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1428 91),(R (R (R (R Z7322 u21 21) u34 34) u85 85) u98 98),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2435,Z3375⟩,⟨⟨(R (R Z586 u10 10) u16 16),(R (R Z5538 u56 56) u120 120),(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u91 Z1591 91),(R (R Z7628 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2662,Z3784⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5793,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u101 Z1899 101),Z7816,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2939 121),Z4422⟩,⟨⟨(R Z1145 u85 85),Z6928,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u44 Z2226 44),Z3199,(R (R Z4948 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z332 72),(R Z5376 u36 36),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1504,Z7367,Z1504,Z1504⟩,(R u80 Z2471 80),Z3515⟩,⟨⟨Z668,Z5636,Z668,Z668⟩,⟨(R u80 Z1644 80),(R (R Z7691 u34 34) u98 98),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R Z2722 u21 21),Z3859⟩,⟨⟨(R u82 Z922 82),Z6715,(R u82 Z922 82),(R u82 Z922 82)⟩,(R u37 Z1969 37),(R u121 Z2978 121),Z4544⟩,⟨⟨Z1199,Z6986,Z1199,Z1199⟩,(R u101 Z2311 101),Z3239,Z5077⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22533 ok22533)
