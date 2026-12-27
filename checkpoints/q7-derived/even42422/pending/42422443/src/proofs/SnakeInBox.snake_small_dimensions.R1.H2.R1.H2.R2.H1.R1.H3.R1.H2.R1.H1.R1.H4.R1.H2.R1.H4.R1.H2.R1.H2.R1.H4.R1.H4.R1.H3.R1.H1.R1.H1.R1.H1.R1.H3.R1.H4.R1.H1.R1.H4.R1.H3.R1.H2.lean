import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s35501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 8707746005082144538672) (lf 57349)) (node (lf 101716705222793) (lf 1008922877850550356) (lf 101716705222793) (lf 101716705222793)) (node (lf 1468229559387799558) (lf 8486285992607378423848) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 136904835670185) (lf 1112518860668239898) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11879456909) (lf 3293511) (lf 9445804930211334963268) (lf 11879456909)) (node (lf 106114751766697) (lf 109963646206010) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832804037) (lf 1008916279237279788) (lf 14832804037) (lf 14832804037)) (node (lf 132507192074417) (lf 122052099571763) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622761) (lf 1080958478769815576) (lf 12416622761) (lf 12416622761)) (node (lf 121510733455517) (lf 1117024661869101120) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410315284712) (lf 846751502105542664) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15100747921) (lf 878300894658461736) (lf 15100747921) (lf 15100747921)) (node (lf 9298023808193998979228) (lf 900825489059872796) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162520133) (lf 1112485874110955528) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358756543) (lf 1071933684510752780) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1105927) (lf 3424553) (lf 9445732861622180626480) (lf 1105927)) (node (lf 7315267629) (lf 1144037463741677664) (lf 7315267629) (lf 7315267629)) (node (lf 1695939) (lf 9371783751342576058408) (lf 1695939) (lf 1695939)) (node (lf 16846282987) (lf 1112518862144634928) (lf 16846282987) (lf 16846282987))) (node (node (lf 12147957907) (lf 3490139) (lf 8560289170271767347292) (lf 12147957907)) (node (lf 483379) (lf 126457260146790) (lf 483379) (lf 483379)) (node (lf 5839167513) (lf 9371954890327439704108) (lf 5839167513) (lf 5839167513)) (node (lf 2007267) (lf 140749501890640) (lf 2007267) (lf 2007267))) (node (node (lf 10537361549) (lf 107212988088350) (lf 10537361549) (lf 10537361549)) (node (lf 138001528627387) (lf 7896161310237346398232) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332690001951) (lf 1117019164847833190) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599003) (lf 1044909887320621064) (lf 16980599003) (lf 16980599003))) (node (node (lf 15369314467) (lf 1008913530458210348) (lf 15369314467) (lf 15369314467)) (node (lf 17114325179) (lf 8486511165991677591580) (lf 17114325179) (lf 17114325179)) (node (lf 134706081112293) (lf 1071955126732570632) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590849) (lf 6936768489915630878746) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110511187435657) (lf 3473717) (lf 1062952873400860732) (lf 110511187435657)) (node (lf 15906218125) (lf 837755302262030364) (lf 15906218125) (lf 15906218125)) (node (lf 6376005711) (lf 8265096200508301541416) (lf 6376005711) (lf 6376005711)) (node (lf 132507057627309) (lf 1112511166368432188) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 2080563219) (lf 3359079) (lf 2080563219) (lf 2080563219)) (node (lf 2007221) (lf 131956428898400) (lf 2007221) (lf 2007221)) (node (lf 6376087579) (lf 7084387492795500675124) (lf 6376087579) (lf 6376087579)) (node (lf 8121131061) (lf 1071986465699643500) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915351) (lf 878287699444989976) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860077) (lf 6346391615862070296604) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161194654) (lf 9150593984532266614870) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658419804) (lf 693631313797922828) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11342766243) (lf 131954483036212) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744817) (lf 6862999530218191224862) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927719) (lf 990890333708189708) (lf 7449927719) (lf 7449927719)) (node (lf 141304224686305) (lf 882790194729222170) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 94568470151309) (lf 3350935) (lf 1044942872669454404) (lf 94568470151309)) (node (lf 35737416622125) (lf 109962438246440) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 900815594528817196) (lf 6107619411) (lf 6107619411)) (node (lf 132507192058031) (lf 990899678147739716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893321) (lf 3285391) (lf 10268893321) (lf 10268893321)) (node (lf 2023615) (lf 6862891440528599253016) (lf 2023615) (lf 2023615)) (node (lf 53332555816989) (lf 1035937877941076026) (lf 53332555816989) (lf 53332555816989)) (node (lf 16443416757) (lf 693629114774667272) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671595673) (lf 954870333855924252) (lf 10671595673) (lf 10671595673)) (node (lf 139100906021045) (lf 8412471988117571960860) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321437) (lf 1117024664285020260) (lf 15101321437) (lf 15101321437)) (node (lf 139104127525053) (lf 846753701128798220) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10920940892388331929608) (lf 1026927930309902400) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 178127595274309) (lf 1080990365010149406) (lf 178127595274309) (lf 178127595274309)) (node (lf 136904835916005) (lf 806241100657721370) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 8560289133987883630618) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3195163) (lf 999895880608383024) (lf 286739)) (node (lf 8560118009301034123400) (lf 1135023667417153620) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127556839309448) (lf 7084360464600666636328) (lf 127556839309448) (lf 127556839309448)) (node (lf 9150666052579047833768) (lf 1112492473865175088) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9731940489) (lf 3244363) (lf 1071977664975962192) (lf 9731940489)) (node (lf 132503030833297) (lf 1035930178541109306) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 1144024268058640428) (lf 1761367) (lf 1761367)) (node (lf 141303419347121) (lf 127550328799283) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 981886983952621714) (lf 3416479) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526425) (lf 7896017195049270280216) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 1117009269243183188) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153058410315186360) (lf 8707709954294892953608) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1008893188419813520) (lf 954870334661230632) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 8523358271) (lf 1035937875927810076) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304280644) (lf 74772159815688) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099734106302) (lf 8707854071681992327180) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1122439) (lf 3195179) (lf 9445795912016963928112) (lf 1122439)) (node (lf 33538393350157) (lf 1135032463510175844) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925315) (lf 9150449844055423057960) (lf 1925315) (lf 1925315)) (node (lf 68726792429613) (lf 1153057306105086000) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 12147990681) (lf 3277149) (lf 8781713149551467921500) (lf 12147990681)) (node (lf 1532083) (lf 139651399680126) (lf 1532083) (lf 1532083)) (node (lf 8120967253) (lf 9298276000423524368428) (lf 8120967253) (lf 8120967253)) (node (lf 2023635) (lf 1112511168515915868) (lf 2023635) (lf 2023635))) (node (node (lf 121508719730843) (lf 107214464483380) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 1080981568514342936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451359) (lf 1135043458961997944) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114816699) (lf 8191345235418162102280) (lf 17114816699) (lf 17114816699))) (node (node (lf 15369347241) (lf 1116999921515298860) (lf 15369347241) (lf 15369347241)) (node (lf 1581121) (lf 9150620974244193681436) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1112473779751305228) (lf 16443580645) (lf 16443580645)) (node (lf 14167680482238421467200) (lf 8191147086930162090010) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 900803498022609030) (lf 3408183) (lf 8707854098070271393852) (lf 900803498022609030)) (node (lf 4228259887) (lf 1008892088102420508) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 8486511172588747358248) (lf 7449862223) (lf 7449862223)) (node (lf 8855504637150434525356) (lf 1071960077420576828) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268893319) (lf 3539303) (lf 10268893319) (lf 10268893319)) (node (lf 516119) (lf 131956697333860) (lf 516119) (lf 516119)) (node (lf 14967087323) (lf 9297996781644673400884) (lf 14967087323) (lf 14967087323)) (node (lf 7852564565) (lf 6936606350433440595976) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302683) (lf 878307490654584856) (lf 1302683) (lf 1302683)) (node (lf 68723839311925) (lf 7895918118056491204636) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 1135039061855010902) (lf 1843297) (lf 1843297)) (node (lf 141304224768237) (lf 8707556834106585333772) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 11745419427) (lf 878307492936286266) (lf 11745419427) (lf 11745419427)) (node (lf 12953559217) (lf 9297969747952281223198) (lf 12953559217) (lf 12953559217)) (node (lf 1108016365787996386) (lf 1112511163147206668) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 141303956250817) (lf 8707745992987516633114) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 112161730035853) (lf 3522881) (lf 8191345268403510935620) (lf 112161730035853)) (node (lf 1369121227842879528) (lf 837764098355052588) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14698586323) (lf 7084360466799689891884) (lf 14698586323) (lf 14698586323)) (node (lf 140203773452463) (lf 1044942877702815812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393353) (lf 3359091) (lf 12416393353) (lf 12416393353)) (node (lf 1515577) (lf 6641539518842936737816) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 8486457139288823463994) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 8707556831907562078216) (lf 974951) (lf 974951))) (node (node (lf 10671562897) (lf 1116999920441557020) (lf 10671562897) (lf 10671562897)) (node (lf 106115557073053) (lf 900814493943431196) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 9298276032309361573990) (lf 6913040483) (lf 6913040483)) (node (lf 9445872513899808129212) (lf 9445579719443640451084) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 11879653543) (lf 1135014321366990912) (lf 11879653543) (lf 11879653543)) (node (lf 125907840344261) (lf 9298275992726942973982) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404841) (lf 1112492472388780058) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178761) (lf 7231970450385677025328) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1153018270220681264) (lf 1597575)) (node (lf 1342104577880981538) (lf 1117010368419266646) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 745551) (lf 9297969753449839362088) (lf 745551) (lf 745551)) (node (lf 8255283307) (lf 135801497845808) (lf 8255283307) (lf 8255283307))) (node (node (lf 1204243) (lf 3178833) (lf 1071978764487606352) (lf 1204243)) (node (lf 132504104607889) (lf 109964048859200) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839151127) (lf 1080980470344876076) (lf 5839151127) (lf 5839151127)) (node (lf 1085498367919587504) (lf 129754385449040) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 51131384569883) (lf 3383707) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622809) (lf 8264979098121896673304) (lf 16711622809) (lf 16711622809)) (node (lf 8265136760400524181660) (lf 131955758268502) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389615707) (lf 8117450172732132589576) (lf 8389615707) (lf 8389615707))) (node (node (lf 1008911880117485712) (lf 1035935127954047016) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 8523341871) (lf 8412670146501176623132) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418382426180) (lf 990890333439754248) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 2105473) (lf 8707863078881247084556) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1368199) (lf 3178801) (lf 8191237177614407335996) (lf 1368199)) (node (lf 12685025453) (lf 1135033563021803622) (lf 12685025453) (lf 12685025453)) (node (lf 15906480325) (lf 1008916278968844328) (lf 15906480325) (lf 15906480325)) (node (lf 13429788191944845590572) (lf 1112496872717058108) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 98966516727954) (lf 3277151) (lf 98966516727954) (lf 98966516727954)) (node (lf 11363716799950966136882) (lf 1144030863249358932) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248956272724) (lf 8264979110216524578862) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056371) (lf 1071977669606621276) (lf 2056371) (lf 2056371))) (node (node (lf 12684861581) (lf 116561319952468) (lf 12684861581) (lf 12684861581)) (node (lf 35738222026805) (lf 9150593950447406153752) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 9150548947436481200212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2072701) (lf 8560289124092278980616) (lf 2072701) (lf 2072701))) (node (node (lf 125355869667490) (lf 109964250431534) (lf 125355869667490) (lf 125355869667490)) (node (lf 11806208975238779568176) (lf 1144046257217454108) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676933) (lf 1112492471449255948) (lf 15906676933) (lf 15906676933)) (node (lf 141304359002305) (lf 7231970438291049119770) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1155085) (lf 3522871) (lf 8707863105269526151228) (lf 1155085)) (node (lf 12819243183) (lf 109961767157790) (lf 12819243183) (lf 12819243183)) (node (lf 184724396580942) (lf 9298185926231953539112) (lf 184724396580942) (lf 184724396580942)) (node (lf 1957999) (lf 1153024867290767420) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 3195245) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 136355549151352) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 1135017069340753972) (lf 14967070931) (lf 14967070931)) (node (lf 16712114405) (lf 8190984947447971807240) (lf 16712114405) (lf 16712114405))) (node (node (lf 1564831) (lf 1035935126880305176) (lf 1564831) (lf 1564831)) (node (lf 68723570810909) (lf 9297870667660967264284) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338129) (lf 9150621011627589025888) (lf 6510338129) (lf 6510338129)) (node (lf 141304224719085) (lf 792710505600253964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15503515783) (lf 131954483085370) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 1135017067864358942) (lf 141300197695665) (lf 141300197695665)) (node (lf 1108016365720846502) (lf 1062947927746248716) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 9482770506747171700928) (lf 1044919782925271066) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13892968583) (lf 3227973) (lf 8560289157077627813956) (lf 13892968583)) (node (lf 106114751783085) (lf 1026915282704957484) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933445) (lf 9297996777246626889772) (lf 5704933445) (lf 5704933445)) (node (lf 8855513644349823500462) (lf 1071964475467087940) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 50031738724379) (lf 3506547) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 6641584554839210524696) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441861204) (lf 9150611983537613340730) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023655) (lf 7231916385199915925512) (lf 2023655) (lf 2023655))) (node (node (lf 15100797073) (lf 878307491057238046) (lf 15100797073) (lf 15100797073)) (node (lf 139100905971885) (lf 900818891990007836) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 98415686901772) (lf 15504023779) (lf 15504023779)) (node (lf 70927023726687) (lf 8560172032700990390284) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 128104984289447) (lf 123158725681248) (lf 128104984289447) (lf 128104984289447)) (node (lf 1026932878649893058) (lf 7084324435803647606824) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132506789388489) (lf 98416626106394) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326217) (lf 8560136023695180660784) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 106663500726406) (lf 3440927) (lf 8781641067768174051376) (lf 106663500726406)) (node (lf 1342130966965370914) (lf 1035951072684589152) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1695949) (lf 7822257249148155150376) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 1112511165563125808) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269907) (lf 3293521) (lf 1153049056546455632) (lf 1269907)) (node (lf 8855301943827497287824) (lf 1144019868133081152) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 135254360342678) (lf 9150548925446248644652) (lf 135254360342678) (lf 135254360342678)) (node (lf 958563) (lf 130853897093200) (lf 958563) (lf 958563))) (node (node (lf 1286299) (lf 3277185) (lf 1286299) (lf 1286299)) (node (lf 4228341787) (lf 9297996766251510611992) (lf 4228341787) (lf 4228341787)) (node (lf 9298167940976408625308) (lf 1035953272043389028) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523833403) (lf 8781532959386884407304) (lf 8523833403) (lf 8523833403))) (node (node (lf 1368227) (lf 1144021519011135528) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 8412679153700431380508) (lf 12953575583) (lf 12953575583)) (node (lf 15638241507) (lf 1044933528968298504) (lf 15638241507) (lf 15638241507)) (node (lf 70927023808609) (lf 9445777877827245113356) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1188972292462395396) (lf 3326257) (lf 9445615774628938547260) (lf 1188972292462395396)) (node (lf 130304812916909) (lf 139654084452478) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480269) (lf 1117002670025932840) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091621) (lf 135802303152188) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 116560313417880) (lf 3391845) (lf 116560313417880) (lf 116560313417880)) (node (lf 1515701) (lf 1117010364996714582) (lf 1515701) (lf 1515701)) (node (lf 1794139) (lf 8486511175887282241582) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 1062977067421630568) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832345229) (lf 16107724944) (lf 14832345229) (lf 14832345229)) (node (lf 33539064504365) (lf 1080990364607496216) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699612375) (lf 1135039061720793172) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889492541) (lf 8781713103371979554824) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1368103) (lf 1135014320159031342) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705568816) (lf 9297915704756752678942) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047274595) (lf 98415686582284) (lf 7047274595) (lf 7047274595)) (node (lf 141304358904001) (lf 8560136011600552755226) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 147337511141389) (lf 3522875) (lf 8781713131959281877052) (lf 147337511141389)) (node (lf 16040583343) (lf 131951999713310) (lf 16040583343) (lf 16040583343)) (node (lf 184724396580942) (lf 1135039058768003112) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503516619794991923246) (lf 107760126132292) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677910025) (lf 3342701) (lf 1677910025) (lf 1677910025)) (node (lf 1466535) (lf 1144050654458658936) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 1135039059573309492) (lf 16846119067) (lf 16846119067)) (node (lf 16980549845) (lf 9445363544462503018504) (lf 16980549845) (lf 16980549845))) (node (node (lf 12819095707) (lf 878294296783290396) (lf 12819095707) (lf 12819095707)) (node (lf 95509714830349899516968988) (lf 7084306414808068325404) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838173) (lf 1144046261780856928) (lf 8657838173) (lf 8657838173)) (node (lf 141304224522429) (lf 8707655913298387664908) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 31339370061833) (lf 109964250579008) (lf 31339370061833) (lf 31339370061833)) (node (lf 1614019) (lf 8486511167091189219358) (lf 1614019) (lf 1614019)) (node (lf 66527500754985) (lf 1071955127001006092) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482761497348356702400) (lf 8191345245313766752282) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 113261375897744) (lf 3162439) (lf 8781695121958818873412) (lf 113261375897744)) (node (lf 132503030849705) (lf 109962840899630) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330785989) (lf 9298023798844391161900) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192107241) (lf 120952453726259) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10404369013426501156891) (lf 3408249) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825541145) (lf 9150341748868272947224) (lf 3825541145) (lf 3825541145)) (node (lf 12839492372788973043740) (lf 131954818678848) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658034793) (lf 8707655911099364409352) (lf 8658034793) (lf 8658034793))) (node (node (lf 12953297041) (lf 1116999920575774750) (lf 12953297041) (lf 12953297041)) (node (lf 9298023808194401697964) (lf 900822190524940316) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 1112466082901360648) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358985951) (lf 990868890010124300) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15637815465) (lf 136352865214584) (lf 15637815465) (lf 15637815465)) (node (lf 179227241136206) (lf 7084333443002902364200) (lf 179227241136206) (lf 179227241136206)) (node (lf 128108474212521) (lf 999897533902471194) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260685) (lf 882802289357127728) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 8781532981377116962864) (lf 155653)) (node (lf 128105521225897) (lf 1035944475614822484) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595131529) (lf 9150368779262130241576) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063144) (lf 1071955127940530202) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1187977) (lf 3342663) (lf 999920069864292432) (lf 1187977)) (node (lf 132503030833321) (lf 954865385248292922) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443482325) (lf 1035937877001551916) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363505) (lf 122057803939920) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622745) (lf 9150359763266782461976) (lf 12416622745) (lf 12416622745)) (node (lf 123709890928845) (lf 1135039060378615872) (lf 123709890928845) (lf 123709890928845)) (node (lf 9445854497302812360888) (lf 8117414143935113560072) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15101075609) (lf 878304193193394216) (lf 15101075609) (lf 15101075609)) (node (lf 4362592315) (lf 954873082634993692) (lf 4362592315) (lf 4362592315)) (node (lf 64328745951333) (lf 846775145363636232) (lf 64328745951333) (lf 64328745951333)) (node (lf 140204578824415) (lf 1152998479011381260) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 73735) (lf 3457321) (lf 8707908134668730171440) (lf 73735)) (node (lf 4094009357) (lf 1035953271707844708) (lf 4094009357) (lf 4094009357)) (node (lf 1794255) (lf 900825489865179176) (lf 1794255) (lf 1794255)) (node (lf 1126030764565946594) (lf 1071955129416925232) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14295441555) (lf 3178845) (lf 8781650099156684619868) (lf 14295441555)) (node (lf 417827) (lf 16107765904) (lf 417827) (lf 417827)) (node (lf 8120967255) (lf 1117024660526923820) (lf 8120967255) (lf 8120967255)) (node (lf 2007251) (lf 140746079264848) (lf 2007251) (lf 2007251))) (node (node (lf 12684861595) (lf 107213659177000) (lf 12684861595) (lf 12684861595)) (node (lf 138001394393243) (lf 8265096191712208519192) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701855) (lf 136355549610104) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 1062924286098538504) (lf 16980598971) (lf 16980598971))) (node (node (lf 15369347235) (lf 1026927928967725100) (lf 15369347235) (lf 15369347235)) (node (lf 12819226783) (lf 1080987066340999196) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132933) (lf 1112519958971924488) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889394241) (lf 7231916395095520575514) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 110512261177481) (lf 3506485) (lf 1071960072789819452) (lf 110512261177481)) (node (lf 130304812884109) (lf 109961632940060) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747535) (lf 9150539916047970631720) (lf 7449747535) (lf 7449747535)) (node (lf 139104127590573) (lf 1112516663926652988) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 3408231) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 1117015862554853472) (lf 516153) (lf 516153)) (node (lf 6107586587) (lf 900822192135553076) (lf 6107586587) (lf 6107586587)) (node (lf 8389566565) (lf 1112519965682810988) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613777399830) (lf 878294296514854936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723570860061) (lf 6420178592157042720796) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161129118) (lf 1080989269256601686) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658419772) (lf 8117261023746805940236) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11745435815) (lf 1116999922052169780) (lf 11745435815) (lf 11745435815)) (node (lf 17248559295) (lf 8264952079822667284510) (lf 17248559295) (lf 17248559295)) (node (lf 108203214782563847118798886) (lf 990868891822161932) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224686273) (lf 8117450182627737239578) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 112160656195725) (lf 3375425) (lf 1062957271447371844) (lf 112160656195725)) (node (lf 35737416622121) (lf 1035920282936459304) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839151123) (lf 1080959579623637036) (lf 5839151123) (lf 5839151123)) (node (lf 140203907735759) (lf 1112510067393658948) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1253513) (lf 3309935) (lf 1253513) (lf 1253513)) (node (lf 1368215) (lf 8412417942723020161048) (lf 1368215) (lf 1368215)) (node (lf 68725718605909) (lf 131954818629690) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298276040562678857908) (lf 8117261021547782684680) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10671595665) (lf 963877533110681628) (lf 10671595665) (lf 10671595665)) (node (lf 139100906021037) (lf 9150341751067296202780) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821471) (lf 1135039062794535012) (lf 17248821471) (lf 17248821471)) (node (lf 9445872513900345131228) (lf 8191201122429109239820) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10920940896786378440712) (lf 1035935129564659776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 178126521409540) (lf 9150620975343705309214) (lf 178126521409540) (lf 178126521409540)) (node (lf 128108608659625) (lf 1112485875318915098) (lf 128108608659625) (lf 128108608659625)) (node (lf 3514795) (lf 8781650062872800903194) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1161947396767268868) (lf 3277083) (lf 1044931877553176624) (lf 1161947396767268868)) (node (lf 3959808045) (lf 1008923977362178134) (lf 3959808045) (lf 3959808045)) (node (lf 127556839309448) (lf 8264952085320225423400) (lf 127556839309448) (lf 127556839309448)) (node (lf 9150666052578913616040) (lf 882803945067020336) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 97316510998665) (lf 3260747) (lf 1153042459476590672) (lf 97316510998665)) (node (lf 106114751733905) (lf 131953878761530) (lf 106114751733905) (lf 106114751733905)) (node (lf 712787) (lf 7896161321232462676012) (lf 712787) (lf 712787)) (node (lf 141303419314353) (lf 127555362160720) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 8412526029114077249560) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 1008923977697722454) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056315) (lf 8781496930589865377800) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880251736216) (lf 963877533915988008) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 4228341791) (lf 131954818383900) (lf 4228341791) (lf 4228341791)) (node (lf 13134604257418583777378) (lf 98415418146824) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 9445881521099733975230) (lf 8781641047976964751372) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 9445804919216218685488) (lf 10134560903)) (node (lf 59927477755949) (lf 1144039662764933220) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 9298023796645367906344) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517284) (lf 882808885621522483) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14295474329) (lf 3342685) (lf 8781695136252470034526) (lf 14295474329)) (node (lf 1466531) (lf 1008922874427998292) (lf 1466531) (lf 1466531)) (node (lf 6510256153) (lf 9372062976718496792620) (lf 6510256153) (lf 6510256153)) (node (lf 2023603) (lf 1112516666074136668) (lf 2023603) (lf 2023603))) (node (node (lf 1286285) (lf 107214867136570) (lf 1286285) (lf 1286285)) (node (lf 1126003273486450842) (lf 9150548914451132366872) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364418591) (lf 1144050658216755320) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846250171) (lf 8560280116893024223240) (lf 16846250171) (lf 16846250171))) (node (node (lf 15369412777) (lf 1135014320024813612) (lf 15369412777) (lf 15369412777)) (node (lf 35738356260913) (lf 9298194926834138529820) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241477) (lf 806241099718197260) (lf 15638241477) (lf 15638241477)) (node (lf 141304359002361) (lf 8560081968405024210970) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 900812294115631238) (lf 3424567) (lf 8781641074365243818044) (lf 900812294115631238)) (node (lf 7449485359) (lf 131951865495580) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 9150593959243499175976) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007368015970476) (lf 1112519962461585468) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429659287) (lf 3211625) (lf 14429659287) (lf 14429659287)) (node (lf 93696104730989123072213014) (lf 1144039659342381156) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 9298023803242437673012) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 7231754255613330292744) (lf 7852564533) (lf 7852564533))) (node (node (lf 12819095707) (lf 109964250251288) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311917) (lf 8264852999531353325596) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510338141) (lf 1144046261109768278) (lf 6510338141) (lf 6510338141)) (node (lf 139105067180253) (lf 8781343810401557757964) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15503515811) (lf 109964250529850) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 8412553054010376405022) (lf 141300197728433) (lf 141300197728433)) (node (lf 9076870068535266394278) (lf 1044933529236733964) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956119745) (lf 8781532969282489057306) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10671497351) (lf 3547567) (lf 8560280149878373056580) (lf 10671497351)) (node (lf 1369129474381430828) (lf 109962706681900) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916691) (lf 9297969755648862617644) (lf 14295916691) (lf 14295916691)) (node (lf 140203773255855) (lf 1112516664463523908) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 8412426949922274918424) (lf 4362543157) (lf 4362543157)) (node (lf 53332555767837) (lf 9150539925943575281722) (lf 53332555767837) (lf 53332555767837)) (node (lf 974935) (lf 8781343808202534502408) (lf 974935) (lf 974935))) (node (node (lf 12953313433) (lf 1135014318951071772) (lf 12953313433) (lf 12953313433)) (node (lf 139101174472877) (lf 8264916049926136627228) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181475939) (lf 1135043461646352504) (lf 7181475939) (lf 7181475939)) (node (lf 9335178535360133824700) (lf 882782498147827724) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11342766217) (lf 1144021520621748288) (lf 11342766217) (lf 11342766217)) (node (lf 125908377215173) (lf 6420241649148895789096) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 882803943590625306) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 846773492338098224) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335443) (lf 3490077) (lf 8191345257408394657840) (lf 1335443)) (node (lf 1342130966160048162) (lf 1135024766928781398) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 876623) (lf 9371756729744811786280) (lf 876623) (lf 876623)) (node (lf 893035) (lf 990890336124108848) (lf 893035) (lf 893035))) (node (node (lf 5570224147) (lf 3211601) (lf 1153043558988234832) (lf 5570224147)) (node (lf 7084346957107568115856) (lf 131954281414720) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376054807) (lf 9150539918246993887276) (lf 6376054807) (lf 6376054807)) (node (lf 1153054011731837104) (lf 129750358917200) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 51131384569869) (lf 3408255) (lf 51131384569869) (lf 51131384569869)) (node (lf 9150449853405299277976) (lf 8412553050711841521688) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344028) (lf 1117010368754810966) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8389615675) (lf 8191237149027105013768) (lf 8389615675) (lf 8389615675))) (node (node (lf 1335331) (lf 131954482937896) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 8486457122796149047324) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418583777348) (lf 1112510063367127048) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 70927023841401) (lf 8781650055176219508748) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1122313) (lf 3211569) (lf 8560172059089269456956) (lf 1122313)) (node (lf 11879686285) (lf 1144040762276560998) (lf 11879686285) (lf 11879686285)) (node (lf 13758931085) (lf 1026930677478359080) (lf 13758931085) (lf 13758931085)) (node (lf 1639378441399468076) (lf 103359462211635) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 116558702772370) (lf 3318163) (lf 116558702772370) (lf 116558702772370)) (node (lf 1387172460663054386) (lf 1008923973939626070) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1549291054145634328) (lf 9150422825756193669166) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1859795) (lf 1062971569863491678) (lf 1859795) (lf 1859795))) (node (node (lf 14832345229) (lf 117660831580246) (lf 14832345229) (lf 14832345229)) (node (lf 35738222026797) (lf 8486529178191163850776) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862871) (lf 9150593983432754987092) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889607277) (lf 8707863076682223829000) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 125356406538402) (lf 1008913530592428078) (lf 125356406538402) (lf 125356406538402)) (node (lf 96718788228421268288241712) (lf 7822176178857304195102) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443547845) (lf 882803942651101196) (lf 16443547845) (lf 16443547845)) (node (lf 141304358969585) (lf 846761397710192666) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 24740957888517) (lf 3359035) (lf 8781650081564498575420) (lf 24740957888517)) (node (lf 131404458762415) (lf 954849992085504030) (lf 131404458762415) (lf 131404458762415)) (node (lf 184724396580942) (lf 1080990365681238056) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324327) (lf 1153057306910392380) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429642887) (lf 3244397) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 138554572406908) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 1144024268595511348) (lf 16846151899) (lf 16846151899)) (node (lf 16712114389) (lf 8559919828922833928200) (lf 16712114389) (lf 16712114389))) (node (node (lf 1826975) (lf 131954482806808) (lf 1826975) (lf 1826975)) (node (lf 68723570745373) (lf 9371657643955939688476) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838175) (lf 9298194964217533874272) (lf 8657838175) (lf 8657838175)) (node (lf 141304224719069) (lf 8117360102938608271372) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8486285992611741450374) (lf 1116999922454822970) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559289) (lf 9150539910550412492830) (lf 17248559289) (lf 17248559289)) (node (lf 1908841) (lf 1062926485860220940) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171569856) (lf 1062934181703188506) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 95668115996806) (lf 3260741) (lf 8707863109667572662340) (lf 95668115996806)) (node (lf 97318524526737) (lf 131952939237420) (lf 97318524526737) (lf 97318524526737)) (node (lf 51132995625029) (lf 900825490133614636) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372026984762365821102) (lf 1112519962998456388) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 50031738740763) (lf 3539315) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543145) (lf 6862945483724127797272) (lf 4362543145) (lf 4362543145)) (node (lf 12839366271999406669852) (lf 9150620990736868098106) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023639) (lf 792708306576998408) (lf 2023639) (lf 2023639))) (node (node (lf 15101075615) (lf 109964250300446) (lf 15101075615) (lf 15101075615)) (node (lf 139100905971869) (lf 7896017197248293535772) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 630578718045208584) (lf 15369789603) (lf 15369789603)) (node (lf 115457138711704186634747966) (lf 8707745985290935238668) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 128104447402121) (lf 125357748936804) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026937276696404162) (lf 900814494748737576) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789388457) (lf 135800021450778) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178765) (lf 8707709976285125509168) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 872488965) (lf 3490079) (lf 9445723854422925869104) (lf 872488965)) (node (lf 1417261) (lf 131956429316192) (lf 1417261) (lf 1417261)) (node (lf 1679555) (lf 8264979106917989695528) (lf 1679555) (lf 1679555)) (node (lf 15906726115) (lf 1044933531652653104) (lf 15906726115) (lf 15906726115))) (node (node (lf 1728659) (lf 3342673) (lf 1071986461069115472) (lf 1728659)) (node (lf 8855301943827363070096) (lf 117661167124566) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 135254830145686) (lf 9371909854331165917228) (lf 135254830145686) (lf 135254830145686)) (node (lf 111830139851395718072385586) (lf 130849870561360) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537361549) (lf 3309953) (lf 10537361549) (lf 10537361549)) (node (lf 8254873627) (lf 963880281621315608) (lf 8254873627) (lf 8254873627)) (node (lf 1826911) (lf 131956697792612) (lf 1826911) (lf 1826911)) (node (lf 8255135803) (lf 9445615746041636225032) (lf 8255135803) (lf 8255135803))) (node (node (lf 1859747) (lf 878297596391964716) (lf 1859747) (lf 1859747)) (node (lf 17114341567) (lf 1080981568782778396) (lf 17114341567) (lf 17114341567)) (node (lf 130307497681093) (lf 1112516660436992008) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023808577) (lf 8781713105571002810380) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740061028098481635332) (lf 3375413) (lf 990895278289190972) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 1135043458626453624) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062970472097415308) (lf 1135017068535447592) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057823949) (lf 990895284127760444) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 3424613) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 1144031962760986710) (lf 1548469) (lf 1548469)) (node (lf 6376104027) (lf 8486529190285791756334) (lf 6376104027) (lf 6376104027)) (node (lf 2007157) (lf 1112518865902731368) (lf 2007157) (lf 2007157))) (node (node (lf 14832607389) (lf 136352529252472) (lf 14832607389) (lf 14832607389)) (node (lf 33539064504349) (lf 9150620972045170425880) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202699579551) (lf 8412724221582542372950) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889361469) (lf 9445804897225986129928) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 3154452519) (lf 1144021519413788718) (lf 3154452519) (lf 3154452519)) (node (lf 106115691421873) (lf 7895981169550786134046) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449944167) (lf 76973800554508) (lf 7449944167) (lf 7449944167)) (node (lf 141304224751857) (lf 8707709964190497603610) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1206988891270258692) (lf 3178813) (lf 9445795918614033694780) (lf 1206988891270258692)) (node (lf 1071961176731410598) (lf 1116979578671136798) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 22549364817) (lf 9298275998224501112872) (lf 22549364817) (lf 22549364817)) (node (lf 13503584176538449985582) (lf 135802840023108) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1261038683667218440) (lf 3162479) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466519) (lf 1144052853481914492) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 9298023806540972556346) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549813) (lf 6493947543058389352456) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966579355) (lf 878300893853155356) (lf 14966579355) (lf 14966579355)) (node (lf 106115557187765) (lf 900812294920142876) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010313297) (lf 9298276029010826690656) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527069) (lf 8781442889593360089100) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 57727649128457) (lf 954870336271843392) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728707) (lf 9150593953745941037086) (lf 1728707) (lf 1728707)) (node (lf 66527500738601) (lf 1112519959240359948) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195139) (lf 8560280126788628873242) (lf 3195139) (lf 3195139)))) (node (node (node (lf 113261375897734) (lf 3211591) (lf 9445777908613570691140) (lf 113261375897734)) (node (lf 106114751783057) (lf 1116988374764159022) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804051) (lf 9371810775139363586092) (lf 14832804051) (lf 14832804051)) (node (lf 141303419363565) (lf 120958292295760) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10404369013426366930962) (lf 3424633) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639529) (lf 7822194189957278826520) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441811996) (lf 1080981571198697536) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8121032761) (lf 8781442887394336833544) (lf 8121032761) (lf 8121032761))) (node (node (lf 15100780689) (lf 1135014319085289502) (lf 15100780689) (lf 15100780689)) (node (lf 9298023808194401697948) (lf 7822257242551085383708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 806229004821676040) (lf 1876069) (lf 1876069)) (node (lf 141304358985919) (lf 999876089399083020) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12416524425) (lf 138551888470140) (lf 12416524425) (lf 12416524425)) (node (lf 179226167328774) (lf 900815594260381736) (lf 179226167328774) (lf 179226167328774)) (node (lf 136905372803273) (lf 1112511164086730778) (lf 136905372803273) (lf 136905372803273)) (node (lf 3293453) (lf 8117450194722365145136) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3490073) (lf 9445615768031868780592) (lf 286725)) (node (lf 128104984289417) (lf 131955624009812) (lf 128104984289417) (lf 128104984289417)) (node (lf 15570903236) (lf 9297942731852075089960) (lf 15570903236) (lf 15570903236)) (node (lf 8855486620552901755048) (lf 1112519960179884058) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456905) (lf 3162443) (lf 1044956066809086032) (lf 11879456905)) (node (lf 106114751766673) (lf 1008908580776837178) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443416773) (lf 131954818514988) (lf 16443416773) (lf 16443416773)) (node (lf 141303419347177) (lf 122053777408080) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 981886983952629915) (lf 3375485) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 6862972505321892069400) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 1144046259633373248) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284664) (lf 8191201120230085984264) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15101075601) (lf 878307491728326696) (lf 15101075601) (lf 15101075601)) (node (lf 4362592303) (lf 963880281889751068) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971973) (lf 882803942382665736) (lf 59930430971973) (lf 59930430971973)) (node (lf 140203773386943) (lf 8191345237617185357836) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 188423) (lf 3522857) (lf 9445777897618454413360) (lf 188423)) (node (lf 7315365933) (lf 131956697751652) (lf 7315365933) (lf 7315365933)) (node (lf 1925327) (lf 7822284270745919422504) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 1112519961656279088) (lf 1941613) (lf 1941613))) (node (node (lf 12147990675) (lf 3195229) (lf 9445732885811436437596) (lf 12147990675)) (node (lf 417811) (lf 136352864796792) (lf 417811) (lf 417811)) (node (lf 6510272537) (lf 1135039059036438572) (lf 6510272537) (lf 6510272537)) (node (lf 2007219) (lf 140754065293392) (lf 2007219) (lf 2007219))) (node (node (lf 14832345243) (lf 107213927612460) (lf 14832345243) (lf 14832345243)) (node (lf 855787295844221082) (lf 9150539907251877609496) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825364451415) (lf 138554572865660) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114816747) (lf 1071931485487497224) (lf 17114816747) (lf 17114816747))) (node (node (lf 15369412771) (lf 1035935128222482476) (lf 15369412771) (lf 15369412771)) (node (lf 17114325167) (lf 9371954881531346681884) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 1153019920025387016) (lf 15906709733) (lf 15906709733)) (node (lf 70926620958785) (lf 792718202181648410) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 110512261243017) (lf 3522869) (lf 1153024867290447932) (lf 110512261243017)) (node (lf 1062952877965025420) (lf 954848892573876252) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 778319) (lf 8265105207707556298792) (lf 778319) (lf 778319)) (node (lf 9298240007368016167116) (lf 1062952878165819452) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10268893331) (lf 3424615) (lf 10268893331) (lf 10268893331)) (node (lf 466983) (lf 1135030261064368224) (lf 466983) (lf 466983)) (node (lf 8255135771) (lf 8264979113515059462196) (lf 8255135771) (lf 8255135771)) (node (lf 8389566549) (lf 5682227753418909384712) (lf 8389566549) (lf 8389566549))) (node (node (lf 1288081174635470870) (lf 878296495538143256) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 35738221977645) (lf 6641539521041959993372) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918370892693662) (lf 1080990368768245846) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792889672658288700) (lf 8191048000041778364428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11342766215) (lf 1135014320561684532) (lf 11342766215) (lf 11342766215)) (node (lf 106115557171377) (lf 8412526032412612132894) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777123) (lf 1112510063635562508) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224555201) (lf 8191237158922709663770) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 112161729937549) (lf 3408193) (lf 1071964470836330564) (lf 112161729937549)) (node (lf 35737416605737) (lf 131952670801960) (lf 35737416605737) (lf 35737416605737)) (node (lf 12470404365078758055954) (lf 9371729710346070769708) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 140203907735727) (lf 999906881429028932) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1515673) (lf 3342703) (lf 1515673) (lf 1515673)) (node (lf 2023591) (lf 8486204919017992585240) (lf 2023591) (lf 2023591)) (node (lf 51133398294557) (lf 1117002671233892410) (lf 51133398294557) (lf 51133398294557)) (node (lf 991351) (lf 8191047997842755108872) (lf 991351) (lf 991351))) (node (node (lf 12953313437) (lf 1008913529384468508) (lf 12953313437) (lf 12953313437)) (node (lf 106115557138605) (lf 9297915703657241051164) (lf 106115557138605) (lf 106115557138605)) (node (lf 17248821469) (lf 1117024664419237990) (lf 17248821469) (lf 17248821469)) (node (lf 9445872513900345131196) (lf 8560136003903971360780) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 89464347826477860678582280) (lf 131954483134528) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 178127595151364) (lf 9298194927933650157598) (lf 178127595151364) (lf 178127595151364)) (node (lf 136905372803303) (lf 846775146571595802) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 8707908122574102265882) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3293467) (lf 1062946276331094064) (lf 1204359)) (node (lf 7181033517) (lf 1035945575126450262) (lf 7181033517) (lf 7181033517)) (node (lf 15570903176) (lf 8486313014205142695976) (lf 15570903176) (lf 15570903176)) (node (lf 1925227) (lf 1112496871911751728) (lf 1925227) (lf 1925227))) (node (node (lf 11879456909) (lf 3293515) (lf 1044957166320730192) (lf 11879456909)) (node (lf 132504104607913) (lf 1116994971833925690) (lf 132504104607913) (lf 132504104607913)) (node (lf 778327) (lf 8265096202707324796972) (lf 778327) (lf 778327)) (node (lf 1153054011731837160) (lf 135805256138832) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 33537051025421) (lf 3539325) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416524441) (lf 8486313005409049673752) (lf 12416524441) (lf 12416524441)) (node (lf 139103053652125) (lf 1026938376207237206) (lf 139103053652125) (lf 139103053652125)) (node (lf 8523849851) (lf 9445579717244617195528) (lf 8523849851) (lf 8523849851))) (node (node (lf 1008911880251736208) (lf 1008913530189774888) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8523341883) (lf 1117002669220626460) (lf 8523341883) (lf 8523341883)) (node (lf 13134568226422340206660) (lf 74774777298952) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 9445881518900173848766) (lf 9445723834631716569100) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 882808886426894396) (lf 11208302727)) (node (lf 59926672416781) (lf 131956831969382) (lf 59926672416781) (lf 59926672416781)) (node (lf 1053962173398220994) (lf 9371810772940340330536) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1639370194860933164) (lf 882808893070671932) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14295670937) (lf 3162463) (lf 9445777922907221852254) (lf 14295670937)) (node (lf 1466515) (lf 131955623592020) (lf 1466515) (lf 1466515)) (node (lf 8120868889) (lf 9372080991117006307372) (lf 8120868889) (lf 8120868889)) (node (lf 2056419) (lf 1062970470351863900) (lf 2056419) (lf 2056419))) (node (node (lf 1548445) (lf 107215269789760) (lf 1548445) (lf 1548445)) (node (lf 1126004372998078618) (lf 8412724187497681911832) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664186958) (lf 8265105231896812109908) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846119099) (lf 8707854069482969071624) (lf 16846119099) (lf 16846119099))) (node (node (lf 15369412781) (lf 1144021519279570988) (lf 15369412781) (lf 15369412781)) (node (lf 35738222010417) (lf 1117024659453181980) (lf 35738222010417) (lf 35738222010417)) (node (lf 134706081079493) (lf 1112485874379390988) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002353) (lf 8707655920994969059354) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 900812294652502150) (lf 3473719) (lf 9445723861019995635772) (lf 900812294652502150)) (node (lf 11879702695) (lf 1116978479159509020) (lf 11879702695) (lf 11879702695)) (node (lf 1827023) (lf 9298167911833444024360) (lf 1827023) (lf 1827023)) (node (lf 9298226494919463764140) (lf 1153024867290284083) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642899) (lf 3309929) (lf 14429642899) (lf 14429642899)) (node (lf 1515699) (lf 131956831551590) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 1035937877538422836) (lf 16846135515) (lf 16846135515)) (node (lf 7852433461) (lf 630578719991365640) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966579355) (lf 954870333587488792) (lf 14966579355) (lf 14966579355)) (node (lf 68723839311901) (lf 8412426952121298173980) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690051153) (lf 1080989269927690336) (lf 53332690051153) (lf 53332690051153)) (node (lf 139105067180221) (lf 6936768482219049484300) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 11745419399) (lf 954870335869190202) (lf 11745419399) (lf 11745419399)) (node (lf 17248559293) (lf 9150422816960100646942) (lf 17248559293) (lf 17248559293)) (node (lf 1108013067185963174) (lf 1112516660705427468) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 141303419248833) (lf 990876586591518746) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11745239175) (lf 3178821) (lf 8707854102468317904964) (lf 11745239175)) (node (lf 1369129474381430824) (lf 963864887921655852) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430134419) (lf 7084387488397454164012) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017742) (lf 1062957276212330564) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 32437673631771) (lf 3424627) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 8486213926217247342616) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057693) (lf 8412724206189379584058) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 9445426594857286320136) (lf 2040055) (lf 2040055))) (node (node (lf 15100797081) (lf 1144021518205829148) (lf 15100797081) (lf 15100797081)) (node (lf 139101174472861) (lf 9150359765465805717532) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778806307) (lf 1144050660901109880) (lf 6778806307) (lf 6778806307)) (node (lf 9445872510601273245884) (lf 8117450174931155845132) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15637749927) (lf 116561655914580) (lf 15637749927) (lf 15637749927)) (node (lf 125908377247941) (lf 6641602578033813061672) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608430249) (lf 882790197346467866) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227913) (lf 8117414165925346115632) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597587) (lf 3522845) (lf 8560280138883256778800) (lf 1597587)) (node (lf 1342130966965370924) (lf 1144031966183538774) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 876635) (lf 7084387486198430908456) (lf 876635) (lf 876635)) (node (lf 909419) (lf 1112510066051481648) (lf 909419) (lf 909419))) (node (node (lf 10109185075051814371347) (lf 3244369) (lf 1062977062656868432) (lf 10109185075051814371347)) (node (lf 8855234388183685070992) (lf 1116998270368809024) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135254830145746) (lf 8265105209906579554348) (lf 135254830145746) (lf 135254830145746)) (node (lf 1153054011731804336) (lf 135805524607056) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1279072875734867994) (lf 3441023) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 1531963) (lf 8486340027006813945880) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811278492) (lf 1117015866312949856) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523833451) (lf 8560172030501967134728) (lf 8523833451) (lf 8523833451))) (node (node (lf 319523) (lf 1116999921246863400) (lf 319523) (lf 319523)) (node (lf 12953575611) (lf 9150539909450900865052) (lf 12953575611) (lf 12953575611)) (node (lf 130307766132963) (lf 999897532694511624) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841377) (lf 8707908114877520871436) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9740061028098481635332) (lf 3260721) (lf 8707746011679214305340) (lf 9740061028098481635332)) (node (lf 15906250925) (lf 136355549569144) (lf 15906250925) (lf 15906250925)) (node (lf 15906611405) (lf 1035937876733116456) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091627) (lf 103366106153020) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 116560313385106) (lf 3514795) (lf 116560313385106) (lf 116560313385106)) (node (lf 12685090997) (lf 1035945571703898198) (lf 12685090997) (lf 12685090997)) (node (lf 1549304248956272664) (lf 1035937877135769646) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1859763) (lf 1112518865231642718) (lf 1859763) (lf 1859763))) (node (node (lf 14832607389) (lf 123158389719136) (lf 14832607389) (lf 14832607389)) (node (lf 35738222026781) (lf 9150611964845915668504) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025162911) (lf 1080990368634028116) (lf 123710025162911) (lf 123710025162911)) (node (lf 68727732019293) (lf 8781650052977196253192) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 125356406571170) (lf 131954482987054) (lf 125356406571170) (lf 125356406571170)) (node (lf 11806492703664705601592) (lf 8264898036627138740254) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9003074085041039229124) (lf 1112496869495832588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358969537) (lf 8117414153830718210074) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 147336437276676) (lf 3440955) (lf 9445732868219250393148) (lf 147336437276676)) (node (lf 16040468655) (lf 963857191340261406) (lf 16040468655) (lf 16040468655)) (node (lf 22549241934) (lf 9150620980841263448104) (lf 22549241934) (lf 22549241934)) (node (lf 69826438291503) (lf 107757508788275) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7895918115861830975622) (lf 3260781) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023609) (lf 139654084034686) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 1080981570393391156) (lf 14967070875) (lf 14967070875)) (node (lf 16712114357) (lf 8707493781512778776584) (lf 16712114357) (lf 16712114357))) (node (node (lf 14966841503) (lf 1116999920173121560) (lf 14966841503) (lf 14966841503)) (node (lf 95507501207548606221221916) (lf 6641584557038233780252) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329681) (lf 1117024664016584800) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653533) (lf 8191147079233580695564) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1384489) (lf 1135014320964337722) (lf 1384489) (lf 1384489)) (node (lf 17248559281) (lf 1080981568916996126) (lf 17248559281) (lf 17248559281)) (node (lf 66527500755045) (lf 1112518859728715788) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506746634698944) (lf 1071941381092147226) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 113260302041222) (lf 3293509) (lf 8781650085962545086532) (lf 113260302041222)) (node (lf 132503030849709) (lf 1116987275252531244) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241820741) (lf 1080969475228434476) (lf 6241820741) (lf 6241820741)) (node (lf 9372026984762097385646) (lf 1153029268759904324) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543129) (lf 8264898033328603856920) (lf 4362543129) (lf 4362543129)) (node (lf 105181121531399715726983196) (lf 1135039059975962682) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2039929) (lf 8117360100739585015816) (lf 2039929) (lf 2039929))) (node (node (lf 12953297049) (lf 1008913529518686238) (lf 12953297049) (lf 12953297049)) (node (lf 139100905906333) (lf 8264952078723155656732) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 806221308240166920) (lf 15772475619) (lf 15772475619)) (node (lf 115457138711704186634616894) (lf 8781532961585907662860) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12416589993) (lf 126457260564582) (lf 12416589993) (lf 12416589993)) (node (lf 1026937276964839618) (lf 6641611585233067819048) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 136904835899593) (lf 990890334647713818) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195149) (lf 8781496952580097933360) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 4630585349) (lf 3375401) (lf 8707863098672456384560) (lf 4630585349)) (node (lf 4094042157) (lf 1117015865977405536) (lf 4094042157) (lf 4094042157)) (node (lf 1794253) (lf 9150422822457658785832) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 1112516663121346608) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403111059) (lf 3162451) (lf 1153051255569743952) (lf 10403111059)) (node (lf 1466419) (lf 123158725263456) (lf 1466419) (lf 1466419)) (node (lf 6510272597) (lf 1080987067414741036) (lf 6510272597) (lf 6510272597)) (node (lf 2023669) (lf 135805658841168) (lf 2023669) (lf 2023669))) (node (node (lf 12684861595) (lf 107212585435160) (lf 12684861595) (lf 12684861595)) (node (lf 94905178124558541550665754) (lf 1008916277895102488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034719) (lf 1117018065336205412) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114833147) (lf 990866690986868744) (lf 17114833147) (lf 17114833147))) (node (node (lf 11611218083) (lf 878307491996762156) (lf 11611218083) (lf 11611218083)) (node (lf 12819325103) (lf 9371909845535072895004) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 1062947927477813256) (lf 15906676963) (lf 15906676963)) (node (lf 70927023611969) (lf 9445795892225754628108) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1188972293469052934) (lf 3391797) (lf 999902477678149692) (lf 1188972293469052934)) (node (lf 12684992653) (lf 1144050657881211000) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 1144024267790204968) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 1112510066856788028) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 3457381) (lf 2080579607) (lf 2080579607)) (node (lf 16443220149) (lf 1026943870007279712) (lf 16443220149) (lf 16443220149)) (node (lf 6241869907) (lf 9150620984139798331438) (lf 6241869907) (lf 6241869907)) (node (lf 8389599349) (lf 1112519965414375528) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730829) (lf 138551552508028) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860085) (lf 9298194924635115274264) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161194702) (lf 8486511197877514797142) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68727329366109) (lf 6493947545257412608012) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6912548903) (lf 878307492533633076) (lf 6912548903) (lf 6912548903)) (node (lf 12953575613) (lf 8264916051025648255006) (lf 12953575613) (lf 12953575613)) (node (lf 7047274535) (lf 135799081926668) (lf 7047274535) (lf 7047274535)) (node (lf 141304224751841) (lf 8781496940485470027802) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 112711552868493) (lf 3277117) (lf 990899676335702084) (lf 112711552868493)) (node (lf 1450033) (lf 1144001176435408926) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 9372062974519473537064) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 990899676335603763) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253527) (lf 3211631) (lf 1253527) (lf 1253527)) (node (lf 1564839) (lf 5829873772398985314328) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 963880283903017018) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 6936669400828223897608) (lf 16443547861) (lf 16443547861))) (node (node (lf 14966579351) (lf 878307490923020316) (lf 14966579351) (lf 14966579351)) (node (lf 106115557187757) (lf 7822176177757792567324) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838161) (lf 1080990369707769956) (lf 8657838161) (lf 8657838161)) (node (lf 139104664527037) (lf 9445525676248111906828) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10920724719606218145800) (lf 963877535526600768) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1859779) (lf 9298167906335885885470) (lf 1859779) (lf 1859779)) (node (lf 1621361843598295080) (lf 1153019920293822476) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3227907) (lf 8707854079378573721626) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9731940489) (lf 3227975) (lf 8781713136357328388164) (lf 9731940489)) (node (lf 132504104607919) (lf 837768496401563700) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916741) (lf 954873083708735532) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107185) (lf 120954265763920) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10404369013426501148690) (lf 3449251) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120639513) (lf 7895981166252251250712) (lf 8120639513) (lf 8120639513)) (node (lf 123709890978005) (lf 1080987068756918336) (lf 123709890978005) (lf 123709890978005)) (node (lf 113643749955258445950943288) (lf 9445525674049088651272) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15101075613) (lf 1144021518340046878) (lf 15101075613) (lf 15101075613)) (node (lf 9298023808194401632412) (lf 8264979100320919928860) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930430972003) (lf 1112473779482869768) (lf 59930430972003) (lf 59930430972003)) (node (lf 141304358887647) (lf 1044912086343876620) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15637881001) (lf 139651400097918) (lf 15637881001) (lf 15637881001)) (node (lf 179227241070598) (lf 8264925063722461151272) (lf 179227241070598) (lf 179227241070598)) (node (lf 136905372803241) (lf 1112516661644951578) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326221) (lf 8191237171017337569328) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286727) (lf 3162395) (lf 990888681219424304) (lf 286727)) (node (lf 128105521160329) (lf 1117009268907638868) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490487432) (lf 6862999535715749363752) (lf 13490487432) (lf 13490487432)) (node (lf 9150634525732254580904) (lf 846775148047990832) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1450129) (lf 3195211) (lf 1062970465587003472) (lf 1450129)) (node (lf 132504104607917) (lf 1026922979286351930) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364932) (lf 1117002670294368300) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507057856689) (lf 135804584968272) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 981886983818403986) (lf 3391869) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526441) (lf 6862999526919656341528) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 9372081002112122585152) (lf 123709890928797) (lf 123709890928797)) (node (lf 1121531563521933496) (lf 8560136001704948105224) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 864778000343957648) (lf 109964250382376) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 4362592287) (lf 1008916278163537948) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918533) (lf 1112496869227397128) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881521099734106334) (lf 8560280119092047478796) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 319495) (lf 3162411) (lf 8781713125362212110384) (lf 319495)) (node (lf 7315234829) (lf 1117018065000661092) (lf 7315234829) (lf 7315234829)) (node (lf 1794243) (lf 8265006128515753967656) (lf 1794243) (lf 1794243)) (node (lf 68726792478821) (lf 1153019922709741616) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 14295670931) (lf 3244381) (lf 8707908158857985982556) (lf 14295670931)) (node (lf 1482931) (lf 138551888052348) (lf 1482931) (lf 1482931)) (node (lf 8120885273) (lf 1144046258291195948) (lf 8120885273) (lf 8120885273)) (node (lf 2056439) (lf 999920075568562268) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 107214061830190) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126004373065261234) (lf 8265105198911463276568) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 52232909938719) (lf 139654084493438) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114816731) (lf 1152996279988125704) (lf 17114816731) (lf 17114816731))) (node (node (lf 12148121769) (lf 131954482970668) (lf 12148121769) (lf 12148121769)) (node (lf 17114325151) (lf 8486529180390187106332) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644037) (lf 806229005090111500) (lf 134705812644037) (lf 134705812644037)) (node (lf 14167680482238421467232) (lf 8117360110635189665818) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 756688309946753158) (lf 3359031) (lf 8191345264005464424508) (lf 756688309946753158)) (node (lf 1433647) (lf 963856091828633628) (lf 1433647) (lf 1433647)) (node (lf 909391) (lf 9150548923247225389096) (lf 909391) (lf 909391)) (node (lf 9298240007368016167084) (lf 1112518862949941308) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671562903) (lf 3457383) (lf 10671562903) (lf 10671562903)) (node (lf 466967) (lf 1144037460319125600) (lf 466967) (lf 466967)) (node (lf 104576584825608357357961242) (lf 9150422829054728552500) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566517) (lf 6493884492663606050824) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671579287) (lf 878304192119652376) (lf 10671579287) (lf 10671579287)) (node (lf 35738221977629) (lf 6862900449926877265948) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371950412022486253726) (lf 1117024663345496150) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852565098911132447113276) (lf 8559982881516640485388) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15503532199) (lf 1144021519816441908) (lf 15503532199) (lf 15503532199)) (node (lf 12953559225) (lf 9150395795362336374814) (lf 12953559225) (lf 12953559225)) (node (lf 131407277777063) (lf 999897532962947084) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303956250849) (lf 8560172040397571784730) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 918828892453732493) (lf 3440961) (lf 1153029265336959044) (lf 918828892453732493)) (node (lf 11215908654132681343016) (lf 1116985076229275688) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150867) (lf 6862999537914772619308) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 1112511166905303108) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12416393353) (lf 3482023) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 6198817661073102192664) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725718605853) (lf 1135017069743407162) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040503) (lf 8559982879317617229832) (lf 1040503) (lf 1040503))) (node (node (lf 15100797085) (lf 131954482839580) (lf 15100797085) (lf 15100797085)) (node (lf 139101174472885) (lf 6862963500321660567580) (lf 139101174472885) (lf 139101174472885)) (node (lf 140752589668572) (lf 1135039062928752742) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445872513900345000124) (lf 8707709956493916209164) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10920940896786848227336) (lf 1116999922857476160) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 117111747322053) (lf 1144046257351671838) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789404873) (lf 846761400327438362) (lf 132506789404873) (lf 132506789404873)) (node (lf 3383707) (lf 8781713113267584204826) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335431) (lf 3326235) (lf 1071953475720052784) (lf 1335431)) (node (lf 7181131821) (lf 131955758227542) (lf 7181131821) (lf 7181131821)) (node (lf 127556839309448) (lf 9150395800859894513704) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449976939) (lf 98418102501424) (lf 7449976939) (lf 7449976939))) (node (node (lf 11879456905) (lf 3342667) (lf 1062971565098647632) (lf 11879456905)) (node (lf 132503030800529) (lf 1144016569598197818) (lf 132503030800529) (lf 132503030800529)) (node (lf 6376054867) (lf 8486457131592242069548) (lf 6376054867) (lf 6376054867)) (node (lf 9445818464107210014896) (lf 129749620490291) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 51129237069837) (lf 3359103) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622825) (lf 7896044216647034552344) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976811344076) (lf 1035945575461994582) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8389615723) (lf 882780299124572168) (lf 8389615723) (lf 8389615723))) (node (node (lf 1008911880251703440) (lf 1026927928699289640) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 4228243487) (lf 1135017067730141212) (lf 4228243487) (lf 4228243487)) (node (lf 13134604255219359170628) (lf 135798813491208) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 9408965512754617893054) (lf 8560289126291302236172) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1237127) (lf 3326251) (lf 8117450201319434911804) (lf 1237127)) (node (lf 59927477723149) (lf 1117019164512288870) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832738501) (lf 954873083440300072) (lf 14832738501) (lf 14832738501)) (node (lf 1639378441399517228) (lf 882808889044140092) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14295670941) (lf 3211615) (lf 9445804950002544263272) (lf 14295670941)) (node (lf 1482805) (lf 1135023663994601556) (lf 1482805) (lf 1482805)) (node (lf 8120967193) (lf 8486313017503677579310) (lf 8120967193) (lf 8120967193)) (node (lf 2056403) (lf 1112518865097424988) (lf 2056403) (lf 2056403))) (node (node (lf 1810589) (lf 13423370384) (lf 1810589) (lf 1810589)) (node (lf 1548349) (lf 8486511163792654336024) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 1080981572540874836) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9372081034554964132026) (lf 8781641045777941495816) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 98967590600866) (lf 878307492130979886) (lf 98967590600866) (lf 98967590600866)) (node (lf 70922862567473) (lf 1135039057962696732) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443613413) (lf 846775145632071692) (lf 16443613413) (lf 16443613413)) (node (lf 141304359002337) (lf 9445525683944693301274) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 900812294652559497) (lf 3506487) (lf 8560289152679581302844) (lf 900812294652559497)) (node (lf 131403519221927) (lf 1134992877669023772) (lf 131403519221927) (lf 131403519221927)) (node (lf 1958095) (lf 1080989266169593896) (lf 1958095) (lf 1958095)) (node (lf 9298240007367613317292) (lf 1153024870713393212) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671546503) (lf 3178861) (lf 10671546503) (lf 10671546503)) (node (lf 1564857) (lf 1117019161089736806) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 131954818580532) (lf 14832853147) (lf 14832853147)) (node (lf 16980582645) (lf 8117197971152999383048) (lf 16980582645) (lf 16980582645))) (node (node (lf 1302679) (lf 1008913529116033048) (lf 1302679) (lf 1302679)) (node (lf 68723570810925) (lf 9150296715071022415900) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010329693) (lf 1080990369439334496) (lf 70925010329693) (lf 70925010329693)) (node (lf 139105067049149) (lf 7231916387398939181068) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15503581351) (lf 1008913531397734458) (lf 15503581351) (lf 15503581351)) (node (lf 12953526449) (lf 131954818400286) (lf 12953526449) (lf 12953526449)) (node (lf 1108016365787996326) (lf 1062926485121556492) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 9482770506747171700960) (lf 999883785980477466) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11745353873) (lf 3195205) (lf 8781641078763290329156) (lf 11745353873)) (node (lf 1369129474381414440) (lf 1008900884195442732) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1744981) (lf 900822191598682156) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017710) (lf 1112518863486812228) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 50029725442067) (lf 3473779) (lf 50029725442067) (lf 50029725442067)) (node (lf 3825639449) (lf 9297870665461944008728) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 8486511182484352008250) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 6936768480020026228744) (lf 2089207) (lf 2089207))) (node (node (lf 12953313425) (lf 878294296917508126) (lf 12953313425) (lf 12953313425)) (node (lf 103915996946589) (lf 9297933718055750565916) (lf 103915996946589) (lf 103915996946589)) (node (lf 7181492323) (lf 1144052859924365436) (lf 7181492323) (lf 7181492323)) (node (lf 2089087) (lf 8191237151226128269324) (lf 2089087) (lf 2089087))) (node (node (lf 97318121824393) (lf 117661167542358) (lf 97318121824393) (lf 97318121824393)) (node (lf 954875284611965122) (lf 6862963506918730334248) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136905372803301) (lf 1112496870435356698) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 8191201142220318539824) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597603) (lf 3359007) (lf 8707854091473201627184) (lf 1597603)) (node (lf 1342130966965354530) (lf 1026943873429831776) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 181426532859982) (lf 900822191330246696) (lf 181426532859982) (lf 181426532859982)) (node (lf 1007723) (lf 999897535378866224) (lf 1007723) (lf 1007723))) (node (node (lf 1237139) (lf 3260753) (lf 1071984262045827152) (lf 1237139)) (node (lf 8855301943827497320592) (lf 1135012668878323776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553951382) (lf 1080981569856520236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153054011597586608) (lf 130849266335795) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1279072875734867980) (lf 3539327) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 4094124059) (lf 9150422813661565763608) (lf 4094124059) (lf 4094124059)) (node (lf 9298154428528259072156) (lf 1135030264822464608) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 8523833435) (lf 8707745983091911983112) (lf 8523833435) (lf 8523833435))) (node (node (lf 811043) (lf 1135014319756378152) (lf 811043) (lf 811043)) (node (lf 12953575599) (lf 8265105201110486532124) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425541) (lf 1112511162878771208) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023841345) (lf 8781695091172493295628) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1188963496369373188) (lf 3309873) (lf 8781532987974186729532) (lf 1188963496369373188)) (node (lf 103915728511117) (lf 138554572824700) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832738445) (lf 131954818482216) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639781) (lf 103362079621180) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 116560313417874) (lf 3375461) (lf 116560313417874) (lf 116560313417874)) (node (lf 12685090997) (lf 131955757809750) (lf 12685090997) (lf 12685090997)) (node (lf 1549304248956256280) (lf 1117002670428586030) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1728691) (lf 1153043562411065438) (lf 1728691) (lf 1728691))) (node (node (lf 12684861581) (lf 126456924602470) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311931) (lf 9298185917435860516888) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862815) (lf 9298194957620464107604) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 8781695088973470040072) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125356406571176) (lf 1116999921649516590) (lf 125356406571176) (lf 125356406571176)) (node (lf 11806492703664705601584) (lf 9150341752166807830558) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1892455) (lf 76971183071244) (lf 1892455) (lf 1892455)) (node (lf 141304358904033) (lf 8191201130125690634266) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 147337511018500) (lf 3506491) (lf 8707908141265799938108) (lf 147337511018500)) (node (lf 16040452263) (lf 1008893187614048286) (lf 16040452263) (lf 16040452263)) (node (lf 184724396580942) (lf 1117024660258488360) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538450182222) (lf 107764152664132) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 1135043455203901560) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 9150620987438333214772) (lf 14698569883) (lf 14698569883)) (node (lf 16980549861) (lf 8781280757807751200776) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671579287) (lf 1135014318682636312) (lf 10671579287) (lf 10671579287)) (node (lf 95509714830349899919622172) (lf 6862945485923151052828) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 6510321745) (lf 1135039062526099552) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653501) (lf 8560081960708442816524) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 26940786663433) (lf 1144021520219095098) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933595545776) (lf 8412724190796216795166) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731273498665) (lf 1071933684510515212) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770504547611443392) (lf 1153006175592775706) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 113261375783046) (lf 3342661) (lf 8707908145663846449220) (lf 113261375783046)) (node (lf 106114751783081) (lf 1144008873016803372) (lf 106114751783081) (lf 106114751783081)) (node (lf 7852433477) (lf 9150449846254446313516) (lf 7852433477) (lf 7852433477)) (node (lf 9372022478413690945710) (lf 1153057307447263300) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10404368998033204142098) (lf 3375481) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120705081) (lf 8486258962213521129496) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861148) (lf 1035937878343729216) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8121131113) (lf 8191147077034557440008) (lf 8121131113) (lf 8121131113))) (node (node (lf 15100780697) (lf 131954482855966) (lf 15100780697) (lf 15100780697)) (node (lf 7084401006900703232156) (lf 8486313007608072929308) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 630578722608611336) (lf 15504007331) (lf 15504007331)) (node (lf 115457138711701987074490430) (lf 9445615748240659480588) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11879653513) (lf 16107765955) (lf 11879653513) (lf 11879653513)) (node (lf 6912925775) (lf 6862972514117985091624) (lf 6912925775) (lf 6912925775)) (node (lf 136904835899561) (lf 1112510064575086618) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244301) (lf 9445579739234849751088) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 4630618117) (lf 3408169) (lf 8781650074967428808752) (lf 4630618117)) (node (lf 3288702989) (lf 1135030264486920288) (lf 3288702989) (lf 3288702989)) (node (lf 1925325) (lf 9297996775047603634216) (lf 1925325) (lf 1925325)) (node (lf 16040943843) (lf 1062947930162167856) (lf 16040943843) (lf 16040943843))) (node (node (lf 14161207443) (lf 3227993) (lf 1153052355081388112) (lf 14161207443)) (node (lf 434227) (lf 125357748519012) (lf 434227) (lf 434227)) (node (lf 8120885333) (lf 9150593961442522431532) (lf 8120885333) (lf 8120885333)) (node (lf 2056437) (lf 140746078945331) (lf 2056437) (lf 2056437))) (node (node (lf 14832345243) (lf 107212853870620) (lf 14832345243) (lf 14832345243)) (node (lf 105016045559963) (lf 1117002668952191000) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701911) (lf 131956832010342) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980599019) (lf 999873890375827464) (lf 16980599019) (lf 16980599019))) (node (node (lf 12148088995) (lf 109964250415148) (lf 12148088995) (lf 12148088995)) (node (lf 12819325087) (lf 8412724189696705167388) (lf 12819325087) (lf 12819325087)) (node (lf 15369789637) (lf 1112518859460280328) (lf 15369789637) (lf 15369789637)) (node (lf 70926889590881) (lf 9445804899425009385484) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1188972293469052932) (lf 3424565) (lf 1044938474622943292) (lf 1188972293469052932)) (node (lf 15906349229) (lf 1144052856904466556) (lf 15906349229) (lf 15906349229)) (node (lf 663631) (lf 7896161319033439420456) (lf 663631) (lf 663631)) (node (lf 139104396091565) (lf 999902483382517820) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838675991) (lf 3539301) (lf 5838675991) (lf 5838675991)) (node (lf 16443220149) (lf 1035951069262037088) (lf 16443220149) (lf 16443220149)) (node (lf 6241869851) (lf 9298194936729743179822) (lf 6241869851) (lf 6241869851)) (node (lf 8121131109) (lf 1153057309863182440) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 139651064135806) (lf 1302559) (lf 1302559)) (node (lf 33539064438813) (lf 1135039057694261272) (lf 33539064438813) (lf 33539064438813)) (node (lf 8265145767599913156766) (lf 1080987070233313366) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68726792364093) (lf 7231817308207136849932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6912598055) (lf 109964250480692) (lf 6912598055) (lf 6912598055)) (node (lf 12953575601) (lf 9371720695450234617886) (lf 12953575601) (lf 12953575601)) (node (lf 7449927779) (lf 990868890009886732) (lf 7449927779) (lf 7449927779)) (node (lf 141304224751809) (lf 9445579727140221845530) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 112711552966797) (lf 3309885) (lf 999906875724660804) (lf 112711552966797)) (node (lf 26941189365801) (lf 837761899331797032) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 9372080988917983051816) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735783) (lf 990899682174271556) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268893321) (lf 3244399) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 6198808653873847435288) (lf 1564823) (lf 1564823)) (node (lf 68725987057755) (lf 1008916280176803898) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547829) (lf 7231817306008113594376) (lf 16443547829) (lf 16443547829))) (node (node (lf 14966841503) (lf 109964250284060) (lf 14966841503) (lf 14966841503)) (node (lf 103916399665309) (lf 8264898035527627112476) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345490653) (lf 9150621013826612281444) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664395965) (lf 7231970430594467725324) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10920940896786848227366) (lf 1008913531800387648) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1613893) (lf 9150611968144450551838) (lf 1613893) (lf 1613893)) (node (lf 132506789404901) (lf 1153057303689166860) (lf 132506789404901) (lf 132506789404901)) (node (lf 3252619) (lf 8781641055673546145818) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1187981) (lf 3260743) (lf 9445795923012080205892) (lf 1187981)) (node (lf 132503030849681) (lf 109963243552820) (lf 132503030849681) (lf 132503030849681)) (node (lf 134705007206597) (lf 963880282963492908) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363561) (lf 135804450734160) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 102815008792731) (lf 3539321) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 8264916047727113371672) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766869) (lf 9150593972437638709312) (lf 139103053766869) (lf 139103053766869)) (node (lf 141303956185273) (lf 7231970428395444469768) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12953264273) (lf 878296496611885096) (lf 12953264273) (lf 12953264273)) (node (lf 9298010295745849426076) (lf 9150422815860589019164) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 57731139264581) (lf 806241099449761800) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304358887615) (lf 1062926485121794060) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15637749897) (lf 963886881576763476) (lf 15637749897) (lf 15637749897)) (node (lf 179227241136134) (lf 8412499016312405999656) (lf 179227241136134) (lf 179227241136134)) (node (lf 132506789159081) (lf 1062947928685772826) (lf 132506789159081) (lf 132506789159081)) (node (lf 3358995) (lf 8560172052492199690288) (lf 3358995) (lf 3358995)))))))
set_option maxRecDepth 524288 in
private def p35501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ee3be8672a473158488cc42f223148de36c86b8a46b1c8c193523387ba1ae2916c9032459489e08d922700c548c690492290c5d48be60f8331182148b6468862ea457153c27b520988264822914d0f3119d489e20e8102a44b038c0245223848e0ea41355221862a085290fc46f09f14876470885ca43721843fe521981c602ca90bc10d00b147768ee862ea42b20cc13551dda3ba233a452c9031149484e0078358a42315ec1fa48c5918a23f448a520f8efa150c2a084d1241b1bcc24c51eb91a2240c8f5520b91aa43a427b5209862e0852903c4c90a854816264877d0abe150a901c561086e04cc26485430a2214543c186d90ec94806014807d00e947fe1ec84330b560fc28fec099225147ee00d91e886b30d641578245035d47e62ae845aa3ef00a40418074a3eb026426a8102a3e71ff4430889b08b547c621b807f220d47be00d8056a3db470444c51eb9126116a8f4c41323b1479e37986ef0a8d47960af83a500f5172e16c86b50b95478e0fd804ca3c3021c12a8076908b006c01c480b91c2202a060c0f901f603044228144a3bf01643f991dd9202201c18b80f8a3b71df42a151d9a396015a8ebc2310525475639f822f0226474e31782c900b147461e183d305cd473e20d91cd855a0aac00c51cb859218ba8e4d1b7217d471e2ab8f84a1ef006c0ed90f6a38b1cc431751c38fb219943e951c1916620da8dfc1530a7d46f644d88ab08a6104427950a5a37a46fc2a88557214946fe8de908b0a96424a8dec5530aba156484151bb840e039c02651b9885e12041f751b7829e054417351b5837a42c22a2c8b311ad15062a284230a811976331865d085946ce0668496a2831bbc1d091408f171bbc3c5432585520c928d8c5610a2946be02b91ad8ffa218444d8454a35711bc1f151a98ffa184c430888f911e105a8d3c2bb06f546968c38892a347007c8d0c057233f114c8cec7fd10c2226a8cdc30501610c961cf832490a70e6c1eb47058dda1c1218ec2a10e260e2c076831d1023214c4888811022943f637690fca333015c8cbc7f700721fb647a87ec8e131bb418585fb0e1145963768708921f459448751959206234286dc6ed21b5450e8a182b0a3270c4486d51898bfa46228c8c2a101da0c728c7c2a106394636431918b9222243a8c4c6ed061e1c0a8c3c90310dd461688783e4a307007c8be8054a1fb180487e518188ce12628bfc05722fb0f8c3fe886110ed45ee4568901112121a6434886b121920fe47e883ea2f32444429514f8be6453a8bbc5e922e545d636d80b6a2e7071c2e651718b2a1ae289cc6ed061e44e28b7c6ed0bee1c0a8b6c6ed2271440e150838b01da1b9417e80bd220545ae1d28670a2ab1b5c8aa5169860e0e6c14683d6a207050c422c2cb220620623f2c7e510890ac614f82b0a2cf1bbc38e8786a2cb244447b482391ce208a8b1c2a90e520cb28b0c86711f723f447d515f8dae1d9a8aec5f10d2d45261549148a2b71c743b251598c8606ca8abc63d0365455631c8764a2a720f447c515185121a5a8a7c6d70c7216d43568762a29b1b6c3b3514b8fca21a28a4c3950649231e47388c6a28f1bb4368914505a21c0a474c6ed0daa0c1438147e78fce23a434d51458ae217328a1c865107b242441e51418e521e2a89fd0d50565211e3f38847059544f6433882191fa2082460c911118144ee0e786610b9d44e63678702900b1ac417347e38fc62012860c2a9218144de15486ef0e521ae2860c729218144d61b281b2a2672304488881ca263089c309862ea25f1c743c4512d960612a457d512b8332074a894c4cf02051db60a58147020e0aa419386a705cd1da63b6869f0ed1449e5ac8c0906763052892c6ed0da22c92891c2a906494476376911ca2431b643b550d3870a0ee416590d310c531063768c40a23f1bc40e585770b95447618786d30e0d446e6808d6b0f2e35b288cc12f0902144288bc0990205445636e85b4919b0c3410443d18256018a1e0c3d107820b9a3f0c7e11199444e120843900c9444687690f1221f234c886c8f510e1442e16e83d6a21310dc883c13900c544161858708a20723f442551018dda43f287fc43300c943f6187870896632cc416f878ca1f71a7c3578486988f08cc0324b318dde125c35787869657071c2e74b25861e1c1a591cb23164a2cac24e8b3098870c443844c4186221c1a61fcb27188e312c24e8c42964f2c9c622849f18812c9e25184a9187d2c8e5908b27093e2c8a590c4a309522c8287cc6d10e0143de02b826921eb1fd44818832a1e7240441350f18b0a00741f250ef80ae1f7e3fb87df10e20f92876c5850c5943ae3fc90e991c222a2873c7e11059439630c842ca1c7038c05850e189a21ae2414c9031051437e0118038a1bb18541258212a1b71b3c38250d9921223aa43cc90110f1435e309862ca1ab0b2c41d90d39222211a868c1f70095433e0ff804aa19b16ec64150c5874e1c7486250cb81c20b9a864c901100d0b2646b88b30ff50b1e16382c90769431e27486c50e89431637785370f5e1e2a861c6f1038e0b9a860c3a106590ca61d08729065142fe227807a8343068400c50bd88660fc285dc6ef0cd242e60e785d098af35942eb8c569a9b35342ea8d4ea16f032c24b50b5840607c417350b385d60cc41d950b18ad2170a0cec19d0031) (ReplayFast.packedGroup 6 0xd6410e80c109320eac79192311dc10306209908f210603047e743ab887e00d422383590756209a24cc777210e1cec24c4827887e087401a843d00fe01d4006922700f2091c8f8841304d620cc48188d1104e1ddc3174827843a4a5418b8fd28eef1ce439f83ad21150eae01a843d00fe01d4006922700f2096421f821d005e00c42238445075e0eac24c43ad80ea00bc2b1920e87570eac1d79123048e104c1d687770c5d126603a802f1d2a42742b1877d24ae150426884988eef0ebc1d488cf11a224044818827106609a40ed92091be237cc7eb8fd105ce158c3be867f0dfe1f5a1d6c337069229a45458a7d0cca19840d381ad151e2a2452f8a870dce1ddc2eb81bd118a42c21acc43d00fe01d4006922700f2091c8f88413213642247ea822b01831cfc9184035888a10fc01a813f02a605247e7821d1ef6043420891de806b235c222843f087a47dc01a810b06b20304766810d23fa3b821acc3592106044c7bd435982160d647bc811123ea3d021acc10b021a044c94840c18182042c1ac8f7b021a47f47e74359905a10f42b084c9240a479c91e83ad06b120b60858f7f021a47f47e943ad843a10f420987390c5e47ec46c83ad100f218441c43ad9b72087412e826b04de091c0ea807b001e00c401782e7048a0ae40d7435982163e0c0869284818310f48fb83af01823b3478f8f270226481478e40c1869a0ebc10e843d06b203041d691fb0226421a1d6cf791f06044492b84d51e810d667bd91fb211d030621e92051f0647ec84e4035887a47dc21f88d7043a111420980351d9a3c7c79180c123aa3c72060c43d23ee104c9028f270e72474a01ac035087e087422280c106b2420c7bd908f0e7e47ea1acc035018210fc46b821d04ba10f41d68e911d2a421c7bf80590ff622cc41b885f04d609bc12381d500f6003c018802f06b21cec84e91d11d3d0eb601a80c111ae087412e843d08260eb421f821d087a104c20887390e7e3de4845805924ae1fec3f984d5116624047e6928f105a4a5a060c43f11ae0874222843d01823dec7418e87211e47ec02c87310e721fec84988b30aca20dc135826f048e076c03d908d006200bc33f91d10faa1dfc92a40c1887e235c10e825d087a1584264920523ce03047488f7f003601643fd87fd1166218441b885f10ee09ac137824703aa01ec00783590e6200fc83183e50af64932060c21d04ba10f420980c1075b18bc46888d512062384419885d04d609bc12381d5242601ea060c023087e087412e843d0e621ce47c18ea10036016401f87fb0fea419c4598903106e1fac8778039249e09aa01ac43d23ee10fc46b821d082600d40608ecd1e3a475479140c191ae10fc10e843d23ee00d422284132512235c21f821d087a47dc01a83ab075a0ebc1d4844508223a7c4658e8f1d263dfc84e801b24ae016426a87f30fea3f4c4808903062e201c3f580c103ae437a465c43f087a104c208862f11a2234c46a890311ea23844658871115247ec7bc84f908de3e0c2b1877d24ae109c20e84d324221dac36b86cf0fae19fc7be90f107ea3daa908c7d50fa619fc37a8f7d03b643c42ee92111ed53a7e21f873124a21cfc7bf909d0036158c3be80590faa1fd433f89031d3e4252928c43f1ef2422c00d85630efa01643ea87f50cfe240c8428e9f8fd64a6201ac3af088a10fc21e80351e3e4814793403587560eb41d783a9088a10fc74f8f7b211e424c8fd801b0aca016419b87f30fea240448188070fd600d47e78ea3823e47f201ac43f088a3a147408023082200d274fc02307560eb41d78445087e10f42088561099248148f3909d1f063a8c74f8ea123f6006c02c8731066e1ff43f987f5007e2184480890320ce21dc40387eb07c600e423781d70a26030408f8fd691af111c222843f0826426c7c0909102a6475484488d70216043494148d7882610fc223909b04563e0421e84452122054c8fb8f250036015c3fd88b311ae18b42bd87f512061fac3f98901100e20dc8fd91d5211209749288445088e10fc848856100463a5c74d841107520eb419b83ab254200d606081d7006a035c097818aa5433f5408f9282a53f07ec0738046a53b1bfc173520ba41618ba94dc67f207d4a660ed90de91d723ac34d5297900e4a0694080faa52b104c123826b106620a410a5293862e3b82948d1f51f994a3e18b8fcca51b003c0d8528b801e06ba944d0831ef64754847481b916a206a943c4810b560fd2942d1fd1fad4a0e8fe8fd4a503002410b527f800a085a93ec3d9080646e293dc57b0c5949a61ec9268a4f3007c2c290eea4ef1e0c35c5275914a224a939c15b23e949c646889031125488e3ea92230ce5499600f91f300ad00fe2179264807b00fc000803ca4df035c0c7526d822649ae23a9182a30b43b42c29184a4d312041fa526587b24994287526787b20fd2932c47f08f24972931c1c304b50c9e1548326a4c300a403e8076a36313248d8525f80fa442292ed25b085946063799180a4b7188430f86b8a4b3008401b525782a6476a92ad1d105ce1bfc3ec525388de04bc289524f848e07542bd924ea4a309ac137824703aa493e03d800f249b09140d8524b848e0852924c1d50365491e0d982b905cd4916110862ea4871324902915b0a8549060978510a47f035c05951db8ac6476a91ec7850a85)) (q (ReplayFast.packedGroup 6 0x854078888ea3b73ecc2279041217e00848ed903d0982184c44751db8992246a434c7fb0a8a1374307862f0c5a1b0c12588e3238209ac134865b07120bcc3cb870d076a21a43a251b5813202ca859c481085e4464858c3f524ce132c266859f0d712d9e39483a1064d2d0600980b081e7410402882450c262d9c5a080f310952cc62b084c90896150a590c42f151d246e29f891989120fea488c43d010e01e412a8447208524262259242920f10fc9264903887e1152480c22d23f51266227849891fb112c8ed48f5889e495a479c44b247923c637491b491df1bbc59848ed895e2c82475c6e92161170e37485c28dfb1b9437e47758dce1dd23b9c6e70ee5239e2ea8d2285670a7c15948e1870642ca41cc1191071232e1549234917710fc8ef48b5889a232a435c44b240921664358858904b21ac412481590d62052444c8fd11111f6e47e87da90c323f445d482f90c220ba407c861101d213e481884e8017240c00544c7916a131a409c8b5102522f647388bc91b7242447548b99212241a459c909117102564888094902f244440b48ad9166246a42fc8b310bd228647089188fbb23d43ee489f91ea227a43ec8f510f91196480846490972404425489d9202236a446c90111591a6e479869a911723c434d488991da1a6a443c8ef0d35131e45084c688cb227423244179116105a442c889082d213e4438416909b223420b484b910a105a165c84f05951ffe42682ca8fb7212c16540958ffe0252005c7db00151f763ee800aa3271bb48c947098f921c228b9c6f122e545de3789176a36711b48d9512f8dde44ba8b7c30f22dd44ee378913aa28f17848a351458de245128b4c7b922d1310e3768c42a1f31bb487c51058dda4412592c6ed16492cae3788b2a8f0f1bbc3c3432d85520cb2195c2a906551e3e377878e8f131bbc3c447078dda1c1a381c6ed0e051c06376870087df0f641f7478d8dde1e322e6c6f10b9942e637890b88ba31bc42e845c98de217222e7c6f10b9d15e61ee857887e70f641f950b78de642da24ac6f30929125e379849689371bcc24d43f587b20fd2355c44f241d172e35585caa24b17dc89250bd87b242f295bc46f0a2122c647088b0a56b0b9c07292b3857202c2958d1870fd54a6e113904087eb10bc23f85b307e9480e2669202a37f1be4568487181c621be0fb804684033fac4378e391c6a04bc0f7c08701c61dfc10081ef236e4a6c0c3486fa0824a247b08f010046006c943902d10e2042c41c92891ec23ecc113861310de158481e84c111a3123420b83fb110e240c43d486fa37e0fec43d890311a221bc443862f07c6105c39884b908de144a8dfc489091a40f422684c9237d4a3e20c84230a2121c6780802325123d8400d902d025e4a3c47a887110fa0f8c1fd8407091a127481e8561170d4abe3988512a55b021c0a49129031a003404e83bf079e01cc955c24d05cd238e45988e2a553165c2d386b8a54f10bc1f8c3d9081a0fc2943c42f07b24a1c8dc52a58ee2196a8dcc3d923714a8e244848d207a4a8622684c90ac246fa94dd1b7010e0efc13b82e7005e01ca94bc12f01c606423fac9030fe9494e07192528feb1fd494a402d805600b294ac22700ad46e620691b8805b00b41735253a4a602ca948c60f0cb54a3e3fb9284a51302348845285844e016a941c22700b1494e0068046a26744cc0ef5251a21e18b2927c4a1006d488e00f9222a49b006c911523187b246e23f8c8610fe1441e2179106a44746b402a52138e7e13da86cc02310892126165869b21b22122908c1fd05cd483e018825700ed482e36b876a82af055c173520389961ae28fec00901f547d600f90eea3bf11142239090a3bb081c17351d3a1ce2032428c2cb10d62142404c903101146ae00980b49fb3182c30485710ba13a7e2038604919713540ad88ca9d271fac747c9030fe938ee71d8e3d05cd2f461ed842c951f0f641f84a8980364a6253ed02f0e6e40e2194c2a90651297e4ef89eb0f32279a454c8a911c221ca46bc4ab09f1232e08188c5801a01d242ec85d1f0a04447a2485d821a044c7ec4839829247f241bc7270f1520b639f862e904f43d413747fd848a32923bfc029008d12663bf82590ce50eb64bf899d04c6266a1d5c41308221cfc9054035888e111421f843d006a40f4820904302a647dc1d5810b09323d8403f91f100ea01e41d6903b001a09648228769244e018c89187371f6610cc2038bd101da339a24cc10b087e10f4222903d02a647dc780822d003647ec02b87310ffa218443b849920761dde08791f51f65126621f843d088a40f422390431c7238d42b084c9007e144c8d5902c875710fc01a843d088a40f422390432082104c20883ab1ec201fc8f8903b04420eb482287370c5e235447088a90ab213da1d6c15307590eae21f843d088a40f40a991f71e02008c2239043045a006c8fd80590e621fec3fa88b3120620dc3f583ab20761cdc82285630efa495c01c842b03b64a6c91143ab8e6210fc21e8445207a111c8218e391c6a1584264803f205a494c8c1435981c60622060d205240500d6222843f006a0d64060815302923f3c8f8811121050d6601a8445087e104c20880c1027e054c0a4908f1f9e47c410e90830e7e4772060c03500fe111c222843f087a104c8f891f700ea01e40068247244e) (ReplayFast.packedGroup 6 0x8c488887b07f60ff424485bb207e1a1c0fc85a5052a0a6c0db824d04a205941e7817505ce00bc05280d492234814427431381263d8410d85b106262444821821f25f63fac014808303ee011c05481b6a5f7086c10f86151fd64ae60438f01012610c42d88a8f00464ae430e840d0d0e07e4327829b036e1b6c1ea8766a573111c218903b07b21cb496b86490c9a40fc34487670b761c841fe842d10f6113495c50cb81d2432a971c4bb25c54be690d8054a5ef0fec1f1887910d94bd634392ed8b4a1922488c6190862086c2d886490cfa48d2189c21b12220c4a974c1f7036206dc00780a9008d4b7629788b110fd4b5e21885ad0c9a1b649335235843e3faa820c6d90ecd24462188e351c72187430d83f50b621ae423c92668e5b10c434385a30c910c4e21885b10c9a142c9334093812648d4189459983fe011a189c9110125076633f88fd0efa1662049c72d01263d8403f81d9027e05247d98153207a130496b903b111240b48208613082e202c030884d0a8a2214886888f105e4af40a781511c6a38e41198feb25be43b4822903f25d203dc18986ab2086437431784ef25b90c4e0a78151236e474443482b90dfe07f418952e99c6a38e40488009256a43743559042a57b086c030473588660f420ecc0931ec241047198e370e6a194495e92e925da10641ac807f00ea480403c8feb001a00847808247244e00747d98613044212fc427884b03b221ec467886d042a084c1fd83fd21da0f941f1831b032e065422e85c30b0e11ca979c1d504d14bc639b863283b343cc87388cf109a4b7c0ec52ef811a4b3a976c09325ca3d82975c08907a14ba60498f61205a4b9e21992e580fe0f42971c54b09e54b8621588fca5bf1cdc31752bd81263d848f8903a92374ac41f240c188960302430c41900c51cd60498f6100fe1cd40858889205a4b5c81d886104364b6482090430c1e212c95e88cf10da18bc48d84ef1fd6437496ec00507c51cd682090430c1e4b5c81d80931ec201fc39a872d111240b496c92dd1fd638d471c884f111e212c43d88dd101e20bc467862f0e6e41140318419083a01d412590dd001a008401780310cb6002408191d11f6606341fd80f70ac614ac81e52dd92364b6e42588ce9237246c82052d9897e12ec7d988b520791cd60498f6100fe1cd296bc09323e23d8296ad2bf04254af687990e7119e4af442652d1805a011a967c23300c1246e876891b207d4afe417888e9237024c7b0808d208218bc39b904507aa1a2c11981f905352226219806290c3042c030473584360184396c09302563d8234dd2cb20591666215866c897b07ec3bf449183361662239c8db1185119608c911681e71abc9064093812648d44888093a082089c079903b012605247d9810f08ca1fcc02c446581e640ec82086132535024e079903b20821a6c7f5822d012647bc78091f70052020c071844d089e01cc0248047207a410c12381d50976183c396884d119e20c4471862f04ce196c32c87310e6e0ea43b785bb208a40fc2ff86010fa1024e82080f320761a6c7f5822d0ff61fcc2a280932086184c317884b0e6e076695f904481271fec2a287f30d363fac1168e331c6e183c317862d0e6e1cd439e872d23ee3c049678093048e01ec94d891a81271fec47191c10fe6196c32c90f704d209ac2b481d903ae0e241da886710c222243ed858f08e612f4049849108c9246e7d987f30e5a21e40068021109612e425d8103207a05ec48d52cf8fe61fec47191c1243638cc71b92cf048e196c32c826904d615a40ec8389076a212c43384bd11111cb6226903d0976212a34dc359010e410c113869b25a2016c085810f1f66026488b810108461cb403c92d384a20c9a968c08700363c0401488708d37183c7198e370ff6486c2a288e321ce18bc31687350e7a4b3c123865b0cb215a410a838d111e12f434d84bf10b2463a967c079089a40f425d888ea59b007c965c47507c54b2623e86b8a58f0f543418298a36b04648da52c58b3e16cc35c52c389aa23f2960c77d0fa94afe25c84bb11fa40f295ec4e70c5d4aee4718658a57340f425d884ea53712fc42552698b760ff292bc65911c62202926c315042d490e25c84bf222e3eca91ec01b00a9481625f81191f6503ce0799205246b054c222903ca41f10bc934520581e6244648880351fd547ee00f83e2a3bf184c42551db845a47ba5f3c25500f121a606e80e505cd16662cc85c50af10d660438255089e01e2079ce351c724a6c079835923de3c0404180e30efe07ac0fd91b686b303cc0a48fb302a640f426083588a4f12342974359a3524102100c84b0fe503ce100825d253604bc8208e3901e615942b09045207a0d648f78f0123ee020c0148423089e01cc8218693048e183c3b892a30cb6237442784c11f6644a408291b32282352a1acc0f30ac240f42b2820104ba4a6c09790410ff61fcc873887906b2149c85f82470c26085418a884b097213040828fb28a4f008495183fa86b31fcc81e9045208238e482186930c1e1dc41ac8fb32252133c08291b322822f9c6a5852710950d6690d84c1111d03ce94d812f01e647bc780808306b103ce100929b025e41043fd87f32436439c434904301e644a42678105001a0c5485f82470c260852079c87904ba41047d991db048e096489180f30c26))) (q (q (ReplayFast.packedGroup 6 0x12271ac6d5264d1f1606c80e301b2020c0148feb014a024c71a8e391ec24a8c10381f30bfe17e48db91f700e6061c0c48419084a0e5c3e283d6a5470364041877e9fd703640718feaa3c312344535043891a16ec6874feb81b2020c0148feb009140fe05886e101653fae20280d901c63faa81ec153089a47da81dc48d25c61ddc453502d8106113c35591b723ed3fae06c8f61014a024c71a8e39010600a402384310b6207ac0fd91b723ee01cc0c38189084a0e5c1eb87cd0f8b1f143224fb38aca14527b0c0d9014a38d471c81ee9e03113c8f048a7888e16ec1fc47dd8c3a186c35c477790fa229a34dc48d07f503667b080931e021ddc81f869b1fd6036481d933f0fba40b2100c21f0c2a08048f740d981261a6c7f5801b1c6a38e4995902d0ada410c06c844700464a8c1fd887b10fe20e48c388b11f660f8c237903c8adb113c33c86190b4a15b2995c093261f168c907469ba65640ec71c8e3501261a1c99990430036111c987886d26861a6a995d32b012540f60498435014a108c2268511207a15242b284c10a5a1dc4822503f8eee3c047b09347207640fc9a1902d1e023fac3eec01b0fb94b6642788aea07f021c81d903f012638d471c802325b2410c1ac82550cfa1aac8db83cf046a0a5a9a6c3d9086210b296cc0a5010e4b6422385bb07fa21ec9a5c615109d4d1e7b08f010eee4d1c7f5903f266b4cd454453479e02006c0119343205a021c0498435207e4d1c8218619089e095435592fd0cfa4d268a28670a68f024c21a80a5088e16ec30a83fd10f622048c3884f115a0f8c25c846f0a22145c2a485610aca1cc481e90450ee21be43d3523f87c600dc237923ea68b11d41895343a62e024a9a0c7f103aa436299fc4310b462a3a98bc431262d4cae2d284350d0e08d40fc864f0c1606dc3ad8755264f0c14382530183aa035c9934e37802606c2719d30121b11f7623a83e310ee486c92140d98ba6006c0498e351c72169410f91ef0ff61fdc873910d07ca0f8c364846f08e220e47d980d9000e437482186190cf215b6248932a81b31fb405280930c4a38cc71b8039006e0be40eb80d701b202cc04887dd0ada162c45b88470fce0c64124861704294cf68f78e9310894cee7479339843e015a99bc21b00ad18de218859b0b5a0fac90185170c6e10b299ac7eb1d1e490a3bbcf610eee101a999c08706b209543558151029e46dc85a83cf05314cc6011801b0fe61fdc43c87ed221a0ff486c83e507c64cbe2b481bd0b861b24996c8c31166162a995c4350c8a2f463ad874b24062f4435c532982921192993c1b1002602ca992c39d11954c3e052808725b2185442552b9a6022a223bbc09308620f6471a8e390b62499c2068777208618642278679092210b4322923788d248da3bbcf01088e4c3c81d80930b6210c4933846f25723fac3bb9243843e47ba3bbc023003602943f987f70ff221e43f690e907f600dc24684a5207a054c3bb924309e54ae6049823525714c3e9748092a5fb186411a92fca6033a4c8f752e98b62483a052c12b01494816227920082c3134c35c40a5a602020c7b080a5021638d471c92e9205a007c02d87fb0fe61fdc90d90e710f244349029043089e1aac8fb91b702c212f2902d02d2602029404986251c6638dc30a8447111e4c941238213000e48147f5844707c60f941fe85bb261d4c96980808300524c4c039844d029240f42608fb2a40b08d490252e9a602020c0148e351c724ba422786ab23ee46dc0b081fb008d4ba6980808301264ba48219301012610c40528feb262e092c2238615080640fc2dd93238cb2237446f882910fa4374990c00707f94c663aa8644a62f16c454752e9846a16c4974530182564c0291bc721246d4c163f9805aa6034c047808f6100360294085809300464c648219305205a016c3f987f710f21fb488683e307ca15ec98b8feb1512436401b903f03aa19e474f85b7263f12841ff5305a632410c9828f00a63b16c493353058126186422783d9086210b425c8f6100360294085805b0fee1fe43f690e9263a3fac54485b1207e499c33c846f0a021914982903aa63b1fcc43c8093089e1864011867d06b209540a98671207a16dc22283fca637008c33885b707f94c66780802326023d8400d80a50216024c3128e331c6e111c98c902d00b61fec3f987f72436439c43c910d07fa0f8c1f285bb262e4c3c7f553198c2a3c047b0801b014a042c049843126323fac12585b100b6499c3fd87f721ce1fb486c821303aa064c05781b2a6334c0498bc23501254c5638e878ea62701dc0b1807aa6230e84394878ea6034c04988902ca2e316848b853119ec2042c935812f20754c3e3648615088e092c86e888f042a065c22f871b261b162c985c8bd110d231e20c84250c911ffe46387fea613091c1345301a6023d82983c075005e0b9a982c73109f14c0e2338496a603024c21885b124ce3c0400d80a50216016c3fb87ed21b2075405781b6a573185495c52ff8c324bf633e8648a5f7202c20b40a58256029291ac6190cf21922189c1db00724ac41f140a58436024c7b08313014a48d4902c083005207dc023804b02ea0a6c3438404814b3d840529234922311342a140a58436024c04380a506b219f412a8165052d02968218f0104361854097903b010e024c71a8e39088e) (ReplayFast.packedGroup 6 0x1d8a9fbc537074e1e3217ec6e505fa02f43ed40a381460062638c0450bfe1032476c49711d931b611a93f698d7089c111905698d30aa4153940498cf04d41be40c9819231e4635833118e103260648c6d067a31a2064c3370692319a062c0c9018a0062a32c12f090202daa31c01d006d518600f8056a8bf0a9c15680b6a8bb04d43ac8512a80b04d41e6875906f52c7e2c283e48b2b165490140a5803e0292537c0cd003129b65378a6d094629d23a9c7530dba144a58ec70d280a1d1445c891296372c6ca2e8b1d09462c7aa2ec4a7094a345258dcd0b163612bc68950d384c606ec8694ce786a20cec673545b8aa251662208458a737469422a537d8856107433d8644a2ff1b049be4d33a2f22412698c01f22fd34b637886ef0cd92f3e04b80b0862700741894b8b84d600d48e0939a968f2d445a2833d168d2c8e6718b8b01da2f3a476cb2311da34b425284a11a6534b669884ab1a8123b625688ed094e34b29c6c0b901660a9c9c65457805a013268dcc371a36176c6915455891a3d52a29c60f0886212aa28c60f23a94ece9d98456a89f08b4317544d825a0f340c5544ba1d613caa24c89308a9511e2209445a882510e449943ea88312ec220884e8a330004a1145138a26107428c543f8aae114a395c15b0e56004403a51cba396016aa1ec3c9052d50ee08f9128a873113c8fb5437915213e2a1ac317111e20bc10a543381ca0f3c0c8543188ea50be1f188a909e550b63b88ba4a85710e40315429856e02c2a13c613042d4abe00f80571d1e224c3fb910d083a0f8c22d845508de152495791e8a84b008c1fd54238aae11d42299421a34a0f8a930c01f00a921864309260a83f0754422541d889e01daa0dd27508ad50662279260a27b06f42eb81e2964b06bc0d885ef11d11c863c68787059e1a7c382464f8c022c92323c647083e193a38fc4d50209072600c91cd03920b9a1dcd13d077118ee38f872108590fa631d85f107d216d2a0bc3910ee5505600781b4a82709640a88078a823092c10a540f87b210bc216540d886e04cc288540ba24a44741f947af8e3a1ebc3b154098e32463aa03c6c509de1d12a02c70d0ee5500e1a482b0a8031eb41d28665225d4ffe3cb93fd87120ed268ec69f0d4614cc24b82df0f15346632f878c987319743c44c339a3230e461a85d51865346668e85db0bb2346268ecd210bae34729fdc44108a245ec29653f9912a11529fbc6190c954fd638e878aa45712ec91551338fee3a3c886913307c94fce264844b08594fc633e844f0ce14fbe2218454a7db008c9f5c15927d34e9c48153e7874e1e3a9f2c55b08a14f8e42588cf0c5d4f860ca81bf042544ce01187eb10f600dc01c83fd05f244ca9efc82310814dce9b99116a7bb077c9eb858aa7b7021c0a9818ea6671a0499952ad823e4ab29d1c4c927454f662158648a7af22cc40f53d5885614429e9c13900d14f4630e861b2593121496453cf897e4e1a8ded21b23794f3644d8452a79704cc033524d90523a3c3098227109e015c25c8005249a041a93fc8291d1e184c113884f00b2015c078927ea79343a4278538b82324e2a9e3c087029206229e2c6ed0c054f0e2d19234a78311340a98074a6df4b8c25d936e8e57113439553bf82a606329dec7550aca14542158644a777091c03c53b79d1e4edc9dcc89308a54ede01187f30fee21e43f68037094a0fea9dac3d505354ece4258890a76305643079388a75f224422853ad9206226e3f8889aa7571df42a050dfa1be0ff29d4c7550a1d4a9e2d892a6a74f21f444a53498c3219f412a844f0d564d2432453a5a33a01529d1c44d0a7d4e86309939f8c5a4e769388902a737226422a539980364e5e481919d00ad4e5625f884ea727054c1ac491182a624428f1c08706b209548db83cf03ea0a4a86fc5d721bd039e07391e2a723157c28a52cb803a4b2a9c7c033250d06760fd81eb033a4e3604b82e6a5774aec42652fba5f603ea9c5c15b222d03de309888f101e20bc07b50ed844243b29a5c447269505760ae8074a6ff003405a40f7a6fe03da2cdc4d309a2166a9c4c87d110948fe00e923ea70f184c427533f88064cfa9c2c84b119e18b2900d201074649829c1c6130442084a9c0c61304250c6e083831b02054dfe0048212a6fb0bc437e537b85c6096a9bcc5150a221b6438f86b8a6ef020462353758e520e843c45373873e041a9b8c23b00c91cae0ad84d500ea01e4216800d04a21cac084459b8b3616b435c4be781022f9a9b7d0e9082d4db62d581b2a6d7034424d51dd83e64772959c0e7256543b630990eca6d313049b3c44910954aae03a92ab00ed4d9610f90dca6c7095c12c82e6a6c311ec3ee486f80520214437535f82ba4d760af82e6a5570e8c95550d180520214868446d88da4832092c12526b702640835359889a10b29abc42d020e1cae3958326a6ab16ac9075353834a00629a8c4c101ed4d3e2278074a68f00bc01882e681b310c406c5343883a136426b9269a58a499a0acc44724d1055e0ac8156a6571f742165133837a44cc4785327801e06ca951c60f0c59232e21a875b0906145a18dc39f119503662d892fc814b1f7c02a4093812602943e280d886330c6418d88489fd710e497247c58872090403440678872023411d806681b3036407180d90f8a3d860148e398106)) (q (ReplayFast.packedGroup 6 0x3efc9c5c4d5271554de2189266aa6b1fb444a943eaa671dbc336553180461a6aa97d34b10f554b6011952b8fe621e434d5443821e48f47479442a63b10c498e55299126001c4149382aa4f0264084552588ce1252a91c4bb26cd02160148085283919d62bd920e86c70d8c992466f8cea10943375153aa1a454c8bf5521887201a297dc3170c2a4beaa8fc09902011a6e222869aaa3b0234889466b8f1a45041cd837c8ccf199c335842c8e8b1c4c3a2551b8d960ac2a8cc6bf0bb6545e17d86fca9e70e34a795515857606d2a89c5fd0365193e369864eaa231b1c158550f8bfa4402a86c6c10561542e3df830b21b554260fb81b0aa0f1b3c38055058e26463aa81c3a50f1954063cb87758e1a1dd2a7fc37b29fb0e7419651fd9c6a44040d94211a1e6432410a8211082a47f2a7dc745117223e2a7cc7590a2953de38c877498db19f463654f58af60292a79c7190a461dd2a78c6d529e10ee617983b903bd53c61828706a43b48743fc54ef8ec2192a49ac3db28f5214e49a80188f6b0c2c3da8852a44f052408d922700c6003420c8074a1eb09ac87a805aa9db1b4c62054eb8f0205542a154e99886440402751d3897e0c5c0a391d31a75539ea438058a537224c48140e1a5363c5c0708e6d1cde12f604180e9a05a03a425e54e582924812293c4bb0a4d538e04494bea9c3185432c54df84d20bcc1355365a06a08a47b940e1a0c641f407093650d215376114811300b14d9694d8f1700524d947b9807d29b7038c9ebc0490bfe011a9b2d3d710523a3c070900129b600149b254db81c24ce4800529b81c2400494d8f730036418ca6cc9032676224aa6bc01b298f015ca5dce8f27af224c9f7475f8ebe1ae29e3c12d01614eee3ac94b6a4b3035c92c529b825601fc8f8906d00c601848318419083a086c11e90352536240c449889110124eb47e4814900ea003491353ad897e0c5c0a3800927754a6e08893291f9141de21486769a8308f40344d3d875e531a69dc6152821226e011889b120531163e1819090df185494d40e181c23dcc095886e953f110c2ad873b27ca49d427b486f81c24bbc7b9430d88520062070c087061a39b473780e1153e3c5c0148c4500e6094412690cb10dd31160b6877e953f2a7c0f2c033080d038683180e10036079422d8893112a3a3c3f6923d188a035c0118036988b042c0c893c707923f24086903483cb41dc83140e1a0c63c5c81e90730aa23c5c54f80e1061a1dfa070cf1700523c0483e903d20e60c3412e80e1080a126c24685d30be217ec2f38d3b1a82311469e86bf05f617042df81e527ae162254fd3ad1ee62a7c944906c953f418c54f93ad1ee602342ab8a9ca75b2a7c8318087153a41dea5d8f17275a41dc0a993db089a09f403c53ad8036021c83180d729ae41cc9e08021275a00daa6bc55120c552ee81e90778aa241ca48cc9190a8d2a9e1cd844d0f192a7e54f90770d1641fc340907d010e535c7b994d920da2a9c81a812d1486043c7e494bb116a052404c81010ee2450455454d9a0fe41f42b090730ee22aa4477848d1535535e0438a9f20ee1a2ca6b910920d9535e043907f154e530481a4aa789ba0cbc39d8769154d507612a941ca9ab141405b54d39ee6088c81a4aa58132119426b9129207e121c0594a9f810e0c3454f82550d06113c83f86f90ba601dc0078aa511d243e40d94a9f8ba60c3434687c70ba6298455285db0bb22a7ca668aa0a9a31e7432d54cf888e524a92bc44724ae524a472c82f11c953362b885c8861b0c3483154cb825e0632186c30d03ee3c5a186c28d04f20a3c0ea8e6d1cde10fc01194cb08aa224c448889510f222343f694930b6e0c342a494cd030e04fc0a9814f029205448398fc9216a130483b884f0a620564306876f20fa113c33b54cd81ae00f2186ce6d1cde06440c6830d03d246daa65c10b120e04ac7b9489b913600e2a64c90311364362a63c73b06ad531610f8f72a987439c10b54c1826208dc0304147862e044407d409d813a051c08154bf82620182a5ec2bb035d52ee7e490732973048c93954b7825a0f341c054b583d606640d754b3a1d60162a41c615290552c62d7859d0d7152be2268074a95b01ec0b88076a8b31534a2c54ab8886110483a53d9883a4f62a54c2f10565529e39f860f23955296150838b10a1528e2f3913aa9430dac3b450df803a224c4488895230e21e43f690df07c9527e2218456a93b184c8884b1fa7362c7aa4dc5a50872090491a44178c26089418b8417109a202c87380fb0012509a96ec023091a4b741fd53bba19243cc07c8211027e4eeaa4cc01d07c5525e2018a8ea92b15a42c2861108e623aa9f0d3e111d518d621a842b0c6a145aa49c02307f952461168056a91f042c95b51e9845a47a2a46c075031e00bc01891d0a917169432352f989ee22ae97c88aaa897512c02d548983b621129d4c7570c8d0f161e281f50535157e264855f2751521e8ce8902a90b056c08454838ee2195a22cc55d08b1520622383fa993f46ac0da4c8d993e12b4646547f864e041a99bce8f266d467e8cf8054a8fb15a4424547b81964832a3cd46f016d4f369e68036a8ef29342548a48a8eb0ff4a39d3a708a951c605a946f802606ca9bfd37f008d51b62179266a8d7075401e54698ec21d7c2da5467827602e2a02c5050db2) (q (ReplayFast.packedGroup 6 0x4d769b190bf2ba24d72b05c36f0365582643a854521d9581e25f9452a073155c25f9038ac0b183ca35889128b5580e24380b4a6f70b7c9bd56018c26435c92888cf000a43cc9c140498092166420252fb89824beaaffc3492ad557f615382ab036552fe11e94beabf70ab415380b4abf3091c91451ed88aa47b413455f7854e0aac35286b50b6a06caafac0df012e02caaf9c5bb2b9157c61fc83fb0002009c1f283e311d61b242388472abdf07ec0f582e6abdb048c08355eb8442435c86e857b032657a60d981b105760912af3d59f11214e6e21f939aabcb118423993e0a453161430982212452001492855e39132238cae4415782ae3a8aaf0c60f24a1577e25f8111082d48a68769229270557761ce825aab931854ae455db802606baa33c2bb28cd5766115882c918b11340ad88c50211435e11090d6abaf092c32d53e38c1e4f8aaeac25902be42faae9d453112148460f69210aba3171c89555cf8132048c05855cd899e0412a93c4d52a4d572e2d486b8a6f34de421655c984961962092c4cf0249571e01491ccab8b094403c8399052d570e15382ab0369570600f810f2b7e43ae875805a82bb00bc0ae55bf897e043c27b55bd8dde1bcc0a98546ab770aecadd4f0b84463c2aaddc12d255556e6204892ea5570f241c0504b883a10ac3254fdf80624aaa7decfbd021a044c7ef4fbd9f7a043c82555af846a1a1c2d281f9278a06dc15395ae8c6b10d432386350c9956de2338486ab6b110c22c517da2fa016aa61c01f021a0c5ca61805aab6712fc25d8ee4ab63110c22090a2ab5f021c46395af049a094498383cf04060a6aad7c08700ee01e414a802f2b5b054485a55ab81c61dfa97ac08704aa55fca098619089e19f433992f5052e1ac41ea878aab53101402555a7847253baad2c4350c8a10ac287556188325582ad1c4472849568621f90df8046437a783c2231e0d567e220946b8982212a64fc2bb193e06dc06b946aab3b06dca0a959b851e09e403b5367897618549b3559980460562acbc4bf09763f3aacac2a705520dfaac9c2ad0552041a958c1b7036a075400980b1016e035c237803d25625262ac8c01f235d563e23a8d30ab1b052403a921d88464ca21aac05b243a0d52894c11f02922314894558b8132048c15d80b6ab1300a4912c0832449554e00f87df2aa5561e1f191a5a34a116aac2c41d08561932ac1c6f9096d56060cc81b0aaff11340a98078aafb005c0d7557b856a06daabcc419084a1932983d1b7260d4bd612a844f0c324bd4a0e8673052a0a5c03c80cf074e0c1c86153c58de24f12abbc12d10d2061aabac22303dd55ce21a8761026a46c2ab8c89d11214a9622492a494ef1dc453b555b803e556c481556f8ace0632552c1191549529e11794a6a1a70bcc869466ba2ce19aa8e9c21d23a54b7622292dca9071124a4153bd886a4ef2ab6c44327c9076622581d8aad70bc48a94147897e051aa75c56329d54fc6110949ca42f08bc90b52f584aa4fc2152c23525e902561528094aa1b0bc4a86522780fe489aa80c3892a0153de1c694f6a9531b04a5455698aca5172430c07d10c150261c69408a827113ca094be7889e2f9a961c14d258523c62eb88f0a4a349441f251e5889a47929e9c43727a5559e3de9192aacb10cc933556381964602248c61f092146ce37991b2a2df1b448b75561884a192aaafc2bb036d2b6e30a821695332b6454c87a115b55576aad8454a9df10d4a77555ba34a0f92a61c7fb0c2a530a22bc55508ad556610f8d30aaaf0f948d293eeaaab1b7c2da548f81c646d28b5d16b0cd9344e24686f91a25518e26490558ac21442826c5ab07e541168fd948f24c13fde01194629ed310fca494f0d823a0c7c0a581009ca7053426a811d0205393e2d281b083df07bc8224e4d86221c120f7d29b1c9a3c340148083278241542208e8f209a3da47298e4f0aa2114c246889110f20fec0008055021607bc8268ff71ed1554e00f9338a60316ec5665259803e508a826d04d1c9a3c347298e4f01c64b94095841908360184014877f24020672826ce4d00fa3c3281cd453275d39369808f691c9a47c48264e4d9c9a40e423a93011ed201fcaa98e4d2072024c00e949910ee44343f888952aaa516482a8153278249640c45555a60204ac7b455538046152472690390126007421f84531126224444a918710f21fb4a4c9551a49e0feaaa7c4532a9b4e1c449554b88ea4b8a980d30120894d1600e93449fef4ce47fb554981420062980ce4d207200744818893230e0f942bd949908de3a3c02b821b00aa042c44a87ed004643649809462aa8f38d43055545845a49e2919c3db2465550600e9422a4e7008491f505b84821932726ce4d00fe55027dfc12124e53936aa08e4d217a416c2d58fbf1c9a1a5c551505baa8239462198c469c9b550487f8fbf01260f7c0198023087e240c4498891232a21e4a4983fb0126416c21f821b1c9a3944309884b0c5a18bc38884610d8615a444388bd0b1e174c20655438da61c0292ec3d908f213f492e47f5888611543fa8892aa83024c7df905b1ed254fe11393989d27006c5448e93292154f625d844510954b4e26c807925a6547aa9dc6710cde0e9c31095398a6e1e2a7dfc09325d2413421f80230862155c229889311223a3c43c869b20aa4b947b4923d021e) (ReplayFast.packedGroup 6 0x4ac20e92b5073a53ac3498b22856f428415b84410aa2593c8f8922700fe1aaca09844f1c2a3e9c70984c1260e123409588691e6604fcb2d852e856f47c4913844f00fe0f7c8098e191c2e3ea496584750aae12fc43990e909e213cc398873f02160adc7f750a182a6588485050cb8aae4692228c43f08a142868f8807f0d56504c2278e151c264c1c09588691e6540e603f94bf006a595a7f0c5630a850adea0986ab260e21a415b83c701720dec87d832c89d347c42749621215258949f744e98ca213a27edc61324a13cd609592b49e6701d400680b105fe061a77dc2b9017137d618b8a4089d34cbc4814049a1da01246fa9641087e13a477d922723e23b6c81c8ef489d337d40249641244e47c479984e92c9e3cd2274d227087e01fc2268153278255fc010803109d12466906854689d3091c12d83a509d212e425f94eb1dd63bb448c95b49e6747c49138df5009259047978ee30c1e3ccc6cb8f289e6737d4024843f00fe11340a993c12afe0084018825b074a246422885490a863cc620e83d09233224c448938710f212e448c4f2b9e56593c7d4901f1d6b155cb038eb49e57404cad88fa72c0a406275ac443275d37d602496411e7210fc91391f11dd23cb425f855701ef18549d9404981ee37d4024922723e23b6c77a84bf0aae10fcaa7404980fe504c3558029240a053c024925f2c9e385470990cb2bf2011a024d03d07be386470b80489beb01fc355941307be3be47108e1f009103de07b8eb49b2f579ca2d40f781ee365c010965f1bea3a9ea2d93a70d3537d66cb802f001e489c03f8df51d4e56cc8504ea7aafe091c309822109d212e425f88f51dda37e62ab92df24e21142274c2210c264e1c42592d51126233c436800508a213a41364df5a3e201fc3559413089e36446c98f29260e55fc1238f2b24220884b00857b2a51365e8f892271b2e593cab88ee29b2f01fc2278077048e01d40a793c10d56504c6cb8d951e62088498392112c0215ec09592b5057251ba07bc07f0d56504c014925f240a53940a780f70882593c6fc8ea71e6655346fa4ea7888255346fb4df981ee497ca0c824729ca55c47ed40f7887e01fca0986ab005240f492f9419048e48140a78ea7027e53947f091dd1e66473c6fc822100c612fc08580f6a3bb47746fd4fe180fe504c3558029207a497ca0c8247240a053c75394e51fc2477625f90a18aae553a753cea91d4e4284799d0cb23ba011a75ac07f28261aac2278eb51b3a367c98382d3244e47c47748f2d097e4ee47999663001a0084b09887b0d35598e75a93b91e6647c403f844f00ea04fca2d8f3308823cb42ab9664a77347c47968557244e3ba425f807f28261aac2278d9d1b3e4c1c16993c1001a10fc9dc96139e5a11d42ab8d9f1b3a2294279810b25693ad603f802924be481409f96132cc63ad42a6844108a25996448888d0a4d4896014840524493ad681e86ab28260f7c75a8048acc71aaca0983df1d5e01268658048acc340542dd9018abf3385470995ee9e6b57e42218f34acbf01fca5f8034abf33cd47728f290c1e092c25f960704424b54436889127c6001422884e989d20f8a914c6f30dde1502795cf291e5657e4abf4f31a4523cc2b2ec1a701713f6e9148fda9fc348a47f050a1a4524282b2cc5bb1459584e8e783d0a8e7213c46e50ed887e43b4b208ec71eb251cc7aa965921da590476394731eaa1544b098452acb74e1c45756139eb251cc7aa88931072584c79e5473803a51cca118f52a8e74a84244947328495966b278f5290d7054c43550ed887e43b4b2bd62508a95956072886904b24722b29c5512c4a114ab28c73f022213dab09c4c1270d43b6b208ed52c2643b476756138aae11d4b278ed1087e114444988912c264e2c42584bf1d89593e23a855728b6224cb099440a1db35d46bc90ed001a00840178031087e593c43e889528b61144768855d025e11342648ed929d64ad2b27c69b07f63b4424492a0a1db20e476290ed1da255c6220954da8b61304aa650ed889a054c2b084c900f6150c123876f21da3b5c221860f27de55c432d50ed889a054c876807aac9b0524a1d564b856a091218cc493063143b6328824721d95926ae891c8ac8f2254a2d40498052020c0245645a4e218cab21c39707ad59061ef963f810600a40718048ac7b46dc8168073031e443e1cb825a8c630f948878630ac771044262936307f958e643c9530ac6f15ec0da549590f2212ca4a83fcac6b183cb19c447109558c63078447109d58be24689eeac5b0e6c3c65471806e00e406b81d528e158ae123938291171224a1244c7898e222ab14c4bb270d4eb608893aca65f008c21f801d1126224444a95a1230e21e43f6949907ca524c9978038ac4f240cb12c893230e526444a87ed112221e421f9623a84a12847fb5621803a10fca11561f827e14c2b0ec21b238949160cd857884db184c922420d841a09b2b0dc46108e558662ab845aa56f132495b539189924e42b0bc22b0e7e5856307862eac2710548c388a507c2189c27856118f061cbab07c013016d58362bd83e0abcb02dc00981b4a6b704849ad532d8ad24cb42e15529857206ca9b1c8db118623c2876d0ed087e54a422a50ed9aee35cc21f84550c260884449889110964654414887921da435c31783fb07fa161c2c087112bc9))))) (q (q (q (ReplayFast.packedGroup 6 0x11d48868f1d10723b8443c8445091a36ec30895f0993f01241168d3108ea11c4024801f29221fec2a291332c823cd41168d3108de327c309938b003e52443fb87ed0fe621e43fd8545045a34c423791f50b02161c2bd8651238a39f473c8fcd21b2008cb1d94711096481615d8034a38b471496a4c9f9e3a327c96a4f3580923cd490252bd90f21fb49274f358af6012411696412266007c79a8f2523de34c43f987f708de11d443c87ed257a54c484852bda1124a842449425004600d415d94709e6b0124b209133257a22ec307822d003e524469887f30fee212c3f684b9265221e49278f34a57b0124b2091330c1e08b400f94911a621fec3f987f708de11d42a288790fda513c39892bd25ab158481c52bd9e3a493ead18023249d48260ea9308a40b08b48fa51dd857604ecb0795e883b3054c0ec50cf8052020c86751d3862e08428e7c01f272d44ce02490f1803e5362876c4410aa2468a0abc1571f49428608f95cca07304bc2894fe18e6e472a79acee11b763c7a795c245026a058c1b5818a9b771114a354db787ba066c00c42b5856a0b9a64fc7312261234622195909153007c58f480784463fca18cc46f1072327c7d6810d1fe505a621f913282c704d428940e985fe0b9a035c01f2ab6240c2bd8893266e06c2024c04907be01ac074816300fe489c7e98fa51faa183c8f894bf1f9a024caec88d32c7e44349658ee082c703a403580491efe3d447a08f8102920f7c41c8f7902c64b2c18c41638442183c43a886d0a8a439c9b395d91a763dec0498315023a1c7a074c06b0092058c9138fd31f4a01fc355844f2826489c6f88df3260e0b4c074416380d601247bf8f511e82113c0a491f71d9a20e47bc92cb10da21e443a85450c26088496f8f83258654c47bd406b80d601fc0b491f1009252fc049880702c6401c8078475097e044439f9635114613e20b1c807009201ac03f94bf0126058c0b491f1006a22a425f8111207122a6844860f04560c5c1258d3b21ce43cc414884d119e237425c84c104da196c84187390ede11347f0908a900f0124035807f297e024c0b1816923e2113ca0986ab240a01e403a8247001a00bc45490071de6044411288069153024c01a95df1cfe39ec79a416382a605a403591f100fe0124a5f809311a2590445490072012058c77948d1809201ac03f94bf0126054c0b491f11e5612fc08890a0915301fca5f809302a647c4b2088a911a211d425f81110e7e50dc96548d180fe1aac227814f02a247c41ef8e7f1cf64c1c9f89085092248440958869057202e495a90fb0026026cae581b2915308ac78f8f1d098204442a583ab082d05a60358049201a05a48f890871b76091c03f94bf012600d4454909b02564af46db48a982224814791821d100f0c5c10882b790da4b2a0b4c153211e47c4843807f07be52fcb1f80931e46058e08892cb1152552a035c0491efe01ac7c0816302d2201c7bd903d056e3b347bc92cb097e43b2403c3df09821234b18887b2b460c66b1f8ecc856f113481e85612afe3b34123831882d301247bf8f5100d63e043078dbd1b720f7c0a88153029e3dec260844928d6223c467886d105e58fc76690f11efa4844af5416380923dfc0358f811ea2183c0b180831d9a092c11082b702d23dec2608449111e212c403882f119e09a40ea95ea82d33d447c0824b1efe11342b0831882c7020c766801d0c1e36f46dc815102a6053c0b8816302d23dec26084491096233c43692cb07ca0f8c8788f790af611bc7be80b30a264844b0e8e3681d70914642406b8092113c03591f71d9a00747a88f7f07be184c11093f11efa03ac7bc84bf259621d443688770a8a212c3f892df1f0619fc15b8247217e101c01a8021079a00e41318cf8856f3de496588770fe23dfc30984bf10da212c43a90e71ea24fc47be8221003a0f7c9c09209000e064c0498039006e075406b812d057657a405880b90b5203f604d848681d7184c6de8db901d60034010802f006204bc95a80fd0ac2132447940eba17e184c22791f71d9a0f7c2038023025e03ac07ecf7b09820ada075c259089e03ac2b084c90a861e0c332832d164501ae0248f511efe05440a98f7b098201ac7bd861301fa008415bc44511a103f66de8db9089e1aac983929f01fa3b32035c04901063b3400e806b00de058c0a98f7b029e05446de8db91ea23dfc9f88f7d24225744b2492b50026111415b50edac6a21b2850c0932072403c2238416a073024c01a841681d301fc35591f11f9a37c46f994bf0126184c110873f025603a495a82b91dc2004c00e93f10c623f442bd921103653cae8039083211213043078449109a439c09594bf00c2024c10d8e19862e34ea70bc3150e620dea70ac1531d0e3a0c8db4dbb80fe01e420c83d09b6f12fca5f809323a6185400492d489d311340a9807a873b15943494319888e4a8426484890a86568c3b7888111c64a4215bcf7f0c2651ac43683e50af606ccb2581b081fb504c6de844f1b721aac98382e9003a36dc6dd93c100ea01dc7bd813f0292091c222861304423d04260946b270e4b54447886d10f600240cb8195101e0f94a1280fd0b0e123c18c4049a1da01242749039056e489c8f88f2b23e2489c2749039056e01fc226815327820574abf800d006258841ef8033080e38547d38e1307a2) (ReplayFast.packedGroup 6 0x161494693c10b9e10246418bf318e606f41dc8383071231bc9888c889a2f183c00f92510b0a234484c461183f20934113808707be3a143458c9f0c2223440498cd31a2e3a7c37886ed080e182274fc09304a20934043801f243a44a49838e7b208a3a0a68bc247003e345c2c08df29a2f007c1238e9f049a021c8db8d170b023f3c8228fcc9a2f0f542b294ca99a70b5468b46118d160f540fc8087003e0f7c0a9856322660634669810b0c2257f2742c1f9048e02140438625003e01441ef8fd9193e3a140f7872b11a2424c8228839211541169b3811326091cae043844d0e5644a421d4fd983f2183c00f827524a215ec71b90291fb13f6e845964d1fad3f661238085003e3a140f7964d16d623448454e9f8b0237c2742c1ef003e23449394d8d8aca4ab268bc6ff080e3f62669c251049a021c226856327b64c1c20383111fb113960fc868b0535021604283df11a60214669822709ca007c74283590292021c3558e8d1d163f448f1861304625062272c22719a602142729097293a3c92272c08519a6089c3c886250d1a007c1ef860f2bc216142048c85088e08c42728093210a47d441c8fd099a7089c8e744178982043420b4c81ab42240a469c40521a1178639c96148b8f22649f74085810e081404244e58e6e007c30796152396233c469884b221a13941f14085810a1cdc3c88087003e0f7c0fc8227080e178412a844f06b21a04a0993b90532053c30683cf0c6215ec2e345e187be021411385e1080e1cdc26e87910c4a334c2b391e50a9e345c64082310ed1334e04282270e6e1e4400f83df277615ec6c645e1810a089c0fc801f2bc22dac2bd88d1208902163c8808707be07e46698255089e0d64042868128264ee4abf8299029e05ac31083cf02e6126c3c5866f080e171c2f08b1a99a7089c00f8fdb07be58fc2bd81f9044e1e44043801f07be4eec6698c9f1d3e479487690890126184c8fa88391fa93a7e0fc808719a6327c1ef87910af64eec113801f0c1e234404987390c5e508446784490ee2227432b85b71d3d334e1ef87910af64eec0fc8227010e101c45d93f123ae334c8f2959101264ebc3098739245a21ea669c08703f2089c2bd83df0f224eec20393f123ae22ec00f860f2b22024c39c91cb0c5e233c46a889d114250843b886570b6e181c37a8e350e421ea41a38cd2a843508484151d78792475aa10c83920523f3ca0cd1f501254fc63c8827504a209f40db878d18e638d4644879b190d4eee0fc8087278255fc007928d080e09d4aa381b2a773021c12a957f282634b433993330d621e2a9d7d5311e4947968f29090a6bb101c5354205840a56aa702c49501a9380e7018e0505cd4cde39b9614a66323a40d9532fa43647ba2e3c6050c164f142e387050d4a0b9a6cdcd9b1b320b9a0b1c56102c521c60478870a6131bbc33752d5aba64fba95ec2bb24f14ac620a84f0a55f1ce45695279968252f2939c5811fad496671a81b2a40b04bc92951f9a3de1fec2a29130a3eb1ce408691caa3cb15749324c9f8792327a8eec8952b6943be2bd90eea38b104c31751338dda1bbc3eb5045812640a6118955e818f031c0c84f359e6a144a063c0c70319407630791109e6b53b43ec4f2b846256ea742c61323093a0621f92589cfb508422a4e79ab1e3c726c4c01f1b11363630986309b1311d4089917c993f08c414d4b6b8226529a403d3e7031505a600f81688b030c5c0868211260911de747918720890c6637386e90cad055e15d95ce814b008caa840498632086c23b8157201a012400f96411df2201c15d812d256215ec1f2910d112a0294a2d901c814b11dc0ab900d0092007c18c8807025a590477c821b05764ac42bd83e5221a2254052938b1f5a043c80b93bb23f240a218cc47702ae403470f8e210092007c02896411df234c402b90ed08de11d43fb901d202e1fb48868153025e15841f285810af613a464f886b04ae40a4b2a855d1e560c645b54c9f82ae11dc024900d2c823be4876901d003e015c3fb87ed221a34c423a9017025e16040a984c9089a15842a191e508de4e2c7d692d51d1e224c0289027225e110ca2e87ab08a63fcc254810d048a2db20abc049044e01240ab801f00ae1fdc3f68d31193e12ac7fb41578092089c23b83df2c7e055c0248d3121da11bc23a8ef71dea04bc2b084c9255e144264fc04924ca055e024822702ae11dc024801f1a62015c8fa927908ea1fcc3fb857b2016401c43c87ed221a04bc2c0846f1c22383c00f8023249e54c486c923f28e2403c80481d5012e0ae49ae461180b615ec3ef415788ee3bcc7088e0f0092007c028822700ae34c48fa92790ff611bc23a857b2016439c80381ff23ba57a41228093032606640db942705720c5c0ab4477809244ccb2084771e46007c3088651043e4ce4698846f003e1fdc88683e50af61fb40118a8928e248149984611a26611dc84d913308ee0124b208f23043e007c8f78d310fe64af43fb4477809208b430891ef0fe621e46988475193e44cc23b953121051606006927288ef20e4024822d0c2247bc3fb87ed0fe621e48998f3523ea16042bd8d3108e211dc2378c9f0ca20144a9890d900463a047428fcf03aa075cb1d91dd006a5252308cc9f1e6a590489980491e3e36246c68651045a007ca4891f51a6249e43f987f70b02)) (q (ReplayFast.packedGroup 6 0x58061ec82ab055a006401082a700fe4fc6af585b11b5e06cc0ea843f260a35d415482a7055a51946e0855708a6224c4488895101221e43f6869b0072371c00193f1028e369aae5d3051b3a572c10d939925ce3742ae5c2d9059a0aac15396009ca30aac1538871010e572c6ce8e511ba2006ca10821b035e0754a64561587920ddab09c2a9055a052408e8100ac0b05240805601836a06bc2d58208abf3087c6e855f18862168c32255ed843e08746d755eb847e56821a3c347180d57a618b8deaabcf097402455e5803a226aaf0c1db113504e62408138aba71ad435282ab054e08cc72895952b9f16d40da559584665652ac8c13b2b21572e11a95a0ab771d5c1bc55a5846a564aad0c2ab054e16c40da559583f2234a9b6c2ab054e4db2ac9c1f711a556463b09594a8bf095422786190cfa19c209cc13928bd231626a88c4a2874c1470548e18662450c470530580524c12ac1c6c70e8955c63639142aa434654898424384865482aa8c4cf2b25551e00f822300b6530c3f980092a5343240a3552781660c0c05b42c985924a8a857c8cf114618b4279857b08de0fca437c59f0c451e068648225215e21ba191c099064657b237fc7d90faa1bfc3c082e6a9eb1cc48ec45e1845e1782590c5ab1641539644a810b0fda49e2938d39d2c29168693885e08b2b16842ca54cba97601627eecb2b299a3f72a53c60f273d524611881f905765242a4ec871237152562118516a92302dc00994bca4f3006c15d802321b200dc0ea80d724f140a60fc85ab205113960fc84e4a8e3056c03d545d8446016a272c68b09ca0a5412683c0a86f103498b5337aada49c499b5273a4e654c2a10ceb700ad5066223848d2a621dc443f88b10a594dc621c9370a7e3056ca9353bb813257b29d8c44727614ee625d9389a71254c2990d531097654ba438c02910e1237e30784470cb2237446f882910fa4c849c053b78fba327a926c09924994ebe000869aa7531954109530587b2473279bc6891e6d4bfe8f0927390fa591a923c6af0ec9032e065849a82bb11340ae52419b52369c173523f888611047c9522d9d823b0c1734169829205a2915c3d50aca064290ec48d07f1434600f8e8f230e01541f283e3021643421e5c239079548160848103023a0c9a1e5c68907951d7e3a7875e900b1a9c40251f5825a0aec1bb51e588f6026c05951998576466288fc43524813f7688f81b081eb03d407c8009082a085a5cacb95021a044c7ee4b959f76043c8244b938aba560a5aecb5d172617645ca51a583ea07a4173519987ca0f8c2bd846f2bc938de71b923ea25321f441550eb87ca0f8c868c57b08de18d20e4c1c9039a0b9a85ac7550aca5692639cc7305120a1c5484c7394d60a4463950af862e4112856c23914a142ae34386470c924bfc14d82950c36542c85c8602a0ab464ca858190a08b104420992809fb3132409790549e77007c08990eb1e753f5e09683c903213cee39d922a9e6f1d542b287d49d6f10fc9db4e9f84724ea2725c42b0a2d380e04792048edb1db488b4d8d821653d268bc099023202c2669d1a507c9327e3b084350c993226354848698c3156c3fc8a61a1d256fa528c7610c69131e24584c684a738d438286d10365093e173824f05320e6c339424f849e094a091c123222d0f2e1e5829a91a70a9c15581ae84a7094c17348d187ca0f8c2bd846f04620aec09d95e48c2342d414a4417a1b61c143698516877357f4007802f248d03a615380e8876f568c43c87f2840b15ecaad419580625742042c195010a0f7c4694195810a021c1024169823a061a042c19502d23c040108359029e021c12a94130d560214963822703aa07d4309801f233246146cd4085832a021c0b482552afe02141138613003e49442c2909921da42b20cac169010e09540ca81f9258d06560b4844f0d02089c04382552afe504c04293b90c421e2c33786f126663a848768eb682d3021c0b4957f032a0edc113801f0c2649442c283b9212d05a60b48231044e065404383df081e29aa0b4c01f010a089c1db81950c26105c123825d02d2425c74c8e9d012616142c086311faa1cfc6c6908882d3184c00f918502d23cda20bd185215d0ee687690aa832b0edc1138085010e09742e9819503f23f5c20b41958ba60edc1138085010e09741ef824d03f2105c3458c9f19a6007c11383b7048e0934128861104ba021c042841707aa0f7c203805714a22a4453087fb070e0ee48738195270118460a4814f1c0616047258e49236d161e311842c882f007c79d909f02d305a402b43b79d3e021c308957f003e089c868860f010a09741ef8d17081222ec1ea8417065e08c48eb829718e631845958385076e320c92888670caa161c47d8c890f66321c17b86fc882f021cabf801f21a2105c41c88d1208a024a20bc01f21a223448468093082e3f4274fc0870c2255fc11388bb03f2475c74f8fd787aa1a2c14c4e9f810e55fc04281ef1d3e052490e80789d3f234484984171fad3a169b488908e57044c0868fcc8c231844123801f044e4344042862500a20f7c68b8e8508123f6446880931d163a3474f872b1b1a4112868c60f23094116846904521093f661188c849d3f183c00f88d1012616047e891111dc13a1604282270c22345c1ea824d0c1e021c12e801f07be09d413c92510af6) (q (ReplayFast.packedGroup 6 0x10dc44e88711fdd22760498443113a3d8c21b904b209e473c818933f08064144590904708aa224c74791952c620164273944ea09f227410f8f62a097024c221904f1c8316ecaf18902913b10dc44e8d9d20a1227621b86251ba240c40498e3f1c82227421b80931c7e21c47f784431f6e57cc8274e4191224fba71fc4371c7e414c72084bc9f6f100c8ff4c479b3a374221bc437188e01fc7b14f0584824f4a623c4371e0a006c6238057043e021c7f74c4781263c1400d8eb6963f1a243aa904b1f6510de7828437188d184609592ce886f10dc8298611086a10e421890471ec640c458f95591fdd2c7e00d967104364bd2308c09320a218447b1801b2cd240c4b3693968c23414421b90530832024c7208e3f086640c400e8049087e08cc3088b1f209d1846a0e802f04aa1a04ae28610886f10dca4f8f62886f4d248288433086e40c482380490126110c22a889125de581c0908fb6a93f024c9a490510c1e006cb349031085e411c94a82270fe63a3c8ec94531126137ca4f5669810a01229a4c0930886107421a84390862411c7b1903126523edc30a9640988f59cc78296691fde311cb3780930436413c9a493ed20a559ceb348fef2b5e311ab37cf052cde3d8c00d9671a72e024ab37d6691fde4dc4623566d843643fc1138f62988f414404996691fde3c14623953f1ec559ae1139396acd33c141e88f630126536600d94d8a79b10fc9e652db8c1e4b6c951544f8c1e513a690c5bb1a414c0e37c81ee98ff14d49814c7d98fa321c24f8c7eaccf038c0968186accb38d40584d8984523622aacc4752ab1582eb0581b0acc719941d2878887470e8c12d427984f2498ab2fcd6f2235596e88d965b1adf1e6c6b7565b8f26340a6b7c7a11add595e13b83072c85595663a8ca50f2e329ab25c7f7221a4b32191c4d90645441e03f91069f671d547d952c7810e095496356498cea435ab23c44b0cee19c43be8696a473132491c5641803e12fc42587f327d158ee407888ea8770534a1d563782b6150a960c56325814c361ec8405125d15ae2b586270e1e4c32b0ac10f2479581612391d2ac03006c02d455f886a157a2bbc1cb0aee1732701c4811c0557fe09595fb81122222af7c2b1022a204c42155e98f9217bc38155a586161b443e58704a7bf1e84aff41e385624f7c0f1547f85de0aca9b1c5ef21f14ace374856926c5322604c92b31912569487d802d28fe02b406f82e72bde06640d980190dba48caa3fc09921f640fc0ab848708d251fa644c69d1911569635b86a5090d2ec60878de897472ec45d6879917452a5e3c98a96aab7082c540552987b210bc9f943a380ee0e8c03a5421a64e01329f4c10f00a94afe086822900b54a063698704901f203c4179280a37b4fa47b44a4180ce189435886a505520a9c1e48a41046204d43b183789d8307e49b64df5825a29026c1c02905b20b5cae3825b084201da671cce10416495a548d109025657b211dd2bf042d08de15482ad02920464080406b854e338c8de406780d608dc6c18a911b6610e40338e0b1d824bac6c240679bea0aa4033823b011a04c408d8a692bd238b2760c03304ba333e16c82cd1d82333c2d282089beb5474705821d1c5a318609887c4952301ac11b8d8305520a9c6fa821b043e088c7058e2d2b4a556c1e495cb1b0a397c1bc8a910216047400d87311cea01546308dea9beb01ac6c195291bea50846c255ed8d4a1adc15382ad090e02daa94c2a7055a000c00d8d8501c602c4085812d025e046402c8e2d1cbe37aca9487f2a3074fbc44991af1052363600290dc80d708dc0358d8d05560a9c11a81b49b1b08dc03595ed1b1a460aaf6c23700d608d411b806b2b9615ec8c1801f07ca21dc886921b112a015c11193ef25ea3922ae5c2a9054e0f2411c8376aab708e4ac8523b89aa0aa41569484a45b112c91d518385560a9cad282352a3a35d400e8dff1bb258dcaab4dff846a4bd2671c23503f216940db4ccf85560a9c12081b480d737fc11b8d83199e15ec03582d9059a16941048ec12ab6372a667c2ab054e57f40da81d504360904af291cf1ae901ae16c82cd0ba6082415582a9054e3fac0d781b3047e18f43218409199e338c692833d00d636ba760c2ab054e09040d74eb3823e5542756c619086a4fca6ffcd831beb1a9435b82a7055a038c05895fb025e121a6cec089222508de6c18e6d046e36746e8c871009108de6c18e6d009208dc22184411d824e4c7594237846e37446c18e6d0092021c6fa810b24c23a3c44984531bfe054c2a88eb29bff08dc6e88d831cda01240438df5021649843fb87ed0fe621e48c1801d05b20b5c16682db06b2493c9164df585520ab46fa96051bfd37d611b8dd105522904722810d1be9290615482a7079208c41bb42378552572c70f808d244e37fc09582371c8a0c5c520910902223ab211bc2a9054e08dcb0a55cb9b06579c73655bb854e0ab4a3253f18866046c03151bd85b20b34ad09601046a0822548c2a9054e08e4add4a7f950229fc1988a909ca32b342ec8a649b073944ae593f107b20aac15680190042360c8de933d03aa58028dec21b2b41360e9828d7f055a0a9ca328d9100a257ac98e8d832bda11bc08980590aae46f2b00c2ab054e16c40d953f1886258041e883d905560ab400c8021054e4fc2b0ec48d1b8d) (ReplayFast.packedGroup 6 0x12a45d085d916bd0e462e986f1077e038c074840b039507460c180a9064e239c53a8287049e0a2c0568a870ede074453887910f860e420e8c5d30d3a15c40e886df014229d41438aa8950f1a7436f80a901420c9c53a8287049e0a2c2e98a870ae20744554d35307b23f7433e85b483a31bc40e883bf01d12a1e55487b914e32a1c55e8a7116b617645c44abd99c2176460b4a8797e617646414a71867e4c0a34ec32714ea0a1c127828b0d3a02b405481b1033229ec5658183157a2a1c3cc8a7109522e42538c28707aa07bc19f8a7094f71bbc1cd80e894eb239c14582950d3a06b456448e7849e0a2c13e8e510b9f0e5c37881cf01d1093e127827d15a1093e1938a8d049e29d41058a7a849f0a2c34e85d306060a9c0d68287144e2c7437881cb0b9a173c30f844f049d0a2e0d5828b051a2b2434ec327015a0c0c153857b16da0a34145828103ee07a40c183bf02d605d41ea90c319422014914878b11ce1bcc34e8ac30baa35342548d349587174c2078ac3263a1d92473c8e71a3d2dbe1128f5e96db15ec1df8b6d08362dbc1438b1d0de2072c0744b6f96da10640b5817f0af64a3403a4b6d877e15ec056926716de0a1c5cb4ac395ae2db45468ac315b20d0c3ca81ee96db15045a48b6d16fe0d0421b4b978ba6038c0d8840f033203a43788c3296df15ec68d80ad24ce299e2e980e3081d072e0e58a66963b313c62b8d6094cf0744aa44a6389de13b4555439194c62a842ec8b8d196e34ac6848d15190e34a427683910caa1b1458e4a6394ce298c5fd8c3116b630ec61e8bf3185e0e4432a84eb0d7a2c761a98b1c96a73aac6e68ebb1c8608bc39f8b6e864f05ac0ba8395064e445c89143278846109c1934b4996922d4c5cb852b17492d4e291852117392d265a58b490a3e2d4a499c031049a01ca498c5571582292455587c309de293a24ec0a1015a55244298931126a12744994a4f949e2abc2758ac4955b2ab455b849f15a139169b2822b045a3d7a38cc7192316092ca0b4e079c8a10dc7038eef24e6024a722ce0724ba024c21f8e071dde4e2c7d092391fda391439a94431e993826a7891012a864dfa703d03d1c06024c0ff8ff1086e382470384bd25fe3fd28f9c62108593916041807f1e9a3bbc04993151fda155c72291f32479391603f8f4d1dde024c98a8fed021e3e849c58e4491af12fc46b95bea693156439b95bea6571334962531581064c5492ed25d1fd14c5698a8092864f10741935315a47210dc93980831ddd497604989031dde589404947df803a1f7c8f751b58e0243e43678644a1cb01f403250258676546a3c3c7250f0d294609d8a50a04312342a984b0a0370014a135011889e4392802c5650eaa144a7f9d41b09f50b2616480589f5f107c9ea440b87b2102a77ec3171f8d14d629a936a9abb184c629c4452771313e6ae8c4f0baa314a6aec5db0bb23572470c2f70d822382193d123064e026426c93568b370f642cd932a9a831cc4b224137826e3502713d0251eba389c7d7901a9c4f3bf48028e27086a0122713ce2720423f647ae8efd200a007c23783e3221a225448190109f5f3bf4802964b1eba3ebc77e926120093ebe7139021021e4e2c7d74efda36a406c7ae90111c4e40849c58faf24ba3bf47f99614a4bb389c81e9020a3c719cc33681cf0b9946d67139239204145860a491f6a237486c9f4502ba696224a812c12b1fd601fc0248889200918de31b920e9c4f389c8084e2987320f5a713d2731dfa00a471380e3010640ac97f85992049389e7138e290979446601193cca17f496ca94505984b242fa699cd33231d33062ed93de8bd317a45954ca1854e0c041734c9b874a4c5264ac7b32cc52fde1a783411981109621184250e5d2efe8b0917e977b0e141c18bf697772eec64a8bbd0a5632825ddcc9b1776147c5df4c9b8a42148c64d4cc986660d2c1a28cc89adf415c88d8d6f1a093fbe1118feea0af1dbcb2d4fb3886a3eca824c33d2b0506560f68194a06b07b4ae843c584620f127ddc30b2bd13d9e04493f09e1302649b94e9fa226574a748c6cd28fd391e3448e9e9c07020cad54c7f889a56f2236c0d118fd0336066846c91db019c74845038a06497231bc3d90c6d1396392842c841f024c2729035041e4b9c7b3420f91da10fc7019049120e3c242ab84531126414474788091f76015602a8059097e000c427820f01f5380e4768e03120e3c22701c12f09ca40d44768e471d1e016490780e3090202e40d58e031fdd391e21f889308a6154481e843691db139481a8e471e12042c88c8b95085e48c407184810806479405c8fd9016657d482b94f111da10dc00692ff0aca41640f78f010df2020c34b8ad0a233391c8288f08a0a72d9c2a050518052020cac64e47887e391c8289049287e4e2c4489639086d414627290351d47133c2408ea3223205b48da4e4789ca40d45ca842f09023f64722d273086d13966e88f09009241447b38e471c8a021c27290590d564e6410d91e289cb3744784804920a23d9c043801d1c8e39142219053086e057475b93ed2c4a116402b905703de086c272505388863744b298f08a0a30124308c08d0c21413e2908436a097113c03f90478d56504c983503180b23fce74788932c313fbe113821f1fe53d8ea0d84f29c7f4e2c7d8489d8052039c81644379c7e)))) (q (q (ReplayFast.packedGroup 6 0x14ee29d83a701a21e2c35784968b370e3c05e8846864f16b42cd430d8442089c7a741a5834a1b7c1539353061a0c9c3dfc72f24651d1626a93ba8d3b1a542d28692839b0734a7746098e4e43822e7cf5d0e6e3d62289c41d08320e641cd8546893b0e641cb8930881701248004327884e0062038c2bb00e1093e1728fde8397106c214864c838300c403a40a1a672087c413407180e2060c0bf80a10382071424e40a18606028403880ad03961b6c16e80e302d60f5c3e187bf0f6205fc0c1824f0a82173c9068fd90d5e1dac98e84071545093e0658aac8397093c18180a100e20b740ba816b02fe060c1eb8327015a144c0e587c92a3e102c34e8a8b06863ed40768a5888170c0c050807105ba072c1eb87c902fe2b4a0e5c1cb081605fc1938a8d02fe060c19384a91509102e0e58303014201c416e8183049e0f5c3c8816b02fe182427786c506861d144868815081523e61c5919088170454076840b14ad18260bf8183158a072c0bf8608839705fc0568aaf02ea060c056851302fe2aac127817502d60c9c05684ed03962f4c67580ed0686547c7da41cb849e13b418180a100e20b741eb879102d60c9c05686bd149a23e42ec81cb0686381c0ed80e31e05072e05689cd039633a247cc17f11f1148e29183930ee923e63c884ed0d7a545c47c88b915061d161a18744949b2ecc60c838b01da0d0c3898d330e89093e526817f02ea060c056824f1491293618180a100e20b741eb817502fe1f24525495f92be0062522c42120ed24c60148072849f24c4522407180e202b4127818302fe05d45228e3528ed24c62548a4c849f0a9c12782e123a1243e107821d1eb1239e48794f680e3060c038485d88325252402c19b0d711a760858a63149d0f0e7718ecf021a3c0a1dfce070226044479e433f86860742038c32714f601c4127839902fe0f0c19f8e35015a55fc1df460989522b5a2e7c419083a150a1dfc10b2a3e0efc21b852128561da48528a8506862b121dfc3bf216e1a8c35787670b9e2a145558a57158a03b427783431f69173e2e7852315b212a455845cf94a6102e2548a5a877f102c1df8a5d0a3e2952290c85d086d0cfe08580ad067d0efe29085231575093e18180a101d2038c193816b02ea547c0c186ed0de605fc1eb8a7b015a0efc2e7824f2212144c3aa8db1048a3fbc53645cfa4521bb437985cf1bf635f46f1821d177606b40d38c3f03b637f49e287c31be6144c4988df68b9f48a408681110b9e093c37991090a261d546ea8dad048a08ac5dd45cf9b92442475443bfa4521bb437983be80e329ec0508327015a0c0c1cb85cf2c8603a40c1817f02d605d437986ed2452547c304825b00e21a741df824f849e1cd4a1580491c62398c0888dee8d3b144c7d787c30cd91826050839702d605fc2c0d34f04b50f061118580877f0efc5a48aa9062e37ea0f4c27d00ed028605080a907aa38d430483c103d118260bf80a9014202b452243c18952060c05080a902fe29221dfcb7b16fe12a45be41e982fe29320e8c79f03dd02860e880e3081a02820e8c10b03d20a440b581d104fa02b40c1833fa51e01e20e8c303064e07a4148816b067e02842f881f903a20efcac080e8867f042c967951f049f093c19f8bb11c790cfe089810d1bed093e17282e11b8a49040888db083d307e412785ab03d20282127c1d1054e4f141278603036238d40cc83c0849f07442e7817f0529074608580a1050a06b496781d1241e07a6071840683a306b419381d101420a1c1df816b07aa07a414080e31c6a093c34e833f022237143048f86867f0c0c7a3833f24811a7605081d11b623d94304c0e9067f180c0e583d9080d093e1938285077e05ac0f4824f0226043c6f48a66849f0c9c14283bf02d607a4181824f021a37dc533424f926638ea0f4c10b2a3d028619380a1015207a414883a9148631cc19f8a8083d302840c183d503de0a44049855d1539073620f8e4a81430b0405682a703060efc0bf83d501421bcc49a91a501d20664aa4947b039a1abc14a82350d3a1d9481c40a182fe0f5471a860901524b3c0c180e302d60efc05081d1064e02b4153824f046a07a481c911f0e96132c9ec94b11b9a390c1118c7c83d34c7411a86092a3e4b3c40281992b7207a40d89353039a0a52402ca7b01d23afc7558dfd1b9a043c5d1424f82fe0f5471a8609064e02a40b5951f259e0efc05081d1100a1da434e827104ee093c0748eab1bfa37340878b52849f06640e681b11b6e093c9a9469d87aa05fc71a8609064e02a40b5951f077e074453888e70de203a40e5869d084210a43394a71926629ea473c6090cde1a76967869d18d6239c533c93301d1239e75f8eab1d7a3a3499b8eba900b0c0c0bf83d502d6060c1df80ad20721d9449988048d3b2c8c7a3460983f2182c30481ad0b9e0a52205cac7156614ac52b43e99f8e40cc0868f7087231bb437787ce85170a2c53e820e85171cec39c906c83a3174ca7881d0849f0f642da41d182fe02b40e8824f263a299a127c0ad14ea1a7436f80a9030607441ea83e9049e0e44181832711ce0a1c14582a7150e1da437c840b03de0efc53880e90bb21bcc59343e98a26455435684cd07d21442554c541169210da543c5d305ca0b74895802d081929c653884a9191e0d4c69b4a719aa60d0c677440b96ba) (ReplayFast.packedGroup 6 0x381c63483cd1c260b0c1bd83770f7608f46d58347021e584c6f0434785520a9c5b18b5516ae23845ac42c3825a381a099c13904ce383c03386250d22174c2aa86b10d4a0cbc1a384e10266384c3b5873f0ee904ce70780670c4a04cc12242678aaa04e452780670c4a1a44161826707191dd652d8a7114ce30aa270c2a9054e2fbc5f68331067a2fc45388a6684cf019c312826726da012473842678216019c312860f09c2092c1da832f0c4a1ac435281330ed6296c1338833232a1c66526862c876b4db41da44e180ce01643fd8545238218bc52a826e876b01246d9438d871a04b41258e48871b019c312838d26da0124716438d8f220b6416b83cd04b60aa41538bf917d62ef45fa82eb06ea0ed4ab88c048587174c03383470c260b0a1a3c2a9054e0d1c89387c914ce0e3419e834316a90e3615482a7180e0d445ab42c38ba61e4415482a709c20b0c60a8c0716ae1ee43e487c30f9a308460e8c1f18361c34360917f09da53ea161c4e10ba6019c3c8813910c621643ba890d0e320b0c1c6915318521ee462e47758f221cc43e187ad0f7618bc6168c29119e50248bf959f11cd1c66270813910c621642e98791121a55ac3c88139185229d462d83cd0f7224143898e4918ba462c38c918f0eea099c9b48830921b1e443e487b30f8e30b46138a7d14ba241242cc5d30f22215442c88fb121a45fc53e8a7598521f0c53a4a7d8f221f243e38a71184e155c8244a758f2230a45b18c5b0f9a41242768c4a90c70a9c60483cd14e9138609c82a9054e0ea42708c0710c60dec53ace4905b20b5c153824b04b62fd2431c3830f221f043d687bb1816304c60782f7076a218c52ed18b0aa253da270c3a90ba6019c3c882eb14ba0e0c1da886710c6219441f88fb22f2462c45c917f09c21cc43d687bb0c5e317446794092b3e53da270c0670f2204e416c82d7059a0b6c15482a706f6392422184e11c764124aa88b651bca03c49f144e1aa222d9462d93e30f8e13846264a5d8752174c09c82d905ae0b3416d82a9054e2d5c52e8c1f06f629f47248e3b088629d253ec2a90ba6297460f82eb0f22159460d8a7d0f6630842a89501231a4ff253ec2a90f2255ac60e4a7589da139c9d94a5d85d61e443d687bb1509293e2aa879102720aa41538e99149e23b4348860f0ba629741d48a7514fa0d1c0498c6906f639ec3d687bb0c5e233c54082eb15062a166108c1d177e4ff2541c2eb07060ed4433886311f6462c8bf8c5d2a4653da540c2a9054e301c6078c132a460bdc9fe918d29ed0d1e15482a715020cd41a34a8185520a9c5aa833116ad29f635886a5025a024c52d812f0ed529d652e83a905520a9c3988a55012629b6096837a94bb04e452786910aaa297453685fb0f92308a536c5d301261e4415383cd181255ac6144a5d8aaa29745368a718f921eec6154a6d8aaa293c09c869114ba0cbc2e986b10d4a0aa41538a67224e30ac61487c10ed6309c28584a91849299e3c882a9054e1ee43e187cd18be307c6088c5b189a0cec8bf8b6511ee05948c594f31771297652e87c90f9a0aa41538a67180e302c607834316aa12bc0ba8af094cf0cf41a88c1b183a2d5c0ba84af15e5297615482a718120cf460a4a4f82723a642aa8685149e3a2a52dc2a9054e48bc52ac2a9054e0cdc1a48c06949f04e434285cb0d4a0b6416b82cd0496096c5f58c010c7a2ffc2ea87071805155609c82d905ae0b34349862500ce3a647078ea104b6092c5f5823f07ae295404941398aaa293c09c867d199d29561d78bf88273155409c828f9d3e08cc14788d28e6b023474f41398aaa293c09c807f059a0b6410487352bed293e2aa808914a929362bd95fc8aab15545278a570aaa296c52e8a4d1b55297622781390d6a1ac416c82d70d0609549c983590f1605242e686770c1a2974531cdc71b2e369a52ed3991b2a365c6bd4a5b8aaa293c4768d8b1b72383c00d86130d06015c8ec8ea10ff61ce42a280930c5a08c42bd95c2949f189433e881580ce383a2aac44f0272205431280671d1636e452793350aa9296699d87ea949f18940338029260a395c00f93390ff647045278269048e020c03b4a4f85560a9c0ea9157035d205612e844f027223b40248a5900524c1440a8a4f0106458481e80771bd63994123844124fe20cc9798e0294b31ad43528a5914b615ec2da83d9239a008452e93a11b71297652e8d8b273a435a52ec1db2679296e16682d904ba0824afe4a599b32372c9cc8e8a94af21c44134a558e6a2a42527cdd1260a395a413cdd1228515560338d8a826304c444441398d0219e433f8827149e04e433c88ed0cfe1a04024922714aa4b9c73a8deb1cca10fc309855509824eca52ac07f089e1adc16d81532afe19949068f310a8d04e634086790cfe209c52788ed054e0ab475080491cae184c09c8e7b0e6e4b7c46788d52a7a43a47418a530ab213c427b846f021602da529c2a9055a12e425f94851be1293e4768651009227345278e0f1b723a846c5801b23de184c8ec87fb0e6e1514b248e7a949f174c14e8a4f1b5635c46ba843f004646f44818613112622449cf919510524e1c43c93e10ad209b438883fb11861b0c23088da949f4e646d2843f0c2656ec6fc8d90949b4e646bf49cd9b0a36cc9cc8e56904f07fcafe85f1219d20566e893051b65)) (q (ReplayFast.packedGroup 6 0xb1c06d40ff81fe0c92069c0d314dd14f6002805a882b087469d42a9891a10542098551055222c4296865328b60b6e9d383f88553225ca2d429d8aa65062099c28f046604e472b8133053a38b46348a40853b04e4119828f05b604cc14e8db3010e04bc7598deb021a101c52141338272021c119828f1cae397c2ab853d1cda0b6c6c282a9054e08dc5488deb1b6612fc087801b25f21cc439f81331c5a0f54536413384660a3c72b8e5f0aae1adc35284870a7a39b403582cd1cea1c1439b8d391ad6355c256849f0ace2cfc6a481830a6604ca2aac60f18a514f6119828f0c4a13860338e568927141c24343478a0a121a119c23300ce23b409c83472a3a36e21a3c23300ce23b409c8347012608e4249926b2b2239ea249c10b2b950d1e1198067068e043411b8df0868f08cc03382db1b16088c00e82a900b61fec3f987f721ce432443c87ed221a4b2c8fd8e7b024a37c418b90450466019c16d96231b1508f630a8447111d08ce312823d051e04e435a86a5046656541a3423d847a04e40428db8847b0b6c09c808509260a746ec8d75003a184c6fa823d1b5e46146e581f909c21ce49638ddc89c304e404282db1aea184c6fa801d047a46146e581f9149a18c214ec139011a0a72249c28f0272021c54881391bea04e404282db1aea0074307828f047a171c92881f914990b6e4388138853b2a44147c13910e20a7409c82d905ae0b3416d849309c2366c147801b2cd6019a270cec10271124e7608e8a876b12346a342ab94a612ec741429d8272021c2e9806b081a2a8a147c28f0e6a36e2147c3d9239a008439a88711aea3b046e5806705b210fc1ec82d7059a0b6c1478dc1085e3acc920829d27624e1c6ec887b27265874a12429d80ce189435a86b1097213046e39393089a161a147c28f097612fc6e3923b1b4d0a3e0338613087e4ec49d98dd90a9a4e4c6e341399c1e019c31280491c1604e49738daa8273383c03386250092382c09c8d7f00460b64166828f0412124c9cc428f85560a9c9b685ab03aa06d410d933c8273383c0338625104d04ce82b965f1a0d0286a9e87f280eb05cc03a406b80d60a3c14e8e1f0272386c050821b044e08946d58e07026617cc469429d80d60a74147c28f076a028410d82ab054e13842f981b489c30284249c21b11a50ed603580a104360b64166820911a50a3e09c80a10436234c0ff828f04423ae2147c1390c4a019c7454139814204e410f828f00d60a763128814851f04e403580a1051e089c70f428f82720144050822d2bf104e62e9813911da01ac050821b05b20b3411082251b56381c46994e3041104e63128067014201ac7078db9043a04e211ec227076904e6630809280d7028410d82ab054e01ac0fc81ae80d704e433e85cb00d504e64768139053a1a0c52080a1051e08f41dac2251b5d0d1e15582a72b9d0a7634688ed07aa028410d82a9051e08f411291f51b5d08f611380a0827323b4050828f044e36e2035c0a10436564c15486250cfa01ac0338d8b1d323a2c30a85bb0812338a050c13905b21ad42e880a1053a019c438823d11da1a1c03582351d16102486642c3889a15840a99206853b028414e95951d8208f40fc80870d16183c43882a7088e0b0c0428db91aea0074928857b036e377413a91d72afe371c6d785a108ad0b0e2aa8e56853b0b0c31281390d1a1e440508347051209d414182870b9621c411e957f046613841da85bb0d6e0b6c24b829d05520a9c67b8c351a1e32d46668ce104621bac8698331092610da270c2d905ae0b3416d853c868f18940508871047a04e434684e1010e0d1c74f85c78c1e15540428d752222372a2aacdb329ae36121a3c0a110e20d1c72b44e181420ddc438823d05b20b5c16682db0586138429ecd9b29ae372a270c1390b9608f486683b5814221c420642c39d1602844388d8b047a183cacc887b232a49ec1614377810243fa1a3c23d01421a246c58e8b203a23b2161d5fd0506570a11ec139058608f46d042c382723a6416193991bb10b0e39a80a0847b04e474c80670c4a028412e8a56826708f4ae140a1827204cc05082d9059a17fc10480431b05028616181332b120282164c63f0f2627a2050ce0f03aa0b6416682091b1617ccae182c91cae012400e8685048208fc7508db901260ebc05042c9804647fc98b8db911da006c8cb91da858704cc09c80670c4a1a4c34885f30bfe07fc1648b2123fe0b0c6c88d751b42183c11b8d7b2c0e12fc0878557215d0b263128049139a01fc54842c3a3fe570c5478419083a08dc0338625048a019c30986b705b604b490683470e621f043d6862f0a7a23649978a62855b230c459858e84cf0ebc1354133858604cc13382ad1c06362a156c1db1d164db4afe8e570b4a0122133c2c30272019c312869104ce04bc09c80670c4a0b0c3488267054e0ab4a3291f10272019c3128691071a0a9c15680b708de0b246ba8d311b090b260338625076a34c4a6b8e7084cf0b6416b82cd05b60b241bb8267021604b471d90311b5d0e3615382ad21c50d1e15482a7079a0dea164c2c906ee019c7588dd90c264752164c067068e0ddc6e082670216293416443778256099a1a3c0670c1e57642a285c6858704e47118e0f00ce183c38c854511324fbc7074267a6da57b2099c2a9054e15543c882670266) (q (ReplayFast.packedGroup 6 0x1b2c15947a987160a84374821b106a1ea44218b6318062be40df80bd21aa4092421c5d510862b7c2578b5e90870cec07681ef1c0e3ee41378679106647041078093232a226422d84550f3e471241acb5515e2303c4218bf48f53086c31981ef1c0e09bc41a8a5511422d8c62587a901da13b442e4a55867e2d7c57a8bfd108706fc881463386760cf45b2915516c10cfe10d81ef1c0e1e7c1378833232a18cc107863f0c7a31420e8c1d1176e2ed42578ae683a3295419f81d117b62f7c5a7863d22aa0cec5f484ed108654420e8c6c103a22d2c5eb833b0c7a45540f7820f17ba0ac439b88439086204c08b80510489074652d8b4d22aa2d445a381d094b70cec0f7879f095e2bac8aa8aee867f2f1c5e18bc5168a455419f8bc894ab23c4461883d14aa2ba45e384af1785295636582b106762d2c5a784af15b929463c4865f0f161c7c28d9663139a29445f18aed095e2f62528ca51189231542578af694a3294452a8d5f166632ec5208ba694ab0e2c1508a55197a2ea459d81bb067603b481280bd1bce435252aca55165e2b9419d81ef0aba024a52aca55095e2e8252ad103037612bc65c4a51995e335c5bb8b0d148306ec88149cd962a33cc2578cee915b0bfc1b283d690bb1b1c1a895ee902b1bc40e782e6900f17c42024805886216c4324469988620fba336c6190cf219b22c9c6850e92191210cc6c92b9215a42c588bd043116362c686990b251f5652089cc8fa7186421a844f1a5a48cc901901080a7014c77047a78eae0aec11f94b68c8f08fc32341cd8ec207323a9c19324911a0e11f93b68c6f483c40a92c48ae3133431d8516839b53bc40181cc89ff434494d418b902a4b142cf875f099a145a029c0531dc6044c76e818b047e014c77181131dba062c31b857109fe3b7c2bd8f2b2aa63b6a31bc5711dbe007c27f857b0eae3bb42ad8cd28ae316c427fcd7d1af613fcabc95851d023b7c9a693d12a6d144615d960f0e2d13fe6be8d7b08ae3a0476f44578e9a1d7498e85b108fa201438b4273857608fc1c0418b80a63b8c1398557031509ce0298ee302263b7415d810b04e60f3477482270e6213b41bd831508b6224c74788292036015a139cee91dda156c39b818b9dd247ac8984053821613fc77386831db609cc77480851dbe483c91c857b1dca11042888eed08ae224c8ca80530c661cc439c8f2b1db9014e774810b00a608bc0c58edc8a231a0c76d80851dbe483c21784811afa35ec2b2851109964caa139cee70d063b6c6be8d7b086a18dc776856507aa3ecc58f8689277a1d4c3aa84230856132426692030ae23cd43ea867104e6064231bcee70d063b6c3c886f90c6e11bc24095431dbe103c691801f07c619f488691dd1dd518de77386831db6157421a8d7d1af63f64772945b112622648c388ad0f4e217431b92311dbe007c11a90ea8c6f18dc20747a79dce1be43c887310eb61e9c38087711dd619f42068d228d0735f46bd86831dd255141168edf241e1204217923907ea15ec2cf8ee52406516c6a085168d07087c21a868325d23b7a341d26521da34c42a492b71dc913fe6be8d7b021613fc2ca930f1dda3b7c00f86831db61574932958719a6086c114846f0af6294476e4683ab5e13fe77484ff1db602149aa8ede89ff09749aa80491dbd11fe6aa8d570f4233f20c5cee71dc23ba40c58edb045a55148d78edf088247a42178a551dc9062e7738ee11dd20f240428edf100e11fc52d84b90992133427f84fd1dca516c4488895111a227c0c58eed14c63cd462086830fa64f9c988818d0512319a531c0872455062e2a8844108de1e4437c8b932a8633fc06b8d5b0f2e587c0c54a5b9dd2021476f8ee1100e10bc7738a5d1dda550c2ae86f914b63b942b0840d1a2929762b294f894b73b9c770945b112a227c23786f92041201e77480851dbe10bc40385110a2e15843988ee528b654844494807885e35f46bd90b08b2b3ecc34285948fab15943ea8f35100d0c8635c832106f5169e11691ae8b2f43e4aa1946c88f310bc201949707de165c2d3847924061d7c28a45958b2a4ef252bc8dd2549295639891b094a711e49019378949f480c23c925b281d29363ab86850c8d29065208c790f2631da520c79b0f2e32a24e6ccad18f61e84655490d8ec20732482c2ff060e06ca473c2a30c95012e2f9804a91c310244fb4887854608fc0e54717847e545218cc6d9090d0a8e3a6875d24650866414861504960c64427865b08be1c5c44382a30542086246fc2dd059e082246cc01f0ec253bc322821b21dd234e0df865511d5232e1c5918f0286206c42b48978376098c0ef4073810e59340a4800d00e5223e196837a90c712e42784859a652052408c808708464b4a416c71311f1209e10e820e902b026c09d82bb08f602da401c42b11964d822b5c6c30ad51ddea98877725c51f8e2dd824b11bd00fe227803e8f6310fc24685510a5d1eb69e488d48cdf088c8d745018c260894416403f8a0e1404285803e8a0711fc28145758cde19cc2ba85cc8eeb46a494a473591c64a9238cc21f1b1a4ce235ac01f021e12fca17429580ee00bc14a95c52349194e14f838721aa171a318c30b0f964a02317c39b106d172e15d94788b8f1b1ca0145a18da639322c3c7b106ce0f5a163c2f510060b1a2a9c2f5108620f43f182c790ca) (ReplayFast.packedGroup 6 0x82c4da827704f6264c032817d0bb2039c18d89668c870f741ec881b0c861b445438a8a957b10a420d916d0e061b443224abb854a19f41ec840513ed2ac6214841b07ba10845e8871d22bd239e152808d08520f6421088e71cd62ac4739867d1a592ac637786ed0de216ec5178a330f360f244f14aa9955228c2557c9a9134a17644bf48e7847210a420d82a511ce01ac151864d002e2a9ca5e4aad8f2e279a555c9850f422652554ca2f0f42278a553c08d07b207dc8b7828d15231024546c9d913f21e844fd48e784ba04cc4734a8b946e28d43d089e4950f00442108271050a01da540ca8114352a1649e8a8382f6287a540ca370f3e28d253ec71d14eb28e43cd8a3494e328e43cb8a3694df17d44fb431b884e0f6400a810b14de0c6c817810f1f6129be21383d9002a042c089810d06363f0a536c41b25d90a96214841b054903d618b80f494cf27e4531c4a313dd296e4a584af13f129562ec893a94a31b6c0d9459b8022108413a828900ed0d064e4895d0676069c4de421984320ccc19b89aa843326741a089e8811f106c032836900c50236497807f125e0234047859b1c4e3e0c21f808300923b64312801d19023e64528867908aa39f4aae8f9f1126086444c4a51811e166c046892f0092389c7c180831db232047cc85a514a2075c00e8625087e289422a91bd1cfa1b244498899265a0866471821894a3023c046892f1f06020caf28ed88b37021c49741bb8376166c40e81de811f24bc043808f011a43c4713408f9c4e023400f892f002a3a9475080830092087c99c8f270c4a34c43ef8e330ff61fcc3fb80230af61b240ed81d721ce21e43f6910d110e00dc0f7808f265a4c7a047ce1925963f6a046c92f07b2419c0468e27011e3ddc04194d91e35023e03f892e811b0f64833892f011e3c6c0468f771cee39d4214841b14a241fc152823520f610244cf93ed210231b4151957494a30f64833892f011a3ddc047953f1e35239e214841b0472239a497ca5107b2101c4974a51a61a0044071859894830f642024a0193de24d44a549ff8fe249e24e6c01f07c621dc90d945c929b2804503894787b612bc251894d28f627fa465c4750d6922d64ae89c9068627a2450c44d09a647ca193c431064d036e05e80da90d704ec28848518d46491a421c11d116903f605c80fd0161039e2d285b11ee23df42bd88431f0e039c769801d07ca443444a845127de15742a88f971f3221ac7c740e78b4a3df442880290b4a16c47b888711b9a16742d78dcb0af6210c7c39203112622448c3887907ca0f8400088a10b4a3e5c23785b10b5e1a6ca4084051f1e127c073855f0e0e1a7469148a1805210d47be9011080a10fc07383fb0e0e127c4fc4851a07a516c7c748439ee23df423a90cb07c120d66518ca70f32327240dc2350b691ffe95892de8f571c7436787ab0ec91ea63c9870d280d09f61b387c305fe09f4b2147278da216d2363d12d095612bc64946bb93721e844db466389aa1134b1b465d817a0e1c4234641825e401a319c643241518263688fba8a7346b402c41439022541202ec7b902de050c393805d078e598c29c45a989ca30e229cc7b907361bbc03582b30cc62a9a1c7c0ed1195050e1cd805d02de0f1c377806b0286199433182b3a68e01ea0a1c29107361ee4456805d06d2050cb1687890e4a0aca0a2c51b02890cfe1779510828705fc0a140c181da03020f1c6cb03c50ace349864126b1074617782b0818302f4465405d85220e6c3dc88ad07ae030439386af02f205fc0b782d3030a0174b16844d241a14fa02ec7250e4e198c02e842d0287005405840c185220e6c3dc88ad22d205e40bf816f16ce0f5c17481850f6a0ea43c596630f12146c38f865f00ba03044e68a510af618f48aa91b102860acc6a88cd717522f8c6b484ed03a21b1c07695ee85670acc19f8343067a2dda19fc1ef041e1cdc3cf8fb517b203b45d042b397562f9465f8a411679074619d833d1755050e6248c0d18aa18cc19f40c185220e6c3dc88ad22d205e40bf816f16ce598c3c4805d0f160f5c17481850f6a03040a1863d22aa45746728cc303a22c445708843163107462578cde828719440a181d117822f345e588f1118620f4a5441d1837a1ba432881d119e2331c58b8cb311e20a7c05e82b283a3074466284af160d07460de86e90ca20a7c0e880bd095e33b465888f105670e3c3ff41d1837a1ba43288b13160a251c478838f0cba232429c885101862c3a0a1caf3183612bc60e40c185220e6c3dc88ad22d205e40bf816f16ce598c3c4805d0ca21e2c38f851b07ae0ba416981850f6a1bbc3b7806b075207443d480c10c7e18f415992330cba14e40a142b38f162d9c3c4863f0c7a19440e8851b0dc619448c08143837a0acc1c582a10dd220d445080bd0596206c0a180ed173212945cf40c187520a443b787b9073622b43da916902f206140bf83d705d2598c3c4878b0a3605bc5b3871f0ca207443d4805d0dde01ac12280c10d2e528424886090cba005c91985a9120918260de838b05421ba428d86ef0a72182415986bb0b5220d445080bd227d228659b8ae3165a2cd4421c79f06a207ba41acb0b07160a8437480bd0596206c0a180ed16e612945ba42b3837a1ba447888c9294a02f406182b31611017602e864104890ace47888c3107a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23431e8609061e0c0455486e3147627a451489c50d820ebc2b482a48dc704240e1863d0c120c3c04686e30fca279c4bfc79f13bd1f963d087a314391b8e04681c3021218f4304830f060206940f483d91ffe1b8c3f248e792aa1e844a446e387ba0f641ed83af0e76279c4de906b0f260d4419e89eb12ba272428386e3226d1f960d283d9047e40ca381c6650d29182608482e9039e06940f483d91ffe18940468991155626144cb898f11d20ebc2b486c313020a962c488bf0fca0ac20e1c109011a0c2c18389950386265c3c98999054a017449142a582120c1c17f957c838718fc13e897e8213073c0d281e907b23ffc7348e6b011a070c1519033075e042431f827d12fe26744d28aa72cae45a483c899b0caa26b213ec1a507b239a473582a3206607a410e8ffe821302340d281e907b23ffc7348e6b054640cc1d7810913c9074e4ed849f13b904260d283d9206607a4213801507ae0e641ca81091dfa27420e1c08d0852106c0e18abd0c962a04545839703d20054456817d150d070e0d283d91cd239ac0f481d3054a09f40e185c98022108403b816f00f509f60e982a5034a07a41ec8fff011a09f433285c9075e40cc30489b904c208fc4d5460983a60a9413e86650b9202343d18011084201dca5688e713e11726008842100ee239c4ec427d834a0f640e982a5039e07a47348e6b148a070e0e184bd0411074e04680110842265c0e98aab130a1c0c4a887a30d3e325413e41d3839e069404682a503a619944cc8795131a061449141d387b239a473580170022074c8e44397802210841cb8277873201ea0e7c3dd22e6264c1ee917304ee265c2e681cf0b9216dc04680110842197c518879504fb52b44c642778b6e06940f483d91ffe39a4735808d05462b0c81983af144506962e981a504ee1824501863f0c7209f41ee8017145e45cc0d8427d84ee280c31c863f00d606942e981e90852106c1ee8017084228342ed827d0dde1c745e882a3229a06d2562c65f0b9109f631c863f00d60234518879b14462b0c13e8a450d2909f600b827d03692b0e1ee86f10b9a0a8c55dc2d1221528c61ee8a3322e62662511c3dd13c645cc4c24a0d8c7201ac04683dd14461bc42e485cd0cbe0a8c16882dd14560f5c3cd89e09407174c1ee81a504ee18245018a0d0b92197c04683d9080a166a506c3d9145e176c511880713e9280e3048277034a174c0468a03145e2aa4518879f1432061449b4a0387ba17241ee91730cbe26544cb8793133118262e983dd0c121734168916492a3265c3cb89988c13174c13b80170c1218fc31c9139036118262e981a5011a28c43048a330f2e44144f14609834a28c413b85d30852106c4a889e30c12193402e893692a302341ed87a31432310caa18951140612845068ab18a661252543c183016109de2e981a507ba28b42e682d1157a09da0d2c1a50ba610a420d91b5150d2ab62eb8992950f069413bc27714690d161878abc84ef1be404641a58ba6023400b806b034a0d1455681cb036a44e436d827710362a1c2ea879b1456268e377871d2465206e4f385d513c109de0d28aad068a174c0e591391346005c0da85b703d20d9c553827710352ab61a281a50b6e174c0f4808d0c7e08fc54385d514521e8434a8aa713c12a1e1a281a50ba62a1c18d88e71275171e17585c6954f595c8b48a44934726a42ea89a2950f543c1a2c1a50ba60f641a285d7080a27ca1a2c5d307b210144c341a58c7a0d143218a550ba607a40d2869494f717644fc41a58b5e18f42db83450c862abc31c806b011a0f7400b83db0022069452281d30dde44dca588a7b15560a242ec820b13a529ee3c183db2afa004400a8a7b02fe05bc70241a5868a18f4abe85b70c862abc31c81e9011a199454382ff2c860d6c0d24a879556176451d8aad147906962e983d9002200540d28e0d043e36d42cd807d08110d1631c863d011a45bc2d781ab068a2a1c2e988e707ba0f6c89b8a8d22d205e41bf43458b5e0d148b786390c7a16dc1ee83db154e291489b8925124e082c4954aa7811a199449f893d0f2624ea543c5d3011a166c473c3d9008610222cdc9f913f61e4c4fe43458ba60a960f4869485131aec4d74277843a0f642dd900283d30a9413b82890c722a9c2cd8277051218e431e82a507ba2aec2e488e7011a0f6432181e915562ac48198219150e0d144ce87a113550d161ee83db158a27544f483450f3627145618a3e958b0f741ed834f06961e4c4de89c913d62b0e36f9136950f2a1c4d44ab1955e206c2ec8a8695572aac4cb4a8794760d2c4f34a5594aa248a0f4c01108420a440f4481b87b216ec81b459b854a0f7455d85c90b35190e00b8b24851309dc15283dd1576172447382890c86166e1ec840513e90a261ec80172066206c2cd82890361166e1ec93711ee20f6411188710b3610244cf481b80221084acd46438852106c32182350c99190e15282770c7e0f6400b95090362102489c831b93e617544fc427784ba04cc214841b04ee08d432442778852106c04682a51576190c325831b11ce0f6ca588ab104ed0c6e1ee85c907b239acb2c8e7284ef0a940468643063610a420d864b0e9609da18dc01711d209ee8b781ae84ef02341528abb0c86269c214841b0c961c8c1ee85c911ce28d45168a3913a21e6c3cc89e51436) (ReplayFast.packedGroup 6 0x6cc0f6863d236a2a2a0f3c093062e3f020f0c0ed1f61072e0f4830704fa072c08481d5002e0044210823f036607844828277115907860f483d9060e106c13e842920b63d3c0e5823f1fd206947fc81c3021218944f489e10b1a22fc41282c916ce27241a1890703ce0b140f042c9811a0c1c13e81cb038604240ea8017059206ca13ec3070386042413e834f0c110b2671a82c88c13075400b81b084fb0f640f48e0b1c1a0a8c210841b07ba10a45e8808d039e0c2c17f827c84ef590c13b430787b207a40d285a51ffd0a964ec82e50bea2a2a0e1c1a503d202341ec83a903860a947ff859b060d17c62fa89fa8b370b942cd430787b207a415281c30852106c0e5821b1ff2416c7a793990212075400b81b307b20a940f481c3034a0c1c7f482f30c4a079c40f8e35116617c42c68a288be302343d08337072e2d9c4e9430787b23834705888685cb17c42f78a8c854b0b940848265038602341528a71060e0e5c2fd86088c7318e451f879d143d18e63d18797144118264fd879713f90a9617281c307520234214841b054a19142cdca6f15150a960e182e5021219e42cd8e350549166e04683af04c60ea41ee82892176598ca818aa90e161ca428d81bd075a166c3f287a1068a14cc49d89d312f228440bd80c3071e25a22cdca3b127a275450f817b02e206044b5897b2206255a1d6c7a30f4a28ea172c08d0212098c0e183a903d20b941d682890e062a2a2c4c7e514761e9450f43ad988623a4aa18333802a02d2172c08d021209940e18015060e0e5c474954304b7310c05a41c3834a07a404683d9038639ac7348fff05460ebc81941c3821207a404683d903860d8c15386db04b60b94919871d0e460eb41328fe90666274c3cd89d6875b0c1c4d4863f14690c1e3cd830713590b9670683af1c61096e15383a903aa0f64210837105461bc417082e50dde3834336826504b60eb21b1c109054b07540f6427d87b23fec1ed855906320f6c00a80b5016e51ec0bb8a1d129a127c50541ed802e16940d9410984fa04240e1c6cf0dda10a420d83dd07b20f6c210801521b638d48c982cd17a2580a084c1c304fa07b408481a50c4a0234214841b07ba0f641ed85890b36500485d83a50c92180c9fa8363034e0a943d28a1b0a66283c24f834714090a965138a2f13a6270c2b482eb06621b2c152459b811a04240e185890b3618244ca85ff13f118263cd89990bfe27f22cdc429083619241838a348b13070c13e808d0c7229d413e81090c4a0f641ed86ef0e3a13848b841c3838604244c289e5073f17fc4ec434f8c7e27921a3c6d9068d09f60e18109011a09f41a74397947a1e5c51d434f838604240468aab132617ec4c341ed838604240468011084207b44c2834f132e25443d18993131a19e49fb807a869f07b44c9808d038607b41a780170c7e2c921a7c9850022108455589950f4a1e6c4c689990613431403d42c993ce27ac16489e4860f1e843cd8a3f0c7e28e20f6c1c3021202340f68309135e0d3c1838288869f02341a789bb0dde0a8c03589b4869f1e6c4da85fd136d0c260f681c3021207a4046842907b210841848397069e1bb42fe82a30ce6382c1258e70869f0f741ec834f13ca27ac035867922ee0a8c4f186551ce50e5e31283d90dde1384151434f87b20e5c3cd8a3500d618fc151834f13510e5e1ec8a3900d618fc15189ad069f0984706430983860424046801108420c24183807b06820d1451d87a50f36287c9fb8a3e868b02343f287a10f2e4fdc51e4341811a27a44f387930f3e27ac9fb89de864b2a2c2ff8a8c860f10a420d85fd0bee19120f6c109060e07f40f684270022108400a807b01fe1db4192430f873e01ea183c109038607a4046841b060e09040958068860f07f40f685a50c4a10a420d83070c920f64008842109c201ec8db93131c1a38c41d78340860f07f40f681ff00d60f64008842100f646dc7068e311b0e36d472d8301843a4e6213ec5a50852106c32285ff0bfa2a320e1c10903d20234214842708360f6c0e1830704fa0c041eb82e105ae0e6c1ca872f22e219142ff85fd0b350c0608481c304fa08fc18043098852106c21086790ce2178c32243018852106c32585f3039509f60e18307021207a400b839707ae0d9c1b5827d0c7206d213ec42914d9074e0bc80b08387005c0e189930c7e18e40d841c3821207a40468997132619e40e189950f261e7c4cc898d07361e243c693f70e161ca428d853312de260c4c580c303a60c24253894283a70e6c1eb817d065e0e3c4ac41c3821207a44c98997034a1894214841b0bca17bc18589910c9a263c2b486c30b1222f448581c3039f0e5c1eb41c386160cbc1b4835d12b2260c389874709de4a044c441098212070c0e9827d0752073a13ec08d15160d144c941d3838604240d281e907b23ffc7348e6b011a0a8c81983af039f264c18389e4838706940f483d91ffe39a4735808d0386073c151863f206609f41d7899c839f070c0e781cb03a60ba68b7864283a702340d281e907b23ffc08482e903960f741ed8aab06020c3c4f389bd133a1e4c3cf834f13d6277c8198379228244dc29986dd03a50c3e1ec83af0f421f94819838102f624ea174c3d9132e27a41878301075e28ec819893d0f4a2a0c1c041cf8386042417481cf034a07a41ec8fff0c4a)) (q (ReplayFast.packedGroup 6 0x5c0dd82190ed20dcc1ba8261036a1b5c8a78a7d0ec5098610c808f02121da41ba801706e606ba10cc1bb011e07940464127811a28ec3cd8a3f02120f640318a8b01c226ac10c82710d7609840fb8287044a082c7f489d5024e43020fbc3d903f207dc5484271874a199413c42199356023451d879b147e0bdc0318a8b02120f741ec801707b6265c0d881af04ca1b7c2da91370ba6177c4ea8aa9070608640de81df1042219c1d841e5875a2a120ddc1bb03c9094e369848683cb04241ee83d903ca1b442f885b483cb005c71a81b321fa27ea0ddc08f0212005c3b486cf06e60dd40da83dd07b216d42fb957c811f023c4b481bb1c6a256a0ddc015055e02c40478969002e310c72686d12a26259a047c08f00c62574084808d0f421e943cd896b12ca25b43d786d912c212b44a089650302247a047c06312ba0234008842100ca023c4b487a50f3625944b6896728020c22047c06312ba0194084808d07ba0f6c376808f12ca1e744b3896d00d61d7c3d5408f80c625740329567128214144b0842708360f6c20b82d3241a12844b14065811a109c20d801512d6145c3d089690b425992031c08f04a605f44b381e504a605f400a828d0736060c031827707ad018e129817d002a109c0b9810303ca0a34194841b030a018c0c180650ba604241ec825d04e207a4492892b124e248448e8281054203b44918ded05f206ea138c25302fa079420d818500c604241ec827105090a36129818303ca023c08483db051a1da42b08505092a28144a982c58942283a146c25303ca023c084808d07b20a340be841b084e145c3188a3514721e4c51b425384a607940478109011a0f643b4828d851628da129c12f011e24e40f2808f0212023421383d9002a05bc0bf8465016240fc15391491436259c4e8897701da3f246f78fb124661ce451b871d1c6a28e43cc8a3483cb023c12981e50792023c08483d9134e0a1e18694c52001094e1b2836906d6023400a80b1016e060c2d08a8083db005c1858252839f005c36b8a508387501405b41a583f255f2047c0650212069418585e503860a1c0e781ed011e1ed4b218a450d2507b603281a50bf6070c14385e5061604242148427083610840bc816f030a01742a186930cee590c1b5851503d9073e0e18109034a0a1c122801700ca17bc2fe9134838701940d285fb02120f640f281c303d2267a0e1c1e50792070c4cf41a582120f64070806b011a06940f2828d039e0f240e182c5030a24920e1c3d903850b161de83c70792042404683dd07b600544d489a10f321e7c4d689ab0dde1c742c3875f0ec60a8e36c80b6851b06940f2810907b207a44d4892502fe06144a284af1341079620d81e4834b0694084828d0ed20a1c8f88244851b0694143821b00ca0424046841b051a097c02e83d104890a361ec80e1083600440c2818302fa018c9eb893d0e723d7c04993991dfd0696143810907b20384032808d06ca0da41ae836b0d2606940c281731276247c49e892b1252248439b82f101da21720d2c01506d20dac1b283bd00d6004412f86ef0cca02c481a886880cb042403281a507921a5a0e7c3c907b20da41b6817d061a26a44d5879f1341022e29b914080cb0f640d281cf0836022c143806502120a160f4892484870f7456241cf821206941ec80e101161a3c12186652c860c2c14281cf20663ffc11582451249073e084808b034a1a3c12186652c860c2c14281cf07ba2aec2e683d9048a07a45574285811a106c031910902fa1da412f424387ba2aec2e681a502121a3c0e7808b0852108433b87b50486295449b424382120694045842908421a3c1ee8abb0b9a19dc1cd83d707b20384046801720661ce449e871d22aa24120e7c3dd22e62a9c146868e834b24e4045c10907b2022c0e781a5011223820d2c1a501160a140848244839f0a1434b408b8212022c14886968117069408481cf07b2269c0f4808b11c107a6a69822716dd073e0d2810908360f640bc89a700d239147a79001045e3fa20d2c3c902f205fc0c281090349070e18680e0834b023400a80b106ce23a434b8a80821302341ec81a50386073c084906103d20f647348e6b0546109c20d801502f205bc0c282430a2a040c7b8906b1f8e156c087896483d307a40e182c5021205fc00a964302f209de17f80b08213073c08481d504ed0b162e481c284ef0f6400895a92b71073e0e7836284bf097c13b8a210f26287a13bc7990f3e28fa12fca3b147a1e5450e4075802210840c28074839f073c0e1810903aa0d9413b40c192ea25944e780c1129d073e0e181e906c60bfc0e741eda14a27c20f2c06902f201920e5c5fb13b1070e0f2823f03ca072c0e1810903aa06940f4808d07b2267412f89af13ca01ac0f68e6b054627a432189e70f261c0c4f541ed83aa09da0f2c10903aa07940f68277802e393a0f6c1c3039607944ce81a507b2087481941e5838609dc4f4808d0022108416281e513ce1e7ca5689de83cb10a413b841b03da06b432288e90bca0792162c1a50c4a070c0f681ad13c2163445b88c1085209dc20d8645021207a413e89e311e2194434a81e5838607b40d689e102120694312858d13c622fc41281d507b238d44f3860705f6079489e427d87ba198485c427783860d3a0f6c10903aa005c8ac810903aa0234214841b002e) (q (ReplayFast.packedGroup 6 0xa2c2c489e712fe27a2145c08f0216042400a81bb054503c6047810b05064302034c08f0216018c04680690516279c4f487930f3e27ac4ef82832182023c08580630516023403489e913ce1e7c4ef879313d60a0c08483d91516038439b87330e7227241468971068214ec32f89dd13c60a941ec8fb1012603c41fb954e854b023c085806300d2469a146c9c901da204447c428b811e042c04680690b12098414190c1051a01a4047810b00c60dec145428d811e042c04680690b120984141828505760a2e047810b011a01a42c482610506018c54580110842072c9fb86652959072e1ec828b0f42274c0e5897885170f644ea81cb12f50a161ee83db06520afc89b4283884e0054083808b020509861cb87a10f3628fa034c06903c307840f2c1090376023c031808d03ca0aec3b441e5854e1b6c4d18015021607944f5879913be141405989df03ef060449641e5854e1b6c4d180150216109c08383d90f3609dc4eb850501660aec0e5816d12f90786047810b00c6023400a80b701621b64ab181dd0a0a07843d2827714361bbc38e806b246507864ee84a313bd077604781cf8216005405b86d907b20f6c24341cb866a0782034c08f0216018c046801513ce049c03481ab8a0a02dc046808f00c6279c0938505021206ec0858015035602ca0ddc6db0e460d843b241ab824e042c21383d9002a041c4e9833505763ec4076813d82da25e2034c3d907b60c6451a81090ed2023c085841b07b2038409e837100d226a4a48830c827b042c00a80b6824f042c00a8277143a1bbc38e828b00d648cc36c9174811f018c084808d084e0f7400b83db011e06ec09e81f70356049c0e585090a1609dc377871d03ba2874145806b0ebe48cc8aa81cf036a07e414641dd811a018c04781bb027a07dc0d581270396142413b871d0dde1e9450d806b2466073c2ff89f08397005c545832505ca06ca093c1ab03ee04f40dd808f00c6042404683dd07b2072c2da869f0dae2a2c09389c314760e5c17585c70486598c4208aa90d76208c0ee8aab035226a410589d316ce0e84094832c83bb06fc1ec8263112e077453d80330811049e08483d9011a07dc03181cb07ba16d436b8a8b027a023c3d0812722a224f20e5c1ab03ee04f40dd808f00c604240468017036606d413081e50f4a0f748b983d90a120dd40e58a1b14320a0c2ea8285206509860d58017036a06cc0fb813d0376023c084808d084e0984284850b06ea28741458283051b503412242618356005c0d981f7036a018c084808d03cb2a2c1418696835707dc09e81bb011e018c084808d07b2005c1468a8b01c206ac555826103ca1e8439c839704862aa4138960b144e175c819427187ba0f64aaa41e5811a07dc084808f037604f414681e4835704241ec808d03ee018c04781bb027a0a3454580e10356069c09387a1144e18a44d44261821202340fb8063011e06ec09e828d0b120044054817b0b320f642038a8c83ef042400b826103ee496412dc3dd07b21b442f785b483ef07dc09e81bb011e042404682710a121eac12d427184c2018c084808d07ba0f6400b8e35054a06ca130d50f04c107de138808d011e07dc031810907ba0f6400b960b054b1b442cd85b484e3023c138826084f7005c13d81b4851b023428483730db6456c13b428b8f4a28d2142c3af1ffd09de13b8a210f36287213bc7a50f3a28f212dca390f3a286a0fbc6ed03760f741ed875f059a436a0e5ca170f4a289a0d2c3d90bf6101209ec08f002e04f40d281f703960dcc1ba81b483ef023c00b813d034a582c197806313c204241ec80e103ee26f4365825b13ce09c6142910083ef0dcc1b789e90c5226720d2c063027a27840dd808f021202341ec81a513d21b0c0e580e10e721ccc31486271c5638bc4ce81f713ce1e7c4ef850713b6096c0d389850bb640cc13889e30bce2762138c5690b1e22dc04987e7087e117c9d9425b93c20f7400b89bd036654348bb884113c622f42ea85690b1d07de0d281cb027a06ec213841b002e07dc28786d31c6a46240d941f780c604f40dd808f002a141c0fb88e904b507de00b828b24b1072e031813d011a2a2c0e58e3504e1072e00b91fc834b04f40dd808f00c6142428589df13b627940318017034a12a44f391392661069603181cb0952279a09ec1bb011e018c084808d07ba0f6409e81a50a121b5c3b289df0b6a1c744f5879913ca17bc4f341a580c6042404683dd07b2069454586d103ed06960318109011a0a944f483d901c21ce41ee90330b6a1b4437c89e6827b023c0318109011a04f41ba823104ee0a9434b413d811e06ec0948063021202341ee83d9133a04f40d282bd03ef0a942da41a593d2023400b8379035e45bc4f38793218227aa09ec13d07ba0f64a348373034a0a1a0ddc08f00c604241ec8017037607dc4f4876906e60dd40d781b5229e2792145c60113b107de046810907b20a2c3988063002e0a3454581f7073e0a94b0541f7811a04241ec873100c62a2c070873713ce1e4c4f5906b0486278c2ec8aab03ee1a5a146c3d9011a042414583dd04ee0a14393808d02120f6413b828b002e543cb054285802e17bc2fe960a84ef018c4f24271811a005c15289d90c0206ca0ddc08f07b2023408481bb025a0a2a130d0fd13ed08661ed8ab08377023c084808d07b2) (ReplayFast.packedGroup 6 0x1dbc032825f01161e4c4f38109830a24ea078c2911275022e3b7808d00ca018c4f4808b04bd02ee214842705c20e543df408b830a24f2032c08d00ca022c05d808f140a38d408489c50d9a4414ad285d301e227ea084c08d011602ec0478a050d8a019488295a50ba627dc078d0fd0bd6023451b86e70e1a27045128993145a0a7c176856901e224d4507845d0fce20ec45b82b10e72162a078c46f066502ee51b87951435022e032870913f60194384808d0f2a022c05bc9f1011e27b2045c08d0f2a019437383db13e244142f285fd13ea261c0de8e35137e0a7c176808b13de483449a85350176252c4b98e9107264352045c08d0f2a27c425081831295019603189e5034a2762031c08d00c61dbc3cb826114e206944fd4063875202340318a3f01162a2c51d80b7145201942e985d504862aa2032c063147e023404583a914760bdc05b8a29151a2a2c1ec80650cca03c414488c9104a10142ff8897155501960318a3f011a022c2c483a914760bdc05b8a29151a08645098a8b07b24dd44ea84a7093e101c2028957141200cc2f385ff015a2aa45558065138903c654586510cca197c1448aa9037e23aa05bc08d0752022c546808b011a0ea454583d9100d022e031808b13f617d4520408b80c6022c51b408f802a168494081092335022e031808b0bf627ea045c06311d227ec87e8017036501ee2fd954280cb175c0de833103c5018e04687a300c602dc03d80650c7203c4b31869f231204f2032c07b00c602dc032808b011e069413e89fd0432598c34f870b0e5239348c4898713da27cc4a589ef139627d417981bd0d8a02fc375845d05420e0ca3e408f811602341ee8a71140a289410c90bb0d8a27dc5078a2d21fa1bac22e8aad0ad238d44e0829f0b8e20ec42087e7117a1ccc2c5408b811a1b44726811714e228144a98219058901ee03180b7011a01ec0a2806502da022c53881a513f9022e21484210432022c9fb808f0e1606e40d59147022e19c20dcc421148206942f5953a835719444fb898713da27cc4f789cb0cbe1b1422e82a1256627d20b6d0fd13fa023c34f918913ed051604687a302d904f60a2813c82db03c4a87816d027b04f450b8117822e0ba20b6c08d01e205162fd89f0827b15ec00b933080cb0f641ed86d30212019424341178c7a096a084c3d907b6141c12940c387ba27d48bb8986816f02343d083a912d22a2c2c48261016e25e408b810913a61ca48a083a12cc614cc3c482891422197c0618aa9037e09843d08b6706be270c1758652821302341d4810911ce02340bb858882130a841d4808d0f4216241308117016e25e41c38a8b05ea02f408487db024f049c32f8665155206fc14441278372023454583dd0ba22aa40df81bd05122aac1d28278822f023454583dd0dd21bac5548a110cbe174429982dd0f19042604687a1016e25e405e838704c20ea4545881900f619940a2950280f70044210807a816f02340b3858880c702343d083a9002a042c1a68109151616241308283016e02c481f80b3050a274c1c1811712f20e9c29b8d1900c5045e1ec83db01da050c26e8486816f042c04681090b120984141834d0f4205b44bc80b7070e02b4ab189c3024e2844175951113a6030c41d9141102e051205bc34d0216005405b8a07050a13bc4e9838301da050a084c10b002a04242d08e35016d042608580152cc9018e55481090dd202342c4826107522a2c237834d0f42018c1ee83db09ba120c89b89d305420e0c09380ad12aa0bd40a180ed12f20d14236866514220a2405f81bf0596204c08b820b1a61049e1a6810b002a270c05882eb2a2220ec8bc882d02790426374808d04c216241d48a8b0f420f641ed848721f61b8468e966313862844144829f05d654441c281bf1076211c0618979011f0e9ca9c4069894227ba031c06900c6023c0858015020f02dc2d080b081e328dc3d18a1a80d338d4031c08f00c6042404683d900d203c40dd81c303ba049c5458a3b01c2041c1388a270c5226a48a8893a820f16244e98335002a042c213810706f6072c29a85371422123421b41278386023c07881dd13a606ec00a810b084e041c04683d9024e43144bc80ed1bd6268c0d586db039d07760f081c3011a1e840dd806900c60f645458243155207742ea8a29100e2a320eec1c3011e03c44ea8069011a162400a810b084e041c1ec8fc701da25ec0b8893c838706ec047810b01e201a40318109011a0f741ec89e713921b9415081c3151627a445a80e104861af439987370f3e2aa44ef828d12e20d041d3853b0a6e194433289dd0f160a2434f81bf0b6a278440d856911d641c4461848f11b5070e03181e113cd06ee031808d0376279c4f5879313d2070c0ee80630376070c4f3808d13d61e4c4f48277011e042c00a94d48387023403181bb13ce27ac3c981e513d106ee046808f01e201a41ec826103761e6c4eb8a39066a01ac0e1828b0df240ca145c3dd07b20f6c3af94690de239ac51585d51465070e0f281dc83770234130806304ee023c0dd81ab0576073a0d5c08f021600540d541bb811e042c084801503561da2078c08f0216018c084808d002a03c413b81c3037609820e1c08d00c603c413b808f0216042400a89e713d61e4c4f481bb8e4606ec0e1427784ee297a078c063011a0f741ed913701e2)))) (q (q (ReplayFast.packedGroup 6 0x98e9f782619126097e74788290e31081621a820525f9096e11191ce84a7087412586152645090e25d8f62843310fc0bf420ba70e5122104c2210fc500fe00883f5085e113c54783ef0b3e00fc2818a5283ef185425f8317101e08f20f6c6f1261107969cc8907087e1154111820f043653920f1c7ed27f107769af82b283a710fcaae8e7d120632048de889b0ad21b2444a81bd0fda4f7417c8ff6838f15a415693e08373240c8de88931122465441488790442184c13690d7270e4f84a1287110d8615a4b0d41ab875e09ba0d2c113242502a638b80a92979065617a884882ff115444991950a0105ae11a84310b620fc40fc90aa8263020c2cc40d18232547a061c615049651cc95240b7810624c2054c1c70bc64512046c07f026101d63cb879b15ad01be008883709ca1e2a034c43f28e9018e21f81d528b612342a88891112a21e444f869b07f200842ec804701ae12d202ec3cd0fb1005ea2c8ffc80230f640088407010624ba00ac5a5032900464fb806b00ba01a400880150f660774031401580d200544f8401193b227c44fe8011002b27e452d89f1095227b4ab18a6280231e740468017002200543dd89fb00de0d341a4895f137e02a44a580af095627b2037c79d011a1eec4fd806f122e452c48988b90e1a431c4f693ff05e60bd44c3894b0bfa53b2037d50102d6146c28f8973037227ba02ec069125e0174037817f13ee01ac0d289a280df017403489f113fa27dc3e1808d0f32542c4fc405d93f6017403787b913ed01be4fd805d00d227c40688a670f9227da034c9f700d2261c06181e313f201d43c887cd0f821edc4ec89fb13fa1c340e985f3016e06ac03789b080eb01a44c381e313f201ac046805d13f601d44ec879b13fa268c36c81e483c71f1ca8740b780ba1e4435e83dd07b20f6c48988b9016e27b436e8487222a1374312874080df24bc1ed806f2a01074e17b805d0f221bd449783db13e60c6c0f188f71182462c4699501136201be28d849500de27bc295897280d324bc03489f903a607dc10489fb0f8202340f6879b04c627f4a0089b0841301a44fc89f307b601743c887cd0f6e54644ec89fd11ee462ca80851b092a58ba0fbc1f713f601743e689d904c609944d8899f04fa27d40d685d927be26fa0e9c06913f20bec00b8011002a074c0fb89fb00ba1f343db89d913fa08244af81e507b20f6c36e849284130e24386805d0f221af41ee83d9069a0ecc433886511f622e437e87a90e86174c4f68625222907de497806b0f821b5c04689a313fa1e6c0f6c18513b1074e03489f913e607b40fb81d313f507de17d80170022005402e87910f9a1edca8c89d913fa23fc6608389229626fc1d980af069a257a0f6c06913f207964f680b7893e12b450040698a920f6c3e380b700ba27ecab390db12960b4c9068068834b1b6436781a483c71afc2ea86fc83c301247b541dd8d9e268a0e9c3d907b60d1a0e7c2231c0d072e26f884e8387402c2dd900e837f012483141bb85a60b8c10441a5929a069425684ab143906964a781a512a9034621383db0842125490680d10a8506e61ed80d1092d06ae32a941680c7018c02e89e8820f044408341a58952251a0cac61d0b2505d610e8e1882e304d452e416f86962fda0b6c01f07c905ae3ca8522828b10c49e1413d84ae065202ec73100b9049e89986fe822f0394799411588924bea084d0c92759041e8798780818300c41dc40bd887e488a05dc435163d023e08695468117088ca61407b9d664ab2032c62500910176031805d011601944ef89e500f60c444ec85fb22c901ee4f2894900f612ac4ed407b80f62762032c08b00c60174047806513d608644ee81f713b612844a4408b80ba022c0be808f002a060c059408b80ba019421383db0842022c16f82d707360e641ca80bb077a28844eb897d0a861b5424b89c7142a0cf4827408b8116017418583d7002a02f41b488ad020d02f6096805d011602f471a837e817b03c413d408b80ba022c14081ec8117017471a827a80bb0234045879f00ca018c02e89eb13be02f48a0853313ba129c0fb8948817b0234045879f00c601744ef80bd02e224b205ec06300ba0234045879f13be02f40bd892c817b018c4b889c90e26257445a88f901da215442b883f1026045427789db017a252405689bd05e2544205ec38b0542019403189eb011a2a2c09382fc80bb0234045879f00ca109c00b8011002a042408580bd04be2a04429839b00ba05bc0bf89a112ea040c4a78353022e273c1508713071620b406088550a360bf4b168d190cca28640df89b2817b02343cf81090216109c00a8173030a060c0818921127e247405e8117125502f605e839b12720a843898343071623e41c788550a360bf4b168d190cca24dc0df8926821304240be8185123d042600b8011002a25940bc885281e30e5417f835b07ad022e032806313ce28f41cd808b05fe03c415d83d681e3018c4f3808d01e20424540408b9386018c4f3808b06a20512045c06313ce270c084808b027a0cfc4aa414592d205e449d413d943a018c4f38065147a109c00a816b02ea25e4081896909da045c18e89d2822f0e6c8b1408b80c6279c0328a3d0736109c00a883b22f2022c4aa816b02ea25e40818969105a458c4e9408b81ae018c4f3801503a624ea032c063011a) (ReplayFast.packedGroup 6 0x21c47c98e411ea90e5e00b843f1dae3b442dd93ef27d6226401088e309d2091ca7042fd802e09bc17e92ff1f150bf62e988710106146c2a682fd0d2a0d6a17ed459112a227c448888d10f212ec2a68017087e1e441cb85bb0b7a375c24681cb071214b47ba8393288e1c5498e877308de245425882fd09650e5e21f921c86a72cac701426f802e0d4c76b420d841a09ba1c7c6fb0dee21221c5d03d1edd0e262a887b122f6116a1c3c44b0a8e10ac33b438590e23b5a1bcc903112221e444c88e3087e16ec30788a70cae1494a294249aae6047c1244373821a14e2150c43f1206089c3098893112246bc4279195105249fc43c8005000244c4316942707fa0fec38885830afa0a8437484c686e30524a1c436f880a562477843318aa21234198436d8a9a46821b4c3a720b10d9e01991b886cb15840978363810e4efa1afc4cd01450d769a5939509724ca47a2435b8ace2b021a9c3251d9d0d4618a8104869f4e549c58ec4869708e4a1e41ed8d0207b21a3c4812ad10d1621f855105523a1422941ed84aa07b499940d5812e00bc06a43418d0a42d219fc12f1f650cce7c7848d0aa20cc47cc86950ee22adc4778ad4866315943aa8ab32a4a1254265850e864b0aa421f855708a6548c448431d91164a8217dc4032b110bde21f801b0b4d0ba6970922c84a710fc10bc22d0a7100fe227803f042e1032124d43b0ac2053438f80cd20a509063c2867284334bfc809421787ea12442d58a4f24cd06e62dd8252832b3c4cab98efe82431d5c34a40e180fe52fa00bd1f1002d01f63aa83910b29005e30892e701c208640dc8ffb002e0bcc4818899238201f417b8f1080fb240c44a87ed112221e444c91c1112620a48ca8e5d1cc210fc0ed95e1237a509401e80050b7a16e405f861304424e1c13690d72706085c13784610e361b0c1248194802f06e40708ffb0432005c630902f0f8a444c120812100fa3f0c2048f11062e076c10e8c6f17e6237c89142198372005c973906a81c3005c0dc92e7087e03847f58903112640043099445272a0ba2070c9031132470417b8feb0812240c449843f00fe489ca5f8aa301c208649e78fb085ef01f40958e0310c20c9403042ed81c6597492941f39df64e320dcc6111fd6012200bc1b925d610e4aff801700ce07cc1768e6f040d0bb662381b8839751644488879087e0bb20dcc611025606e403f942b009106e600b806703e604ac21f844f244e01fc9738feb05e6504c3558fc907a203847378f17260e12fc20f8117027e054c839854d28b2224443c888d1ed214c42db9532802f1844032801682ab107420c8154802f0bdc0dc80892bfe04ac1c681f3087e005c22a8893232a184c9c3826d0396139c5248a4b207a19fc2b342f7837257fc095838d0c4a07cc02482f682ab1e140aa854685ef398c103d02d040e380a0dcc611037204ac97395ed0c4a07cc17b82fb00923bc217dc43f2a82005e0958e0d089e489c03f904b0c263e8c08b939502a6224c00b42f783724b9c21f845511260bdc3128613288a4e5402482fa85ef06e417b81f2837307cc97385d303710bde32885d306410a9626980a283e707ccaff963e83e70a940f9831d1fd63ce2152c61105ee4bac97381f30872489c15242f7a5ce07cc18e8feb00923c5a0f9c61105ee189418e812b25ce57b403f804907a23c6473984191c06480410381f3260d0ca6289856685ef184418e82f725ce189409593ef1d6a22648e0922700fe012476f80611f46380c43083258436482217bc31d25ce183c312843f27de2244913804905ee3c44a35903d20d10c7630885d31fd60c749738325087e0ca4190954120050ca6b13906e864b04ac913807f0092018410d94a724e21b0c1928eb50e7e52fc7d84325a37a16fc37493ef11260bdc72e96310b1e130c262930a8643071c481431d9fd604ac973831d244e4bbc15241f7822207da152c2f300923f241528902863b3fac973843f20fa5504854431b889a51c218cc23f2abd0c3622786190cf24c74af8934d08de1cc4431430b80923dca184d31d060f4d3491b95f085d30ba47fe41c7887e224c9c38613232a435c13682210e7a138c0e342fb9e263efc76f41c7912221e4449918710523da4a4c81c68373194421f80651cc2397478881b91ff50bde0248fc285e7012483642f1a056116a176d3af28450bae12593870a4a4a420b0c5b708fa12143ee816085d301247df8fa285cb444c98b807d08190586922816101450b761418ed4859b4a2402442cb8c324c62164d231261e1032162c4c9089a028a15fd3cf1e790af63b492ae855b112c0d082ac856312ec246852d07f21dbc2db866c854b0a9444942ad889634b487080a2854b12fc9a542a3a9a209aa14fc22300b10a462ad919e851b1bc4376860680230044450428b802215c2144c0110b51072600881c881a7004406940c580220312142c01120210a0e0088eac85030044ae3427d8022199a13dc01123990686008863a833b00449f940df80220672055c0110341028e008842c8033004400c404d8022100c0ff804d0b560fcc05591bb0146121423e80df015a06640cd81b70ba2091430286070d261bb43e487bb06420b9a13cc23f08ae19320a1c829232a09b493f93872702509c2738249028509de3b0827189fe086c8e74265847e522a04fc09f2961)) (q (ReplayFast.packedGroup 6 0x49d41a2434f9daa375425e43458c3210c498b85b1263a103423783450e621914326867b047e0d3c39d8db109790d3e6ef84bc868b10c42ab84f109720a121a0d3951e7d0cce8ca86250c264e54a23862b1e7a3d5496185ce866301246d98db5097a3b2a098cdc51b8204c2105d1950c26082c110833325be12e447a8ed8863b04b405c42eb9f0e32047b641c789b24ca2098c4bd1d9d039e15d812d016202e4009846f2c1a1c5a031c13100c6039c00b8ddb1bb20e1404392731f264a84abf815d019a09440e483cf06c9039e03180e7002e04c47cd8f8b087e155c229889110f2224c00b83852a623e4c309938b272a3d2a031c06301ce04c40e3801700924d547ba41c7802e039c09880631f1610fc00b8f9b287e3d6c2e980491eea0bec0e38ed682ff12fcb284063802e04c4481806302fe3e2c00b838510e249cc154d28705b505fe03180e70262155c00b8871010e0e14206927315462a747c985630d19018e00b81311eb6039c3488f97120622543f6889110f201247ba82a91f1605fc81e802901063e4c031848d14ca2adca9280cd015651b2154c0170262039c0248f751eb61a447cd8903112a1fb4448887902fe40f47c98613288d05fe00b8f97087e3b5c20681db284a30dc01e940b094e348a098c0e7055204c412e8133002e21c4043817f05d6183c18293ef1122101c551868b063a0c96b1c82da863b3b642ae8a9d1072158476293691da10c16438928685d705fc438825d002e3b54943831d1ee505fe0438871002e10fc17593ef060a224c448843b10f205fc2039425064a2a8c244844d02a655fc96a868b04a212e41448546860b16ac0fc808710e24fbc449817f237a16dc19293c12afe0574006928d264e094413a93c50c060c140e44325802e49cc1988f8482ff005c21f8ecf1d6a0c940bf8ec51da2210c76443339d9e510476842eb802e07e40438871087e37547c48ed50c2a511c7c893c12afe0944a1f96251ee616ac06041318552039c1998049002e0d041758ecb207a00a4041838b0262032c2468551156e0e7455942eb8092005c1a08f7327de224443c889911c6224c7a78333087e509424492a105d63dba1a0d3550667005c1a0804927de224c448919510520ccc7b68f4f1d6a585c79f8f5f044234ec9b383150e8a3dba199c2fb06824fbc4488879002e10fc1a2942506663d4c75a8f3d27165152199c34127de224443c843f002e0d14a1284891132238c4498333069d0d462b1853e869f005c1a0843f068a4fbc4488879284a224c1a7832506610d3e44c88e311260bac7c24345a7de224c41491950c1e3b3c7638eb52c2e3b147648149023a4e1c110824b09720d4410a4341802e01247c48f591ee60d0417d8ed4868310fc4818893113222444718879284a12241a08333889a054c1994341802e4d9c7c842a981ce0d3c1a0801710e20d14769890306ce0aa21a2c08710e20d721a0c691069e005c02483411ee20d9c769903d01063e3c1a2848d1e8e2adc066964c86831a449f6834101060d4c9804341802e0d021a7c34f002e10fc438808706ba3e547c384551d6a224c4488f47232a14049b38f6510863e3a1aec01727d64fb40108ed527820de4768434f802e10fc1ae834f27da3e547c38f5712063ad4449889911223d1c47188790292509424482eb1f1e1134199435d802e40f41ae83251f0e3e241048f5286bb3e447c782091ea90d3e00b8ed306833b1c1048ed4863b00740e94249a78a4f420b0c44d0992028c09788031fb1039e0b0824901ce49cc987890305b7005c21f88912c4a21e418e8f6e82c309242d280e7004618940338017087e0b6c6ed8f8b287e3a9c44896251f2621e47ba844d292610c40b0931c85b7092407382db2c4e56bc00b843f06823dbc7b68f4f287e11340a98893113222444718879284a12241994341ab5e16943128067002e10c498e83411b8a3d4c7c2824b0c2a11340b092568683005c21f89031126226444888e310f250942448331089a054c30a934b06664e5425c93291e790a9630e82a486671854125934b0cb612e43b785468663005c21f861506b90bc630d924485b749cc073424981ce008c019801704923e5c16d8f87254e3dc475396251f1e56d4264833f1f310b6e0198017087e1034a1f9317055358947b841b5836a06ec65042498066005c12492a727da32047ba42498066005c21f93ed1f16103498b943f21be3dd2073c2db01ce0bf4124426f8c2a575a124c0e7010621c481e826f086a005c1998f9681cf09bc21a8017087e3b4c76b95af1d8e092c0738ed12ae6113426482c31d92028c124876f0c1a3b1432d88e502e9039e00b8ed32b5e3b1c12580e70a3612342a882a908b60bc444c87351db10bc62b286850682549469f426f802e09bc178903d00523e3c071813085e309bc00b843f1dae3b3c76893ef112618541a7426f84de0cc417e84bb0a9a005c1788f968663005c7c382fd83fe380a16dc0170ba60bf419882db207a21c4014808306a63e4c94f93010b761a545508565157e10141fa931d0e0e549456784a315690b6e00b843f1dae3b442dd92a127de122416d433185fa174c00b839710e200a40418353253e0e642dd83310d2a3e7c8b291be8663020c28d843506610e6656686950aca154455f4397802e4bfc76b42fd802e10fc17e8397207a) (q (ReplayFast.packedGroup 6 0xcc2199c48101c6519a191c0672c7e0b6c0018333041e0d04107811306450d06001822929cd0cce033963f05b6000c183832300ce043c07181570663380425e43239d5e12f2186c3232592562a16dd2e9000610fc16d830d203238942ab845311263a3c13c8e07053f044c14f4279a63a121423e87dd086216c413c43258e623fca16dc003087e0c3416d821f0a7241447de43218052020c1d1807682430484463430d88620b2a185c0011d4d0c1e001843f043e14e2165c4bd0d4e0b2a175d31d090a00a42278619086216c40d08767259219ec24c819b1b6e201406f80a703650b76326821b0a710b6e2d8812d0e2e0aec0718b40859712f42278285207a1aa48b084da857f04347e542b1821e4e2c7e442ad86320aa6089810f1c7e10da0a3c5a503fe19e40a342738452473a106c1cb1f59082e7d581cb9c0e04f6071815682430484abc4131a1e2000a073cfa302ae381a06ac7610c8d00fe217803e80c71d8409d823f05760dfc1c08395065900f611f8c9e804b238caf94003920600f421f801700c6000c01280d501ce00cc15440e78262224c9c384b92726039a098c4532726471a073c3671f0900f60018871002e018c001803d01ab018c0018ea700423c0201ed3931da1009600180631bfe000c031801727260d647c8813f02923d2426083888007009406a800312060c944484025804a189406a8063002e0cc2012c0d5000610fc01280231d4e0b6c22a4027886a19ec16540258006005c06a830b00ce018c0128027050600f2013c025002e018c033800301aa0c2c21a8619004e12442d281ff0cf24f14322874b0eb61ae404d847b025e4862013c01700c6019c2a8848d004a0354328843f080a0afc2288ea71126224444a80210002009c8c38879113e0f941f183f90d924cb42ea84b501ae38e2012c01700c6019c00180d5061610d421f8d771af235cc2038ecb05ba113c142856d1da212e426684cb099e3b4c753848d0aa252c424a8ec50042000401380251a1a4ecc685958727f62a6c1c4857f025e185c27e94ad08e20e4c0c080b9170a0e3ca7e94f101da339206ac003271e005c06a82811ae90356031844f01aa000c00b843f01ce40f425e9161007a55346d440e7885e35e401f40d580064e3c0338003085e018c00b8345069e0d4c98e82832a4a00f4246855101060a1427e8ab2807b372425e40038006189400b820b00c610fc01e80231d4e01247b68f6f1206224c309938b068100f631283308007005c1058063087e019c1858619000612442d28679007a008c75380d51eda3e14b1284591f1a23d420e937d0ea20ab206ac033080e018c00b843f287e58844488db51ede21e409e844f02a6524ca1285b7091245ac302886901aa484201ec0630cf216942e98017087e04c42ab8453112221e4446803d01ce07fc0a3d3c50979039e21f855708a6224443c8893230e229400b8d771ae63b2c768847528460f8400083fb2716122c76284bf272a15ac278403d8aae10fc22782b08007005c105830b00ce101407382eb002e082c0118ea7087e155ca1f96211126226444888951e9e3dc47b788a51012470443c87ed2532076ca128003007a12849c58f3f097e4e540a384f109e608347af873102160ea413940e7802e018c21f81310aae114c4498891112a20248c38879113e0afca1181cb0002000c1fe8307207a11d41f08ed30baa4e2c25b8ec501ae051c0738ec8860f3b446e4889c857f3b2c6da889c8417082c01183330ba6018c3288017087e0c1c75382bf1b7e370c7a98f85120646f4449889110f25094245938b1e8620a48ca86130442435c9c3826d27c21b0c2b484c508e50afe0118ea7002e10fca1f8893061a3d549c582be861b174c031865106410c1e0318491002e019c1868dc5060e3e22186c067004616ac0318491002e10fc2ab943f1d4e224c44888a510f2524ca1285b709120c346ea8f91089e07640a9938b1f3a3d2425f93950c1a0d941ae8a8f07e6107496487830a8d0d7609e85ab09220d7412c886903e60f9c00892c886cb042c09684f70e76083a1aec153089e19c427483870bfe1e1406043078c3219e498e844f060d082e1998063002e10fc1ae834502620bec10543458922019c1a7844f05f6186433c931d1af20c1a199c017068a00cc206802300c610fc1998f871b8a37047a981db120601a422792731132224444a85b71f0a1f8443c87ed02a6509401e8489094e17742bd8a8f070a0fca199c033081a4c5c011801707be018c21f836506f204e46d680691206113c93985b7112622447aa833310f2054c2bd9425151e0fcc2448385883a107c23e84850a8e491493b437987be00cc206931706ca018c3288321002e10fc1ef8033081a4c5c1b28903112221e4a1288950fda22643f08893105246f42db806303b6578401e800524e6129c2ee857b151e107420f83672c56591a1b3d3290c264e547a243658046005c21f8f951b9e374c7ac81db120601a42ab92731126226444888950b723e449c588a50fc221e43f68f49284a00f425f93950916129c25084f10bba1c3c361930b0b210d4e20693171da90d1600b806302620d141a9835d827236b425e8ec686a7005c0318131087e1154449820b089e00a404191f722c21aaca09929f029e4f3c920420b88aa082c4494345802e018c033834f1206) (ReplayFast.packedGroup 6 0x56bc7ee80af00ca0134001801728be56bc41c83e927da0afc81b40fd80ca000c91e80af009a033c07e8e07021a20e47d140fd80ca490c00140cf887e078c032800323de086c91e810b24f102beb13806480d3088c2048c8480cb01940268043000601a478b80fd1e3202bc77f94bb019d02be001804300ca01a478b80af010e089c118935c81fb010c0328d871b0a02bc07e93331e2903f6032804300d23c5c02684dd0241033e90b88391dbd02be032804300d23c5c7788003087e240c057821680d3010c032804d000610fc0348f19019e08d404395af08123c5453593ef060e16ec11188990216065447180bb29063c6a067c06500863c64001843f06823bc205ec22904cd01a621a8d871b0a186414284cd0996133ca588edf25fa00f47788eff043e0dca032c04d00ca012400191cf00060214111820f0006007c4818893230e2342032c04d0086000c13b806500d2473cad78f0680d3000c8e78069000609dc0218f0b27d616ec0108003008609dc0348f0b04e21d54481889911c6088c0f780872782520c21b4069840a000a032c003009a09dc02181311c0e02f4086883900a50136001804d04ba04cc03280fd003601a473181cb20da241c06787f520dd033e08580871e020d64a0986ab001a033c95a41cb80ca01a407e804d046a56bc97a906b27da41ba034c003009a03f4034810b039610fc00d802300ca005c0e988950fda4e6442280370436075406b92bd03d1074e043810f0216114ca2c854905520f241b1818d02923f120e5c04d046a03f4001806525ea01a4085811303964fb412d90368397000c026806501fa56bc034810b04b6072a07ec065009a010c78880fd1e2e010c12e8133000658644498e8f2506044c08782531dfd03f602180651e220134021823504ba04cc00195af25ea3c5478c83070c2a043c129832280cb013412e8003003e02140e9806481cf15ec71b406586660134001808500863cb403288931d1e461c930946123f605b4085822308de15ec2888f0280cb010c00180851e5a08d497a93ef1e5d01360218003009a01940738ffb205e0c0478840e780ca000c02680e70086044c77f92730551039e0348065009a010c0018ef11e223bfc114903080cb589c05e804d0006010c21f80651dea09cc7814065822603f410f8e06809b010c00180e700ca082c131810b021e57b4129801b05ee013406b85572231098e00180e700ca241c0218003087e085c778420b9ff60bdc788406580ca039e021800301ce042c105826320da3fec788823f0036296493c42638216019c0218003002e10fc08782530036096c1589073050e0db212dc003087e08fca9a927884a7361c76f8149265202640ab84231e1a037407281c983920aca105c0e70216000c00f833305e608fc9cd919881fb34c427591a281cf010c20380bd00d23c4478b8557047e0aec0968b87148606140c083810eba03f2034c9070005010e4388042809b044c08780e680870bf412d843f000600cc021804d04a6381c089810d041608bc48191af1122000443c83fb00d2098c91c8ea3091a3ea2131cfa706e25982105c6250415096e0018043009a094c703822f29cd094e071804d0086000c21f82bb025a055c05c825304b612044818893232a44c49c3927f09ce3e9a12dc6250066082e10588a906dd094e0218003044e539a106d2830005082e0248ffe83170aec9e3404d809a000c021843f120602be05788928243240c4498e8f00060a841859294815f08b47478057000a20a48ca826d284e0d0c0a1404d8086094c001404390e2048402180af24fa0132057c0430242062c3288691015e483ca6682632046020c98040af82420136131840a808704840c5865100ce000c00b820b0086100c0ff85ab051a525c1f9841d009a4a34993821b05760ae405680af28ae3c245ca94ca80870484001820d0086429c087811306623f92021c20d021604840c586510d22000c21f85bb27d600048d7821b1fba4c0468f804300824af47f7420d8242062c001843f060e0d04811420b8242062c001843f04160d04800420b8242000c05e8131041a405a090c8710241072e83581132065048617e82630396381c09092e90316000c21f820b1ffe4fac000866e8417096c00141cb84c60484974843503161944033800304ee08fc3b0813b1ffe38340e692ff0d2a4e447fe41218316000c21f81cb267e0b74131820b0b764fac9f78021000222648d788e304364cfc2d893170ca2185411186591c0e091c18c8121008601da16ec1cb263a121423e846f08624cfc2d8818b00ce000c21f83070682405470e87dd0aae0c9416e41cb85fa072a191c003288e0aa20e5c003068a0c8c1318ffb021e044c0e58fa28647000c131832304174054087811304150c8e001801f0216062c21f93eb2aae39f4003857b08de0c8c288948f1c0e022c7d342638316098c00143458316000c21f8307017a3ffc1a0c21f230502f605e800286673a040014323887e14649f5430780064fac9f780012749062e438818a85b7474c3f9420d821e044c106418b80ce58fc16d818b204e388425e418b80ce58fc16d800306460c1c19990a90316083c08688391fcd062e217810b1d86019c907848103150cce08781131fce0cc609e820e8647019cb1f82db000610fc1918333041e08a429c810d1d46))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae2013c435050a1334013867b0b3a16bc3e940578006017c77980230c32015c00584dd086a018c7fc864100d2086c0ce90092a62220c9a0887b1106461c3f880e702d901a600194611a621fcc23788791fb254c4804406380ae4a9c005405780ae000c02f8e11027215b202bc05f0006015c7fc8ef30086000cac7926b259a086c0858113017d015e98786790c3257c439881450436000c02f8ef30036008c02180570fe61fdc3fc88790fda43a4a98803720124e2c7d2810f11ad017e001806900be010c94380d9081210d430c82851072067426584cd1dc23c7c24a8063091a024c195831719b903666c58d8f0ad901a602f804301b201a402f8043025e017c021800301de006c0118435000618640ce908d2a564ce2077c01b15124ae43f5821b0452461c8cc809280d3008c21a80030c32189432885d30cf22364049822900d1036602f80430592017c021843500061864077906115121fa443c953101b103be72d862509c215b206cc19d20bd017eaac805e817f21dc4ff809280bf137402f8679000618642278d2d017e362c7878491061102fe00d84dd00be169499c87f70fda137402f86790c32113c6968491017e036421895f124ce4d3406a83090342410423e823703b2136a06cc023080e507c30240bf8b6e02fc98b83090bda4db205fc7f921d21fdc3f687f310f2006c01183ff108a00dca4984a1091a12940ea8411055a13ca054c23f0316004ca8a409582920342040c00b005209ec0a340438016000c021949b1ef1010e0019007089e010c78e8023000639fc73d800b0cf2174c30c86250ca2087c248830920ba01a6a308e330fbe34c43f987f703ae1b2443c87ed265a4c7c7fb4043800639fc73d82070017010c001805f200e517c2bb80d9046a02a4005405f80be036402f943700be010c0018e11051e12f202fc05f0102002e33e800301261894005823510e201a2040c6250016000c02f80930226010c9358ff880bf1894005804300be08e4a2f85770151017e09980031ff2007c001823f00be3bcc09692790fe221dc8cc405f8006384425e40438086017c30c844f1a5a10c498b85b101aa1034322930505d5010e312800b0006010c842955920c1010e312800b0102087c00180428103017c30c844f1a5a1014140889c80bf01ac312800b00be000c7469085043e563c8309317097a103202fc625001601ac04a8003244a087c021d2b91cf23c3a005c00b0006010c05f8871009a020484394c1041e4ddc02f8111244e3f4a02fc433081229ac02f8a42817f000c7bf800325ce06fa021cdff1fd6000c6dc8043012b10c416594368087000c7bc8f7d1ea23dac0218ecd00464d12032d045048e4c6a021c003002f36e46de84bc8017002c10d92f50006086c021825510e23dfc0408be725de1024a5f8a7901fe556a005c00b002e000c0328433026e209c8064065802e01360018f7e802f086c001861925ae10c422785b1100a5684326867b05ca06843b38dbd04f1002e00181bf1fd6086c0018f511ed63df410e80930576002c0198023002e0c4c2bd846f2a2a06dc8d581991199002e0018f51043608740498db90015010e1bb92f51efd005e00e891b2531002e0058ecd18c23c8a005c4bd29c636f2001c003002e54fc005800303ca005a005c04d008616c4a1b85d300ca000c00b801b004610fca64890708aa46f48d781d51126224444a81bd043606c443c87ed0326509401b800b05f202fc23181df103a230404a80ef10964d2c2b785c281ab186411f8804819f12e499440658006536400b4055847e48d200bc017009a010c9434017920603544498e8f00aa010c0018017087e01940674101a58a0fc2032c065009a40a403283c90462000c02a8625087e04b479591f50e460404926832c8203021c1288151052e06343e0868c81ab224c74780550086000c00b843f01aa033e113929500b2001406740d580ca224c02a804d0086000c21f80d51b2649fc0908ee281ab01944498055008610fc9c98359029256cc9c34055808601349438065008610fc02a889308a603542ab8f2c81ab013403293170086040202ac04d0086000c21f80d51e5a3a3c6cf80551dd2048414f820e8243026412e828f04620aec1868db70b3e505202ac8091d1e043c02a4101ab5e103206ac235009a10c498e85b104ba0a3c06a81f90d0e092439640d5809a010c1f84065a90e0192057c5b101a9019602680430006005c21f8065015e4a0c1138057000a4a1c067c0cf00a6043c1e140cf82164ca404c81490972040418a8613047502be0328003015e033c02b800500860134943800302423bd4087861300a6511c9c58ef682430cbc001843f1206050c44940fd821e014a067c227000502be1068065809a010c0018065019e02bc1078113021a3cb47518052815f000c021804d00ca033c00b80af00ae000497480fd07864e2c7538f2881fb010c001810f0226014c9c58ea7086d033e02c80af843e073a032c067009a010c001843f00ca02bc6cf8ef906823ce49438f2d021e014c994830d083a12442cf83f0815f019c0268043000610fc2d88431047e09e41f88d81028a0d046d1406580ce01340218003087e0164032821b286e051413c8da306823602032c21f1df10136001806500363adc05780650006005c91e91ef01fa033c0f4821b25ea) (ReplayFast.packedGroup 6 0x3d200fc09100be000c82f8063107205447e7800b2122402400f8067086e08a4086805b0ff6439c0ba4067801640247438e830f221d8410f80671e3e02ac041823f2caa55841de80710379019e10f800b2122092c87b82652119018e048800b0006424482f805f10e207e49e588391e3e10dc7bd82231f9e0074086808b00b6001c3f995af10f20564846405f8122048402f905f2106018c21b922724da3dea031d2271ef605243c8811d00c6402403390511e3d019e10f800b2122092c87b825f211a20cc2d28269047e09940ea93d90209017e090809100be489c0058f931f0a156c91f80cf01ed018e08e8149013d017e00580910242019c09d843700c656c402f4063803e156c39d811300c6104497c413b801602440908067027607440c2901283a3048400580911d02019a09dc11d02921e4404fc087079255ba033d2271ede41a403384370552027c7fe94dd233a074204fd2271ede21c44838f1280cf41d49138f6f00ce09840e840679cce1894033809f1ff90486048812120be420c7e79597027605467f58f7a8277420c09d84370016023c848413ba10631847bd801f001642446308f7b021e04ec804821f0c2a016c3f988bb109504ee7438e83013d0486048800b024204ec0a88feb1f09054609d81511fd610dc2908f45097e2a7a0a8cfeb1f2504ee21b80510a4204ec11480591d1e224c0e8801f298e05420e8d4ab27ca41a209dc43702760744221805e83a301448518fe30ab61cec0f195c08277014429084371ffa41a4438873b03d10486048800b18c204847c28f45247e3e4c2ad84bf01ed04866308091001604ec0908185803e087c99c87fb1d1e4704471889302a2110c30a824b0546116a0a8d58f2145048683a90691f8a55b408788931d1e04b40908083149504ee0a8861502a2110c3128067012204ec8098ffd2c823ea20a8c62500ce0244005901f027721c409d40c38892030a048c79100160244b16916701561c842038d231a4a1e8467c409181221dc40a88184839f1854125825f14ad06162038d268157020c055415181062b5209dc7910016021c1e4834b013e56bca8186ed08120792055c78d2a06054449840918156000c09d8093075e002c8328feb1f0208a40e88435001641947f58f81003e024c74e8e99107204bc7ea84c10782043418b824700b60d543fd87f3055e217c864835701f603e43988091027e073c05880b70a2a060c2038b808277000c005813b03b2061209dc23f00163a7409d4185800602ac005823f0f2204b4335835b047e002c6308f811d32087c64e81850302077cb2a41fb893a0f5a055c00b0266000c80780ab0126002c83288712a3a08d4ad78f810446074441c812f1faa04342048b688157002c74e809f810e0d2c128824d04720f2414d83c5234a4c1c01788c72ac202ac3a6809e83f31e443b095a7026a08e41e492ab0f0e38d46b740638ab6018a0e8c1d1211104de363813683df1e6c63a40bf817e07bc3d2879d1ad907be05f8d050f3234020efc12d047e1d340ef80a883d3156c0f492f908220a420f4c01b003e3bfcad98a9f1e31079667c8d230f36349a0f1c2231f25077e15d91f5016202e468b832d08d60b84a584105820604141b095da83b342242a7909083a742942b380be83a33cec84841cf886a10ac26684cb296219120e6d5432639072e2278259048106fe2279046837b21c4190413bab2204ea098d0f9026106deaf5827881b70bd406d416d85b205b20d5c2810979032631080c8833b1b340e841998b3a0bc20cac39124a9062621a88d8827704ec0e641778016591a0b7c2f50cb905b6171824e809f05ec0bb804e8297159c8528ac0814f029ca3740df82a62462016c1fb005a037a0a3d46f016101c617182d103d652d403892d0828b05e40c285148287142428282ec826f323457f40ef9aaa03bc6ab413191d244040db41219e2648f47b740ffa6c601d2077c7931ab1039e5498ad10f362b5206ec0dd19ce330c1a18cd081bb2e3c5bc833d16e101d654c8075152e2a5206cc1891c520642037c3a700dd035600f917c8193134cb08403d81261cac01e8f78817f35646aa879b19f9020604080c902de332c19c8cda81030ea466480c880d33df437c8f8280cb0f2c89287d080c7044c8cf405f803e19ba02ac31700a9015e15d812d01ba2f3a02ac21d022234f48e9885a8087549424a84cb0a2d009e25f810f2895005e08487f28027038ca478119154a052c644400b9bfe004ca4d8f050015004e009938b002d004e0018057002e36e46de828300161694013823f01525454096805501ba004c0cc8511256a46040aa40278006015c00b8f410506002c24886790086112c6dc8f511b7a18640498111062e087410383091d9a3dac15b90c921e621e403291d2802f015c0018f7b1b7236f430c80171d9a009c00580430cf2124425d95310a9621ec96e88a5230e04fc9658f6b2be24c7406a92c90e621c8c237809301a213d401ec1111e81009e02b8003002e3b349748f6b003a009a00bc00300ae005a013c43500ae000c6dc8f511b7a18642b68285004e3df426584cd1f06076c94c94b10fde00f48e08093043a06aa02bc057010210d400180830052113ca09828523ee40f43558077099613340a7849705024a7c01384bd1c2a20543c58ea50dda19b42468e8d0df2)) (q (ReplayFast.packedGroup 6 0x38d42d094208223054401240f1a07a0d6a06cc36b017d01863c8905529424fd405f40138006004c6e88ff8802704ec009808907a21074071925f004a52fc09590870f22024c3b483af0e762ebc681811101e23f4a009c13b011252fc09d80890256018407183d1004a497c3c880930ed20ebc39c8baf1a06004c17690fb065633d419d8cd905820bfc45695b706520362078cd1701e24d6a0a8c791057a024a09dc1e1004a374472d903d20be073c0d59064823b0aec0a340db83de329a06acbaf02f6355a012d03d0049017623a80d4808b0d34135402580563674012403983ee3ea497f8faa804b000c01c963f00563dec0058f8108923d4499f8f7d23c200944404039800600acb1f92e9005658fc99f800b01c602dc01c9091211a16ec04195890efe2cac0228d44807300acb1f800b01c602dc99f805d01061dfc5958039210a16ec2468d4480734cfc04180e30efe2cac82880330a96123469f8b291a8a1ba42e085bb1d123f440878b9b02ce05f401c405d81c64cfc00580331d2e425c74d90890a96020c3bf905116563f54246810f00ba02dea92931c80bb34fc6a28b291736059c0be85bd00732f5467d816f1002036a015c03900560106001900c8073010497380390056010402e80b7009247c47fd40b78882593c03f80b7297e381a05bd2272bbe3e8a02ed2e7016d0106001802b0082389c01c805d016e04741a39006823b3d4425d8ef3003611143ba405d8056010471380391c2204cc05b811d200e159409a84790106017208ecf51079a1234071812d0106599c0b4936b1f4a043c52340b780923fe2048c419084605c2020c02b1c4e00e40248041016e381c11285510aca024205bc0411ff215947088133216501060018f51044e381c803802d8976152c016402b80560124053804123e2000c05b411b91ba09ba05bc0b70092010401580391e1e3dac11691ef0fe620e47e086131b7502de0018049008200ac01c90671cb6159408d81ab006a419430782fd0106396c0d5906500524a7c72b90612b5216ec0f58b2b236e353c05b8be1048e147495d411b810615941e6929681d711149c440418056010402480a78006418a020c003008200ac024905d244e01fc7e094bf0126028601a95de8083000c0248041005600e482e8f6b088a12ec72d81ab20ca183cb1a884d0fe6439c38c4041809200ac01c8f6b20ba0104787409f83560dc46d4402b800600aa048c245193900ae973802a80bb159409a83cd00ba55a4a768190809f54b48f7402b805642744768e95009e027c843404f80563dfc01c80910b56028420180a703fe0fcca92848d0a9634fc0278b9a81433dfc791801b2a624cec43d40918976028404840a78226043c107813d1fa5028684a8e950356426ca9791e0812342547bf93351e4500ae9738039012200ac05080930456103407540a1881a123415d8d112a4a46cc06580b4808302848ed402d82260472015d5ff00720244ac4802b0082483c01c8091005600b42468221192d00b60718091007256240158041023609142468d43005a1bc4376813b1d1900b6197848d1652350c019812d03160aec1c680a719aa00b4177951b077a20f41638cfa8237038c08d411da966069208dc033091a04745948d2f29e212ac66a8d3f0ace1f2c3de815119f60d246a4404187d616cc08d8221192e32442508b01008229ca08dc0e3035a047487c870707a60c7408d4151965234bc66a8cfb0aa6067208dc093091a2ca46978cd519f612ac1a48d3f0f7a3522015d52526d6126c015801924ce10648fb4019aa4a1224110811b003101762b2875900b904ee6a385d51a8904866488b010942325a08ec48d1652351c2568d2e8237125435180cb09360b4c06987070346328c2568b008033324469781a323660062050c613014102469738090820b203c44140f7821e472a048c2fb0072024407b84452a6221ec94396291ef103de01c82fb0122476c3f988792a6200e2048c5ab1d9a02449078f1c812308b46c58d8f0976152c04887f3114601640d2810f01263b8415d8099061a055c786819b1b6e21a40e281b28123184ca9e4071aa5a476a022c045167212842538d35223a359201cc003012201c49aa92e7210640247bd8071211e0bec78f91db00361fcc3fb87f910f21fb48748039086e00d439f8113014a13e425c93292b2d00e63f685ab004600e401b81d501ae0aec096814680e3024403890931d0e3a0c04fc565216501c6038908f20120824846407180e20246024905e80e301c48489009211e4234048908f086e08ac841809f1ef61404467844f244e01fc0848fce813f423c21b822b013d03d63b591210b66499a067c433089e43940d0863322425592048c73120123a1c0468f7b012206ac78f4091845a47e2038d09100e24024847908d019e10dc11590830e7e329407a854901ee140446a90e9012205fc78f8fcf03b6046c62c8889034e060468b40f7a11e10dc39f8f7b02262ebc0bd8ad281eb4024847908d086e08ac39f8ca51d06424c07a80911e3e076c62c81a911be06ec6b19565217a193c3ec8d6b07a617548618d6681eb4024847843704561cfc3fe40cfa11e4024846808d1ef608b404fc09125723c7a048ce87035501c68419009211e423482f858508ea58241f04067827e4b72031c24b043e097c90a405f8446) (q (ReplayFast.packedGroup 6 0x62a146c17f271606ea143c1652716073a142c2192716074a140c47710f509e64749543017100f610380850399000e001803c84ef000cacb427380064a4a0f3c00303cd09c600182aa84cb000c6c542638006426a130c003212d096e0018e8a84b3000c6c74253800637ca127c0031d2909260018e7e8127000c0494243800636e2120c0031f0108ee0018ea0846f000c74c422580063b3210cc0031e81085e0018f82841f000c752420d80063a72105c0031d0d08260019094840f000c79142058006423a0ffc003213907ee0018ff883f3000c80741ef8006401a0f5c0031c2107a60018f7883cb000c84341e3800639ea0f0c0032109077e001908a83b3000c84141d380063dea0e8c0032125073e0018f1e839b000c78741c5800639520e1c0031cb106f6001905c8377000c82f41b98006419a0d9c00320c106ae0018e568353000c72d41a3800641920d0c003212106760018f248337000c84441918006427a0c5c003201106160018fd082ff000c7e0417d80063f4a0b8c0031fa905be0018df082d3000c7e7416780063f320b2c0031dc1056e0018fa482b3000c7904151800642320a6c0032131052e0018e8c8287000c78e413d80063c9a09dc0031de504ae0018f6a8253000c7a8412180063df208ec0031b79044621d827c817f0c6c094815b017e5732081c871002503c60328566805719fc01540ef8cfe0ba2073d1810a7d038e03f93c081bf06649644025804a0342032c23901061d5c34480651c8d014e086805281b70c5c112904481b3021cabf40d5898250d2067c13528c502fe18a924a816f56b40c640ab826a0f242b08362813f13040754089829a4282041d3110cd61d5c1be40439ca6010a03bd1b3092e135c0814061821e12fc30a8223062e58ea025c2a52591011e434948c8087054ca57800d02ba113426a88c5240a2d9c35780de807311340a9957f03820944abb4033aa6e1a642d1840c8053184c0754025863e21a2009c089004a004c0ff85ab025a02aa009c013005200940098019079a038c09682bb027a020ca0981ab00861a9c447402da3be1fcc94240298d2200643d380258112004c0418029004a10bc01684030096525a016c089004a020c00980190aca038c0978043017d00960098025207a0224009802d0d2222ec0198047207a00e480c8219202900e682895ff1c0e40f41df931d08de01847aa901f044600e2030c54d0485011e0448083207a004c34880b71176401c80581c3201e402425d854b091a478443f88b10a5e04fc498913b156900ce04495ff0006024c81e802d1176414401e804700663e040dc8f7c8067024c1148032808f42140dc9088806702240098e030bd21a4481e905101c6024c00c8029010601ac019931d253e06640f5846f08fa12140de80470d7201848db87490f6e24c4aee8424808f3a7481d8e8c806742440fb8fce805b004c00c80890016027c0198e070082000c81e90071ea24024112802c8067002c04480130032027c02380350052020c2278077048e380c01981d523da024a04fc44f23ee00a404180772bf6033c0b2816703561bb48e140338016022401a844f0052020c03b824728260dc4891801300d600ccaff8245008e035406c81ab013e0d3caef8dc481b314e45348335171503561b8800b03563a5473f95df1be502fe24090388113020c04480128157038c08e408981c600a49eb84051ec101a639f87ad2bb1018670181eb010600a494f963c808f08847f7890e80871f0462240258052020ca6d40198d2e002c34a40138032020c014929f00264cfc0128791039a40f400580ab0086039c05781fa8087020c81e814a8033004c012903d003d004e0018019002600943c88111212a1be4041813b15a1006600980250032022492f95fb1ece023487f810b0436010c7038003200e3e942ac83ab2bbd010e00c80130112497c0128791011a1da47db813b2bf6000c0498739075e35ac68186f902fa42142ac8d568033000c0098061004a1e4493e85970032402c37c842f008e04d403491b12012010c1da40699c2204e43a78636808f1be47a88227048a328a00cc003004a004c030879124fa165c217808300321cc439c8093026a46c406a80ef005204ac6b783bd030605cc023893103d6160200cc0f10106009400980610f2249f42cb80bf207a04ac00c8dbd00d23dec0d58d6d0ee23e0200cc791207a04ac014927d0b2e2b4c11680d90a0a51b400c8ad101b60dac0c1812081b71e4481e812b01b604d417640d981b2327205fc02500c2004c93e87910b2e020c0788ad30a9240f409580bf06d6088441a412b8dde06ac05540f18026018493e80250f22165c0418ad307ea1d9438e8093075e08ac014929f03f602fc0a18c7481df1e4428a847f0c5e03ba06ac7310f2215243cf87a30f2a1454680862f1ad9018600180250f22004c08880611ea2401c80587370ab21be407880d5027635ac5d6876906ea089c65140f1821e044c7d2813d0125035606a95071aaa05ec5d64061804a1e4404180610aba03c2088c4030255018601280130106018439b8e7f0222100c842820903564222088c791025653a48df908480c30444041802500261e4456995890806541c1108029207a42942b38c9d29420dd40e9806106d202aa09dcc431c1104460418110825707fc2d5904d0c16) (ReplayFast.packedGroup 6 0x5940e7844900c100de45d80372642098caef8170806f0814aef8168806b0f040b84017802a021c438816a802b021c12e8133002a0f2400b80350292034418f89332aee093c0d48085023900d643882a3006a029c0d1812b02fe006c08784bf00d24a1201ac871054604b41e492cb10da00d425f8037009a58d41204037a59621cc8748475010a043c35a954b0a920d8c1024017802a04b41e48087002e05249c580f10319005e00a812d0792021c12e8133002e06a4095817f021e00e40d1823900ca020c2b381bb214a50b40dc4017825a0f244388475002e08940b286b50a92152c1b181ce802f4b2c436910d002e00d425f810f048218542238884806b0f24043825d026605c41299367007205a200bd2cb10e643a423a8239025a21c4ad7840f17061e9c02b8f2b026246043988b8d170a128c27d401590e2024c00a82a310b2000c00b80a7034604ac0bf801b250a041c3f9401788ea4b2c43689cd009a08640838240802b024c42c8003002a090402e81a2802b021c43895af002a0734095817f0036088c030805b087a005a00ac871002a4b2c00e886d10ee21e490d945d2b32048200ac225011e0592009c015006a004c0f48c61011a01240de40138026050c0f7803703ca08b48ed87fb03360aec02a4037825a004c0f78249006e06dc0de40378286006c0cd823f233221d443b90e724361c6201ac015006a00dc0248063009604a497381fa80c7004c11292e70555012e024804b012a183c031922729724ca40e984b901d5025612092e70345018e024804b057603843078219044212fc22380551099016602c92e718a606ea02ccc5303a5015612585452382439c951826921ba15ec3a9404b814e02340264037806a00540098057006e09641328099002600dc09d819d025a081c15d80fd02ca092c113806300b20ea43fd87f30a8a084470b944e806f04b402582bb00aa07e4131822d23b61fdc3f6801b00464ae486c803704c2075406b814680ab015c02a813903d6025404cc14902ae4ca404c80d1063e039421181c8812b015402082270036056c25f810f00b601a6b1a87f280ab015c02a96130292055ca5c93290132034418f80e508460724100820a80ab006c09682bb00aa12fc9f4921b0479015600d817d0c1e08b48ed824b00c647643fd83a90e62439c910837a809704b402481a303f6029c155860f045a476c00d91d90ff61cc439b90e703720f3415d837b062a504201ac015006a318408e8013044a09040db812b259621b430a936703a64e2c10c84bf2c6500d600a803503f208340db9559034500d600a804b0582006c0f581b703f64b2c01a886d02b652e49b3818a809708fc02585b1262e06dc18c80a905c231c4931824b043e318a025c7a70026012c09e82ab0ab2232c0b294b926520afc25c80c280971e9c025955902fe52e410081ba8097006c25f810f27d249ac3f987f70ff206e443c87ed21d2156492784f2806b0b04965911b10ed005600a8049006a07940de804b25ce07a2025c1ef0336024c115860f0026050c8ed801b0fe647640ef88792c6a54c4ad184b903b21224226815306a100d60498035009607e41208263244e02840b8404b812600d4025809325ce0134121811d0252183c02a821926524e2c25c934303a611bc0344055a5ce04a40499617020e233a01ac0490126004c01a819d03f2098c0d191db0ff243a439f8237041a044c02a8171265212e490f934280ab476c3f990c90ff6439c08980da806b024c01a82c10082006c5b540358126004c01a9451040d00d610f80930226006c8f787fb0fe61fdc3fc854510f21fb48749617006a008c05295a32a6200dc10284a5271613cc25f817c809701240de81a3025607ec05392272c2e05fc46784bf2c6900560498feb009607a47f58129023a004c11282430482025421885b1263a092c1f88199043205d402a882b042e21f400a80df299d06660a4938b01a206640e940959fd60894120812b259621d443690e726ce05d4142404b8026012c0cd81ef0286024c1148feb049602540018149271603440ec8199862a54c48948414812b58043f9887923a654c40b3938b03b1012e04980130226012c0ce81f9003608a48f7926b0ff61fcc0d190e7263a11bc15481a108621134152820d046e4c7443c90c9002606749c592c902e2066418b90450b6e524a025c0930226004c025813b0452111c6c482ab263a11bc30a81f726de0a1a025c09302260a3498e846f0096088c0fb8777051d012e98e8431012608a48f787fb0fe6486c873887902ea105418a94cf047a02542db827104ee094c0cc844d0095037e2db80de851b044c14681fb00bb088c02e428d822608a48f7926b0ff6439c0ba828d0403112425d82008597184c9c242c98016029a06dc0db2bbd099e1158266828f16ac0a342c78c2207ba015c7910055077e39c873f03bd0b06009813a857f004c0e742bd8c26089c8ec42b78c26089ca7a42b38e6e15643ff42b1825a50a2065c49501964792157c41f0c42187c9649266855b184c8ea809285370a6c0bf42ab80260732154c8ab25c50a8e01e822485431114293405f821a017a03ec56500f909e6621827882db0b440b6407d8d0a01f20eec44d03b90a7e1e080928537577c04940698a9601a214bc5ad090a54da148c7d719361f62147c15b2716)))) (q (q (ReplayFast.packedGroup 6 0x4ac002c045001206ec00281fb0206073400d805b00c21e4400182c326ea018c044808b0125018e08181cd001206ec02d8003003655cc0b182b7014d01860dc805b00c255a4001406180b6011400481bb000a040c0e681fb0126158c00d808b0cc62d9c044800280b7011400481bb000a07ec08181cd00360b2411691db0ff6439c02d81b92586018404681e705920f3415b92c080c30b24116867f21ee06ca02dc00503f6040c0e682c923b61fec8e08545045a011400481bb0036099c0498613057a4b7c39881630379011600481bb000a07ec08181cd0036091c022822d23b63a4c3fd81b30a8a092c30981a302a603bc0dc92df057a06f439c8093001206ec0228103039a006c15b8162808b001403181fa8013146c00281fb0206073400d8083008a024c004810b00b60af416480a7034608040de823f2ad21d84030405b8206073400281fb01060114004810b0126146c398805b0592029c0d18201037a08fcab480618c6a169400b405b8216024c00281fb043e040c0e691db0c261fec2a291c10c5a09a42bd81d50b950026049821f0036070c0e2805b0ff61fcc2a291c111c6439c864826929be09ac04681d703b60e0c0d980610c260af431693830e261b0c00481970b1e22dc8bc8847231e05049a840618592029c0d1823f0b4a18549528a4d03710116041800503f6040c0e6801b065e022c02282bd0592068c1008069037a05240308125023e2d0c9928b50808b087c022808d066e0d0c87a4045a1ce43cc3fd8831008a016a046cd3b042a068c30982c881170cbc10f817f03ce4afc08682110fe5020e00281fb0496068c164810300e20732034c00503f6040c0e68201037a092c30a821f003601a4053808303724a9446e8e8f1052016c69d831501da04940bf4083800a07ec10f8103039a006cab490050126042c08f805b05b605fa034c44923b6097c8d488dd0a5209ba030c113107206f200bc06103710016002817f00d2021c04180a70c1e022c049822f021a005c3f98dbb03765814abf408b80d2020c053860f000a05fc3288103039a023404f81ba8107001403486510206073400d8083011a022c0dd408d8156000a045c103039a006c0348005010605fc328851b011a06f49f4808b0fe502361e48239010e04d43b095690cd642b448680ff0371022e43c95af2b3206ca041c08702fe024c0f3810d0446016c3fd87f321ce43241088adb048e0024abf80fb098206ea002c1a90356021c002406980d2562c42c406983460b243098103039a01a48f787fb0a8a113c041808b0c5a15ec11882bb2b39022e0d18083089e09540d481ab0462021c14a408382fe068c08181cd00d247bc3f990c90ff6439c049805f027e0d62034c227059101962af800280c70b2412581a280c3006400f405d8252088402640598efa00aa02bc05715fa32642568c8a80af015c57d84a71925015e250849f1605015617182df05a64dec0ee4039807201540e680490c220a8a02ac14300aa000c0058207039e152c25d84450c264e1c8ef88af119e0a8409f8057044a089c1ac805925be04f202cc1cf0976152c0058207088a477c4518057044a06940498227270e22bc150813f119e184c09d802b21ae10342bd90af07e203f420e812280af073c2a584450016081c25d9387115e0a8409f91df119e184c2198be70276088486b92df0af604f401583f080ab000c0a1805525ce015c3be81530ac623d4a26854109a251ea02bc22500160ab410340478d5611340a985632826011a02ac05525ce089202ac00b040e089c3098143027a156439b92df2716235453081648097203440590e70ff214f4a1340398016000a01bc1fd2af500d635986a10b3a1a0a019c60f254900b605980b9012e0ad2012c2270081005e90b810d24c2029a00ac2270595004e0978435089a054c26482c32362479c7d9912f05ae10d40b040038026097400082c70492066c12e8133010e000c002c1491266216408c83c9004a061a001c167010e21c40a181e90036092412e813300060794307809f03b2113406c8153278205740b6824704a200340e4886905620a7a001c005010e21c412480330c2a06dc14b824904ba04cc23e87dd0862059c0f488710286024c0018223062e00540ec844d01b2054c9e0815d054a0c9c0b68251001a07241f88869079e1a1caf893db0ac6410200ac4c1020a54c2002c167010e21c40a1824904ba04cc0de8615000a0f2404f803903b100160b38871028607a400d809300060f0404582470012036408a81d88003004c3088013010e09740998871002e00d41e4800102924e2c068831f126655dc106824f04b215541054001802a0f7c00b80350792021c12e813310e200040268241023a0894307803900b1000609683c9010e097409988710002113406c815302ba0d8c0b6811704a2158c173820f041a093c12c82530e6e183c00d822701ed000645d8001033a098c6ae81a0800309dc01b820701fa073c30782270a9612349a5823d005a21ec457882f000a000420093a90a5900de01b860f0096043c6298168809709dc01b801b005900de9908204806b21640498871006e03641238035009a090410c84472bbd00d604980350036081c0ce8165044e07da01ac03507822dac0be4037812600dc02682410432074c22495de806f024c4388037033a) (ReplayFast.packedGroup 6 0x44001800f0ede001481e91f12542090411284890026111c09495a3004e2202008c0050022000c010800f000a13242b092a10912004c0fc81fb005a0122009c00d000a11340094021801e0034002903d089a00e416092a10027021c0ae80f300c50046002903d04ba004401c81cd00260122008c005001e1dbc0108010805b10d414095a280430974007876f000a008402481a3014e111c8ed87fb004f238c1374021800a004a008c19b088e097c08d400f800a0b0c001400d801e008400681332bce06aa006c021001a0044ab1800f0912054c2b19229000a40f4226948d00fe021c02481cd014e068c0fd812b076e476a010c021001a00440078467000a004c2434021801a0044ab181530ac648a4002844d0d4a523404380552301003e91c8006801b054c2b18005001a4c7422680030992481ca36940f0ef221ba006c01102a6158c9148005089a0084006800f006200bc001920d0992157c8f886a30d5e1acc35b94eb23a20724004804901b246941b193db0c460c0c1629327035e14342da82750329008600280e32782021c0048065009100462b181532746001e0018005804e4b9c81e8005004e004401c841d18fe23d4218938b000e00bc9c980250042010c2d580c12422090c00d802c80871074003802f001a054ca0988f302aa06040bd918101650086013801108624e4c012903d000a00e420e8c7f11ea107c003802f0062003c00680190396010c21882e710d20ae415880b5048a0fb40474011889a0084051861f00164e4c0128c7f207a00140088027008e0164121805680b340f400280270022002c0108c7f2726113401280a30c3e011c47a80392716006c01680578b560aba016c16f11da078c11d810f0059011e01c840d07de4b24021c13304864ae412d402189a200440138007001e4e4c81e8021026607ac0214021a07a13440088027000e003c010811d0486010e08084d108560162010d03d000a00e400584d1085600440138007001e010c010824903c60794749805903c1010e00584d108564e2c0b7817d04a63a4c02c8184804340f400280390036001c01093e90fee1fb4a44800b09a210ac0088027000e003c81e8043049e23b402c8208808740f4002803900364fa43fc90e90ff61514268842b0022009c003800f02a608b4021804700ae016c02c93490475016e9a4820e80b34aa49338a8f259202542bc40578ac64eaa023c027000e00c49c9903d04b60fc40a5857b228a4bc40bb814d00da011a021c007005e4832013c005000e00bc0189393207a009c20e84b909aa002c01c804902fe0b240fd81ab035206f4972812b23b63a4c087805b0ff206cc23790e909e613e42a487310e6e06e48e8867f024d00b63098fe0804f009c47a800b000a001c0069393207a113401c804903720b240fd81bd0e6e00b4a0980430c260884136817f119e12fc084884b01262404070812a805b01fc02d812a804f23d40058005000e00bc9c9903d02a6113401380490372460420390fb059206f42a394050e6e1e146928665051255fc03f843a804f001c0178153089a039a002c007005e4e4c14191f125420124013812b23020012013d2a10ac20a0c2648007005e054c217920d23021a8c06789090a1d001e0a984e9000e009c2648b31085e09f2013c0e327264f0400584e904ae575402c8027005a06040bd80b91c6a02e401281f305761bcc1228056805b009c02c827b02a600b4226938b00f2038c9c993c10016009427482572baa48a443481f302f204b404982450ed204dc71a8080804f001c13d8153005a13a4226847d004e107420f83ed18fe4b246db9245012e19a448c4027805a002c003846f04f64e2c81e803901c64e4c012805d0a92009c964809909220fc2013c11d04a6092400d80268133167c003405d800e11f4242805904f600b4274825702a657549148869259202641f592a900ba1c0458d4099800e09ec23e848502a648a492d802d259240f45479245012b17142064059800e09ec0168153001613a412b95d5207a23f42b1877d083a1344914854110d2513407a9269259201745478095294601643e74095800e054c47e84d10ac61df42a0922904f600b4964805d0856491202ec57301a6483202cc5eb081900b602c93c109a61e0c488817b030223d435886a70d5e001c34f90bf001613a412b95d5038e00b43b49123019101669e084d30f0624440bd818102a6001c2268547002223d431086ad272613a41f683e700b200648f14059a302033416980d301624a040cf86070cc2182a003d3930016012407181530256016c02c800721f61e0c5984059a726002c02480e30256016c2748153089a11a4233854725420442003d3930016012416484e9048e038c095903d039a07ec8ed87fb21ce1fdc3f69383000e025424881a90356016c01280590d72158c36c86e100ba06e204ad489036501669c9800b00920b24071812b03f606a40d5805b004a124435c86d90da61b8402e81b900b219fc3e7405d81c604ac81e81cd23b61fec87391c10a8a184c274824725be02f413581bd01260ea405f813529fd0096012805c811f06d40d8408d8a9650c2045c1030279018e3c4815f00c5022696c852c81070afc43881ce80f353f4187832c80d34f9c3c78063874a01e2012c21f004901862408038808b088c10e81288013)) (q (ReplayFast.packedGroup 6 0x1fec3f987f70ff2151443c87ed21d254c4052820502a20acc00bc02903a1004e0058024801b004497380050006002c00c8103000e000400681d31aba0132008c0050006002c00c8001037a00440dd8051088a04ac03f8feb244e52fc14d802a801b07a497381bc8013040c003801b23b100168f8812f1072040c00092870196101c004846f0022002c0068013000a074c10c84c100410016000800b1176040c003802323f6001443a8877091a439c90d800f0e320682009c103250e000409780cb080e00248f88011001a00b400b40118206001c00080190056004c0dd8071025500362b28483025e20e47d987550f4e1334049832b01ba0ae4056802f16350026081928723e204bc0048019200a040c00391f10002006400588bb001a10ac25c801100420074114809310d6009c0c4401d803a47bc69887f30fee21e43f680a4801b006421a8103250e101c000812f019647c441c911f0a2e1d2c3b08093065600340188e3518fa06b40d3801e806302e40c0818314fd007e31f8e351a36007c305814c805f0a9ca78807d0e09008608180070002074c120829d042d004608180070002003c008829d004100b600081bb107205fc26081ab025e040c003800b00fa068c14e81b880570064053400d801a011200bc00d002d00960068024805300340154027801a1a72010c00d1c4d00660068048802b00340204013801a07ea008c00d03f1003e0c5800d8002003cad7800c801f003c00680110016004c4388007030a00d4130400f801e003411a800b10e2174c2078fdd001a002c2e98011000604bc00a80cb0176064413c8d12802b00340058011000604bc065904280230034005800310e20684007812f046a56bc05d813102a2103c0e886f91fba3482007c015001b003400c8085001e00040dd8011001e0004105800d003202140dd801302d2021c12e813310e23c04a0983590d5600bc09f8227007e4694013802d0062024a008c3050005003e006801110e2003c0034011802200a400640118026146c0168013001a00644388085250e05fa006c00d00020812006c03309820064438800704ba0034099824f2a6221ec4048829010e504c1ac86ab027e4b7402f8549012621a47eb400d84c600cc260851b001a21c400380a7000654c414e887b110607fc41487f100221a2c8dc4011800615941ea8871000e008c043824f04ba04cc01b8021276a0a6410d824704a2093400886150426053c0c980c5031d00860438871000e006400d8020806f0034a4e80a6801b21c4003801302fa093c006825d0466000404381bf040a098c01ac4c10c2a03aa006c00d04ba08cc0098871000e0b5416882cf02fa07940008087079e04bc43482052866061c260854900cd00360068033802605f2006c00110e2001c00c801b021e00341024031821a0c5c02580f8805b09dc0ec84c102cd00a64388029000d009e12a8231283a0a4c94583bb01d1006630880188043075410181f1007646dc937401990e2001c00081d32a6221ec22280130432130400c93870099006600580030032108c43880071fd6004c10c800103a61304010833f042d00667f584350026086400081d30982021c0058871000e008410b83d51e6e01a43bd80188043074c005829d048100663c7872506bd005600592e90005004e0a483591072000a008c29122664a72007c613013d003625d808c800f00e40068011000e0674227800f00920734217826504b2004c933812f05164b1404d91e52a4e06040df4011801a00e40078049039a099400840078002073c2248039001e003402481cd085e001c112813b040e08b4009801502ca1304933857b25b5005601c800d001e012475181cc8027003c006806100920732007c00d040e00e40008007001e004c00a82552a0609d413f8019044a073c045822714ed006600a8255033900560398001001a001c11281cf007a059426084450cea0052009c007044a003401e8565001e01ac008c2592165003e0008007044a096413281cf010e003c2b283d50022067430784490026091c12682510522089c00c8311025e48aa00cc007044a003401e80871d4605941328259260e024406a8092802700340438007044a00f414c9231241e17e42064011810e06fc0fa92c6801f001c112800d007a10bc04382650002003c22781ed06b20954355806f0ae9003e045819d0002073c3b884490c1e021c003822504ca0964007807b02ca13049b4884d119e238c2f080330cae024c12385bb026a0f240ac80c7016e0a62007c08b033a00040e787710892183c2a4848d011212e42608165023e0524039809d00ee540c6a5400d8016067430a8001010611240068007044a024c1118001010600e441c816500a609cc260963a801b00040e7803904b209943b08135047e00d40068fb32ad2480c36e9584801b00e411f81350ec2002c0ce8001011619ac3b8800f001a04ecad78087079204c403a400f815e007a006c25d047e00040058039026a19ac04584350ec20674003822500321a7401b95792b0a105c28a824b043e31943ea910f028a05cc0e04007800e3fac10340078072441c01c8625059a0732002c01d25ed0006002800709ba0002003c00f001a001481e844d0022001c26485612542503c21787250f120b7c906918107de499c28780cf081a168c4284011800a) (q (ReplayFast.packedGroup 1 0x2402781d88013002c0818007000200542098445001e081495c800902a21cdc00b40158016040c00380010032003c6ae80148033006c00591ef2572) (ReplayFast.packedGroup 0 0x2040c003800500060044973800d0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35501 : (runProg 6 (evenMask 217) (s35501,get4 s35501 0) p35501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h56 h71 h74 h80 h82 h85 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s35501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,Z7649,(R u1 Z3 1)⟩,⟨Z1032,Z4596,Z1032,Z1032⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5335,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨Z2693,Z6284,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z382 71),Z3649,Z7768,(R u71 Z382 71)⟩,⟨Z1238,(R (R Z4839 u8 8) u36 36),Z1238,Z1238⟩,⟨(R u74 Z2161 74),(R Z5466 u36 36),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2892,(R Z6609 u104 104),Z2892,Z2892⟩⟩,⟨⟨(R Z665 u69 69),Z3866,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1422 91),(R Z4962 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2362,(R Z5747 u56 56),Z2362,Z2362⟩,⟨(R Z3099 u108 108),(R Z6831 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z821 80),Z4264,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1552,(R Z5138 u36 36),Z1552,Z1552⟩,⟨Z2547,Z5984,Z2547,Z2547⟩,⟨Z3247,(R Z7014 u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z88,Z3510,Z7681,Z88⟩,⟨(R u21 Z1099 21),Z4672,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1894 101),Z5362,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2740 101),Z6484,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u74 Z488 74),Z3739,Z7833,(R u74 Z488 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4863 u8 8) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2227 44),Z5493,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2932 121),(R Z6626 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z702 74),(R Z3984 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1477,Z5021,Z1477,Z1477⟩,⟨Z2389,(R Z5780 u36 36),Z2389,Z2389⟩,⟨(R u121 Z3137 121),(R Z6859 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u82 Z913 82),Z4344,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u91 Z1592 91),Z5173,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2578,Z6022,Z2578,Z2578⟩,⟨Z3277,Z7332,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z185,Z3568,(R Z7709 u104 104),Z185⟩,⟨(R u82 Z1140 82),(R Z4756 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u37 Z1960 37),Z5383,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2795,Z6516,Z2795,Z2795⟩⟩,⟨⟨(R u27 Z524 27),Z3784,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R (R Z4885 u8 8) u56 56),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u37 Z2291 37),Z5587,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2950 57),Z6702,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z737,Z4052,Z737,Z737⟩,⟨Z1509,Z5058,Z1509,Z1509⟩,⟨Z2431,Z5820,Z2431,Z2431⟩,⟨Z3179,(R Z6924 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u91 Z964 91),(R Z4456 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1641,Z5235,Z1641,Z1641⟩,⟨(R u35 Z2613 35),Z6078,(R u35 Z2613 35),(R u35 Z2613 35)⟩,⟨Z3304,(R Z7354 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3613,(R Z7744 u104 104),(R (R Z294 u66 66) u69 69)⟩,⟨Z1203,(R (R Z4789 u8 8) u36 36),Z1203,Z1203⟩,⟨(R u57 Z2076 57),(R Z5421 u36 36),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2839,Z6547,Z2839,Z2839⟩⟩,⟨⟨(R u80 Z596 80),Z3823,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1389 91),Z4909,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2333,(R Z5667 u36 36),Z2333,Z2333⟩,⟨(R u121 Z2982 121),(R Z6771 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z804 80),Z4156,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1533,Z5082,Z1533,Z1533⟩,⟨(R u80 Z2465 80),(R Z5857 u56 56),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3204,(R Z6984 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R Z1012 u18 18),Z4532,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R Z5303 u56 56),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2675,Z6246,Z2675,Z2675⟩,⟨Z3326,Z7388,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R Z7662 u104 104),(R u1 Z15 1)⟩,⟨Z1040,Z4616,Z1040,Z1040⟩,⟨(R (R Z1867 u99 99) u104 104),Z5341,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2698,Z6452,Z2698,Z2698⟩⟩,⟨⟨(R u80 Z390 80),Z3665,(R Z7806 u104 104),(R u80 Z390 80)⟩,⟨Z1243,(R Z4844 u8 8),Z1243,Z1243⟩,⟨Z2170,(R Z5472 u36 36),Z2170,Z2170⟩,⟨Z2900,(R Z6613 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R Z670 u69 69),Z3875,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1426 91),Z4983,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R Z5758 u36 36),Z2371,Z2371⟩,⟨(R Z3103 u108 108),Z6836,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z825 80),Z4280,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u27 Z1560 27),(R Z5152 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2562,(R Z5997 u104 104),Z2562,Z2562⟩,⟨Z3259,Z7024,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,Z7686,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,Z4688,Z1109,Z1109⟩,⟨(R u101 Z1899 101),Z5370,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2771,Z6492,Z2771,Z2771⟩⟩,⟨⟨(R u74 Z497 74),Z3746,Z7840,(R u74 Z497 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4867 u8 8) u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2235 44),Z5506,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2937 121),Z6656,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z707,(R Z4000 u8 8),Z707,Z707⟩,⟨Z1496,(R Z5032 u56 56),Z1496,Z1496⟩,⟨Z2398,(R Z5786 u36 36),Z2398,Z2398⟩,⟨(R u121 Z3144 121),Z6869,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u82 Z922 82),Z4360,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1606,Z5184,Z1606,Z1606⟩,⟨(R u82 Z2582 82),Z6040,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨(R Z3286 u56 56),Z7338,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3574,Z7720,(R Z189 u66 66)⟩,⟨(R u21 Z1150 21),(R Z4761 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u37 Z1972 37),Z5398,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2802,Z6526,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z546 91),Z3792,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1372 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2304 101),Z5596,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2954 57),Z6720,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z4080,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨Z1513,Z5065,Z1513,Z1513⟩,⟨Z2435,(R Z5833 u56 56),Z2435,Z2435⟩,⟨Z3186,Z6929,Z3186,Z3186⟩⟩,⟨⟨(R u91 Z973 91),Z4472,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u80 Z1646 80),Z5245,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2641 u99 99),Z6084,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3308,Z7359,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3619,Z7754,(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4801 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2096 121),Z5432,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2850,Z6554,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z608 80),Z3833,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1394,Z4924,Z1394,Z1394⟩,⟨Z2341,Z5675,Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6776,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z808 80),Z4180,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1540,(R Z5092 u36 36),Z1540,Z1540⟩,⟨(R u57 Z2490 57),Z5866,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3208,Z6991,Z3208,Z3208⟩⟩,⟨⟨(R u82 Z1016 82),Z4548,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1750,Z5310,Z1750,Z1750⟩,⟨Z2680,Z6252,Z2680,Z2680⟩,⟨Z3351,Z7633,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R Z7666 u104 104),(R u65 Z27 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4640,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z5350,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2708 37),(R Z6464 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z406,Z3689,(R Z7810 u104 104),Z406⟩,⟨Z1247,(R (R Z4849 u8 8) u36 36),Z1247,Z1247⟩,⟨(R u35 Z2185 35),(R Z5477 u56 56),(R u35 Z2185 35),(R u35 Z2185 35)⟩,⟨(R Z2908 u104 104),(R Z6618 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z681,Z3881,Z681,Z681⟩,⟨(R u91 Z1430 91),Z4995,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2377,(R (R Z5764 u36 36) u56 56),Z2377,Z2377⟩,⟨(R u57 Z3111 57),Z6842,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 Z829 80),Z4296,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R u27 Z1571 27),Z5159,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2566 u18 18),Z6006,(R Z2566 u18 18),(R Z2566 u18 18)⟩,⟨Z3264,Z7028,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3545,Z7692,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1132 82),Z4704,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1937 101),(R Z5375 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2778 u38 38),Z6496,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3754,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R Z1330 u10 10),(R Z4875 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5525,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2941 121),Z6666,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4016 u8 8),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1501,Z5039,Z1501,Z1501⟩,⟨Z2406,Z5793,Z2406,Z2406⟩,⟨Z3158,Z6874,Z3158,Z3158⟩⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R Z4384 u36 36),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R Z1627 u16 16),(R Z5189 u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u82 Z2586 82),Z6060,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3294,Z7343,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z247,Z3579,Z7724,Z247⟩,⟨(R u71 Z1182 71),(R (R Z4774 u8 8) u36 36),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5406,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2806,Z6531,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z557 91),Z3811,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),(R Z5615 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2974 121),Z6726,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z4104,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨Z1519,Z5071,Z1519,Z1519⟩,⟨(R u44 Z2440 44),Z5844,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3195,(R Z6974 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u91 Z982 91),(R Z4500 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1650,(R Z5275 u36 36),Z1650,Z1650⟩,⟨(R Z2646 u99 99),Z6090,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3312,(R Z7373 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u71 Z345 71),Z3635,Z7759,(R u71 Z345 71)⟩,⟨Z1229,(R Z4807 u8 8),Z1229,Z1229⟩,⟨(R u44 Z2119 44),Z5452,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2855,Z6562,Z2855,Z2855⟩⟩,⟨⟨Z628,Z3840,Z628,Z628⟩,⟨(R u27 Z1398 27),Z4939,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2350 u38 38),Z5695,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6819,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z812 80),Z4212,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1544,(R Z5117 u36 36),Z1544,Z1544⟩,⟨(R u121 Z2516 121),Z5879,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3219,Z6997,Z3219,Z3219⟩⟩,⟨⟨Z1022,(R Z4564 u36 36),Z1022,Z1022⟩,⟨(R Z1761 u66 66),Z5316,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2685,(R Z6262 u104 104),Z2685,Z2685⟩,⟨Z3359,Z7639,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3463,Z7676,(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4656,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1889 101),Z5354,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),Z6476,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3694,(R Z7814 u104 104),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1252,(R Z4858 u8 8),Z1252,Z1252⟩,⟨(R (R Z2220 u99 99) u108 108),Z5485,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 Z2916 57),(R Z6622 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z3890,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R u21 Z1461 21),Z5000,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2381,(R Z5774 u36 36),Z2381,Z2381⟩,⟨(R u57 Z3118 57),Z6846,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4312,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1585 91),Z5166,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u82 Z2571 82),Z6014,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3270,Z7033,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3551,Z7696,(R (R Z164 u8 8) u36 36)⟩,⟨Z1136,(R Z4720 u56 56),Z1136,Z1136⟩,⟨(R u101 Z1941 101),(R Z5379 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2790,(R Z6504 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3776,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4880 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2276,Z5567,Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z6690,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4036 u8 8) u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1505,(R Z5047 u56 56),Z1505,Z1505⟩,⟨Z2420,(R Z5812 u56 56),Z2420,Z2420⟩,⟨Z3173,Z6881,Z3173,Z3173⟩⟩,⟨⟨Z936,Z4416,Z936,Z936⟩,⟨(R Z1631 u16 16),Z5206,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u35 Z2597 35),(R Z6070 u104 104),(R u35 Z2597 35),(R u35 Z2597 35)⟩,⟨Z3299,Z7349,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3596,Z7730,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u71 Z1194 71),(R (R Z4780 u8 8) u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5413 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2829 u56 56),(R Z6539 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u44 Z574 44),Z3817,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1384 91),(R Z4902 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),(R Z5648 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2978 121),Z6730,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4128,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1526,Z5077,Z1526,Z1526⟩,⟨(R u44 Z2447 44),(R Z5849 u56 56),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3200,Z6979,Z3200,Z3200⟩⟩,⟨⟨Z1006,(R Z4516 u36 36),Z1006,Z1006⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5293,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2656,Z6094,Z2656,Z2656⟩,⟨Z3316,Z7383,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),Z3642,Z7764,(R u71 (R Z350 u69 69) 71)⟩,⟨Z1234,(R (R Z4816 u8 8) u36 36),Z1234,Z1234⟩,⟨Z2148,Z5462,Z2148,Z2148⟩,⟨Z2886,(R Z6605 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R Z642 u5 5),Z3859,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1402 27),Z4949,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2354 u38 38),(R (R Z5713 u36 36) u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u44 Z3069 44),Z6826,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u80 Z817 80),Z4244,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1548,(R Z5128 u36 36),Z1548,Z1548⟩,⟨Z2537,Z5956,Z2537,Z2537⟩,⟨Z3240,(R Z7010 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u82 Z1028 82),(R Z4580 u36 36),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z5329,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨Z2689,Z6274,Z2689,Z2689⟩,⟨Z3376,(R Z7644 u104 104),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,Z7650,(R u1 Z5 1)⟩,⟨Z1033,Z4604,Z1033,Z1033⟩,⟨Z1860,Z5337,Z1860,Z1860⟩,⟨Z2695,Z6286,Z2695,Z2695⟩⟩,⟨⟨(R u80 (R u71 Z384 71) 80),Z3651,(R Z7803 u104 104),(R u80 (R u71 Z384 71) 80)⟩,⟨Z1240,(R Z4840 u8 8),Z1240,Z1240⟩,⟨(R u74 Z2162 74),(R Z5468 u36 36),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2894,(R Z6610 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R Z666 u69 69),Z3868,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1423 91),Z4963,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2366,(R Z5748 u56 56),Z2366,Z2366⟩,⟨Z3100,Z6833,Z3100,Z3100⟩⟩,⟨⟨(R u80 Z822 80),Z4268,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u27 Z1554 27),(R Z5148 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2552,Z5986,Z2552,Z2552⟩,⟨Z3251,(R Z7015 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3512,Z7682,(R u35 (R u1 Z92 1) 35)⟩,⟨(R u21 Z1103 21),Z4676,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1895 101),(R Z5363 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2748 u85 85),Z6486,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u74 Z489 74),Z3742,Z7835,(R u74 Z489 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2229 44),(R Z5503 u56 56),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2933 121),(R Z6627 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z3988 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1483,Z5022,Z1483,Z1483⟩,⟨Z2392,(R (R Z5783 u36 36) u56 56),Z2392,Z2392⟩,⟨(R u121 Z3138 121),(R Z6860 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u82 Z916 82),Z4348,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u91 Z1596 91),(R Z5174 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2579,Z6024,Z2579,Z2579⟩,⟨Z3280,Z7333,Z3280,Z3280⟩⟩⟩,⟨⟨⟨Z186,Z3569,(R Z7710 u104 104),Z186⟩,⟨Z1141,(R (R Z4758 u8 8) u36 36),Z1141,Z1141⟩,⟨(R u37 Z1961 37),Z5387,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2797,Z6520,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z531 27),Z3786,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1363 27),(R Z4886 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2294 37),(R Z5588 u36 36),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2951 57),Z6704,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4060,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1510,Z5059,Z1510,Z1510⟩,⟨Z2432,(R Z5824 u56 56),Z2432,Z2432⟩,⟨Z3180,Z6926,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z967 91),Z4460,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u80 Z1642 80),Z5240,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2616,Z6079,Z2616,Z2616⟩,⟨Z3305,Z7356,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3614,(R Z7745 u104 104),(R (R Z295 u66 66) u69 69)⟩,⟨Z1206,(R Z4794 u8 8),Z1206,Z1206⟩,⟨(R u57 Z2080 57),(R Z5427 u56 56),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2840,Z6548,Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z3824,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨(R u91 Z1390 91),Z4915,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2335,(R (R Z5668 u36 36) u56 56),Z2335,Z2335⟩,⟨Z2998,Z6773,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z805 80),Z4160,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1535,Z5085,Z1535,Z1535⟩,⟨(R u80 Z2471 80),(R Z5858 u56 56),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3205,Z6987,Z3205,Z3205⟩⟩,⟨⟨(R Z1013 u18 18),Z4536,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z5304,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2677,Z6248,Z2677,Z2677⟩,⟨Z3337,Z7390,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3446,(R Z7663 u104 104),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u21 Z1044 21),Z4624,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5345,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2699,Z6454,Z2699,Z2699⟩⟩,⟨⟨Z391,Z3666,(R Z7807 u104 104),Z391⟩,⟨Z1244,(R (R Z4845 u8 8) u56 56),Z1244,Z1244⟩,⟨(R u44 (R u35 Z2172 35) 44),Z5473,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨Z2903,(R Z6614 u104 104),Z2903,Z2903⟩⟩,⟨⟨Z671,Z3877,Z671,Z671⟩,⟨(R u91 Z1427 91),Z4985,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,(R Z5761 u36 36),Z2374,Z2374⟩,⟨Z3105,Z6837,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z826 80),Z4284,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u27 Z1565 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2563 u18 18),(R Z5998 u104 104),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3260,Z7025,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,Z7687,(R u65 Z116 65)⟩,⟨Z1110,Z4692,Z1110,Z1110⟩,⟨(R u101 Z1901 101),Z5371,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6493,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z498 74),Z3749,Z7844,(R u74 Z498 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4869 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2236 44),Z5507,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2938 121),Z6660,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R Z4004 u8 8),(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨(R Z1498 u85 85),Z5033,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2401,(R Z5787 u36 36),Z2401,Z2401⟩,⟨(R u121 Z3149 121),Z6870,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u82 Z924 82),Z4364,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1608,Z5185,Z1608,Z1608⟩,⟨(R u82 Z2583 82),Z6054,(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3291,Z7339,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3575,Z7721,(R Z190 u66 66)⟩,⟨(R u21 Z1152 21),(R (R Z4764 u8 8) u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1998 101),Z5400,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2803,Z6528,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z548 91),Z3794,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1377 27),(R Z4893 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z5606,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),Z6721,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4084 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1515,Z5066,Z1515,Z1515⟩,⟨(R u44 Z2436 44),(R Z5834 u56 56),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3192,Z6930,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z977 91),(R Z4476 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,Z5252,Z1647,Z1647⟩,⟨Z2642,Z6086,Z2642,Z2642⟩,⟨Z3309,Z7360,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3620,Z7755,(R u71 Z331 71)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4803 u8 8) u36 36),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2100 121),Z5441,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2852,Z6556,Z2852,Z2852⟩⟩,⟨⟨Z618,Z3835,Z618,Z618⟩,⟨(R u27 Z1395 27),Z4931,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2342,Z5677,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6777,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z809 80),Z4184,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1541,Z5095,Z1541,Z1541⟩,⟨(R u57 Z2493 57),(R Z5869 u56 56),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3209,(R Z6993 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u82 Z1018 82),Z4552,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1752,Z5313,Z1752,Z1752⟩,⟨Z2681,Z6254,Z2681,Z2681⟩,⟨Z3352,(R Z7635 u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3456,Z7673,(R u65 Z31 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4644,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1880 37),Z5351,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6470,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u1 Z421 1),Z3690,(R Z7811 u104 104),(R u1 Z421 1)⟩,⟨Z1248,(R (R Z4855 u8 8) u56 56),Z1248,Z1248⟩,⟨(R u35 Z2188 35),Z5478,(R u35 Z2188 35),(R u35 Z2188 35)⟩,⟨(R Z2909 u104 104),(R Z6619 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z691,Z3882,Z691,Z691⟩,⟨Z1446,Z4996,Z1446,Z1446⟩,⟨Z2378,(R Z5765 u36 36),Z2378,Z2378⟩,⟨(R u57 Z3112 57),Z6843,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z830,(R Z4300 u56 56),Z830,Z830⟩,⟨(R u27 Z1572 27),Z5160,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2567 u18 18),Z6008,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3265,Z7029,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z7693,Z141⟩,⟨(R u82 Z1133 82),Z4708,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1938 101),(R Z5376 u36 36),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6501 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3756,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4876 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5529,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2942 121),Z6678,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4020 u8 8),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1502,Z5042,Z1502,Z1502⟩,⟨Z2414,Z5799,Z2414,Z2414⟩,⟨Z3160,Z6875,Z3160,Z3160⟩⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4396,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨Z1628,Z5199,Z1628,Z1628⟩,⟨(R u82 Z2587 82),Z6062,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3295,(R Z7345 u104 104),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z264,Z3589,Z7725,Z264⟩,⟨Z1183,(R Z4775 u8 8),Z1183,Z1183⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5408 u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2817,Z6532,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z558 91),Z3813,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),(R Z5616 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2975 121),Z6727,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 (R u71 Z759 71) 80),(R Z4108 u56 56),(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨Z1520,Z5072,Z1520,Z1520⟩,⟨(R u44 Z2441 44),Z5845,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3196,Z6976,Z3196,Z3196⟩⟩,⟨⟨Z985,Z4504,Z985,Z985⟩,⟨(R u80 Z1651 80),Z5282,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2647,Z6091,Z2647,Z2647⟩,⟨Z3313,(R Z7374 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z3637,Z7760,(R u71 (R Z347 u69 69) 71)⟩,⟨Z1230,(R (R Z4809 u8 8) u56 56),Z1230,Z1230⟩,⟨Z2122,(R Z5454 u36 36),Z2122,Z2122⟩,⟨Z2856,Z6564,Z2856,Z2856⟩⟩,⟨⟨Z634,Z3841,Z634,Z634⟩,⟨(R u27 Z1399 27),Z4940,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2351 u38 38),Z5699,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6821 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4216 u36 36),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1545,Z5119,Z1545,Z1545⟩,⟨(R u121 Z2523 121),Z5953,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3233,Z6998,Z3233,Z3233⟩⟩,⟨⟨Z1025,(R Z4568 u36 36),Z1025,Z1025⟩,⟨(R Z1762 u66 66),(R Z5317 u36 36),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2686,(R Z6264 u104 104),Z2686,Z2686⟩,⟨Z3372,Z7640,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3465,Z7677,(R u1 Z36 1)⟩,⟨Z1095,(R Z4660 u56 56),Z1095,Z1095⟩,⟨(R u101 Z1890 101),Z5356,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2732 101),Z6478,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3696,(R Z7815 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1253,(R (R Z4860 u8 8) u36 36),Z1253,Z1253⟩,⟨(R (R Z2221 u99 99) u108 108),Z5487,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 Z2929 57),(R Z6623 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z699 80),Z3891,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u21 Z1467 21),(R Z5013 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2382,(R (R Z5775 u36 36) u56 56),Z2382,Z2382⟩,⟨(R u57 Z3124 57),Z6847,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4316,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1586 91),(R Z5168 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2573,Z6016,Z2573,Z2573⟩,⟨Z3271,Z7034,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3563,(R Z7706 u104 104),(R Z165 u36 36)⟩,⟨Z1137,Z4724,Z1137,Z1137⟩,⟨(R Z1957 u104 104),(R Z5380 u36 36),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2791,Z6510,Z2791,Z2791⟩⟩,⟨⟨Z512,Z3778,Z512,Z512⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4882 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨(R u37 Z2278 37),Z5572,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2946,Z6692,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z716 74),(R Z4040 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1506,Z5048,Z1506,Z1506⟩,⟨Z2427,Z5817,Z2427,Z2427⟩,⟨Z3174,Z6883,Z3174,Z3174⟩⟩,⟨⟨(R u27 Z941 27),Z4420,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1634,Z5214,Z1634,Z1634⟩,⟨(R u35 Z2600 35),(R Z6071 u104 104),(R u35 Z2600 35),(R u35 Z2600 35)⟩,⟨Z3301,Z7350,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3598,Z7731,(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1196 u85 85),(R Z4781 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5415,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),(R Z6540 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z3818,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨(R u91 Z1385 91),(R Z4903 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,Z5661,Z2325,Z2325⟩,⟨(R u121 Z2979 121),Z6767,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u71 Z765 71),Z4140,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1527,(R Z5078 u36 36),Z1527,Z1527⟩,⟨Z2449,Z5850,Z2449,Z2449⟩,⟨Z3201,Z6980,Z3201,Z3201⟩⟩,⟨⟨Z1008,Z4520,Z1008,Z1008⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5295,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2662,Z6096,Z2662,Z2662⟩,⟨Z3319,Z7384,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z3644,Z7765,(R u71 (R Z352 u69 69) 71)⟩,⟨Z1235,(R Z4823 u8 8),Z1235,Z1235⟩,⟨(R u74 Z2150 74),Z5463,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2887,(R Z6606 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R Z643 u5 5),Z3860,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1403 27),Z4957,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2355 u38 38),(R Z5728 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u44 Z3072 44),Z6827,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z818 80),Z4248,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1549,Z5129,Z1549,Z1549⟩,⟨Z2541,Z5966,Z2541,Z2541⟩,⟨Z3241,(R Z7011 u104 104),Z3241,Z3241⟩⟩,⟨⟨(R u82 Z1029 82),(R Z4584 u36 36),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),(R Z5330 u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨Z2690,Z6276,Z2690,Z2690⟩,⟨Z3378,Z7646,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,Z7651,(R u1 Z6 1)⟩,⟨Z1034,(R Z4608 u56 56),Z1034,Z1034⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z5338,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2696,Z6288,Z2696,Z2696⟩⟩,⟨⟨(R u71 Z385 71),Z3661,(R Z7804 u104 104),(R u71 Z385 71)⟩,⟨Z1241,(R Z4842 u8 8),Z1241,Z1241⟩,⟨(R u74 Z2163 74),(R (R Z5469 u36 36) u56 56),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2896,(R Z6611 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R Z668 u69 69),Z3873,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1424 91),Z4967,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,(R Z5749 u56 56),Z2367,Z2367⟩,⟨(R Z3101 u108 108),Z6834,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z823 80),Z4272,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u27 Z1558 27),(R Z5149 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2553,Z5990,Z2553,Z2553⟩,⟨Z3257,Z7022,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3515,Z7684,(R u35 (R u1 Z103 1) 35)⟩,⟨(R u21 Z1104 21),(R Z4680 u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1896 101),Z5364,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,Z6488,Z2753,Z2753⟩⟩,⟨⟨(R u74 Z491 74),Z3743,Z7836,(R u74 Z491 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4865 u8 8) u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2230 44),(R Z5504 u56 56),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2934 121),(R Z6628 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z704 74),(R Z3992 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1494 u85 85),Z5026,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2394,(R (R Z5784 u36 36) u56 56),Z2394,Z2394⟩,⟨(R u121 Z3142 121),(R Z6861 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u82 Z918 82),Z4352,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u91 Z1597 91),Z5177,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2580 82),Z6026,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3283,(R Z7335 u104 104),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z187,Z3570,(R Z7711 u104 104),Z187⟩,⟨(R Z1145 u85 85),(R Z4759 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z5390,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨Z2800,Z6522,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z541 91),Z3787,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1364 27),(R Z4887 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2296 37),Z5591,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2952 57),Z6715,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),Z4064,(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨Z1511,Z5060,Z1511,Z1511⟩,⟨Z2433,(R Z5828 u56 56),Z2433,Z2433⟩,⟨Z3181,Z6927,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z970 91),Z4464,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1643,Z5241,Z1643,Z1643⟩,⟨Z2621,Z6080,Z2621,Z2621⟩,⟨Z3306,Z7357,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3615,(R Z7746 u104 104),(R (R Z296 u66 66) u69 69)⟩,⟨Z1212,(R (R Z4795 u8 8) u56 56),Z1212,Z1212⟩,⟨(R Z2086 u33 33),Z5430,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2841,Z6550,Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z3825,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨(R u91 Z1391 91),Z4916,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2336,(R Z5669 u36 36),Z2336,Z2336⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6774,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z806 80),Z4164,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1537,Z5086,Z1537,Z1537⟩,⟨(R u80 Z2477 80),(R Z5863 u56 56),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3206,Z6988,Z3206,Z3206⟩⟩,⟨⟨Z1014,(R Z4540 u56 56),Z1014,Z1014⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z5305,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2678,Z6250,Z2678,Z2678⟩,⟨Z3339,Z7392,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3447,(R Z7664 u104 104),(R u65 Z25 65)⟩,⟨(R u21 Z1046 21),Z4632,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5347,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2700,Z6456,Z2700,Z2700⟩⟩,⟨⟨(R u80 Z393 80),Z3668,(R Z7808 u104 104),(R u80 Z393 80)⟩,⟨Z1245,(R Z4846 u8 8),Z1245,Z1245⟩,⟨(R u44 (R u35 Z2175 35) 44),Z5474,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R Z2906 u104 104),(R Z6616 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z679,Z3879,Z679,Z679⟩,⟨(R u91 Z1428 91),Z4986,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2375,(R Z5762 u36 36),Z2375,Z2375⟩,⟨(R u57 Z3106 57),Z6838,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z827 80),Z4288,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u27 Z1566 27),(R Z5154 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2564 u18 18),(R Z5999 u104 104),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3262,Z7026,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,(R Z7689 u104 104),(R u65 Z117 65)⟩,⟨Z1111,(R Z4696 u56 56),Z1111,Z1111⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5372,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6494,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z501 74),Z3750,Z7845,(R u74 Z501 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4872 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2239 44),Z5508,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2939 121),Z6662,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z4008 u8 8),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨(R Z1499 u85 85),Z5036,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2403,Z5789,Z2403,Z2403⟩,⟨(R u121 Z3150 121),Z6871,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u82 Z927 82),Z4368,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1617,(R Z5187 u56 56),Z1617,Z1617⟩,⟨Z2584,Z6056,Z2584,Z2584⟩,⟨Z3292,Z7340,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3577,Z7722,(R Z191 u66 66)⟩,⟨(R u71 Z1180 71),(R Z4765 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z5401,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2804,Z6529,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z554 91),Z3799,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1378 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),(R Z5612 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2956 57),(R Z6723 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4088,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1516,Z5067,Z1516,Z1516⟩,⟨Z2437,(R Z5839 u56 56),Z2437,Z2437⟩,⟨Z3193,Z6971,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z979 91),Z4480,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u80 Z1648 80),Z5255,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2644 u99 99),Z6088,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3310,(R Z7371 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3632,Z7756,(R u71 Z332 71)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4805 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u121 Z2106 121),Z5443,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2853,Z6558,Z2853,Z2853⟩⟩,⟨⟨Z621,Z3837,Z621,Z621⟩,⟨(R u27 Z1396 27),Z4932,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2345,Z5687,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6778,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4188,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1542,Z5099,Z1542,Z1542⟩,⟨(R u57 Z2497 57),(R Z5870 u56 56),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3210,Z6995,Z3210,Z3210⟩⟩,⟨⟨(R u82 Z1019 82),(R Z4556 u36 36),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1755,Z5314,Z1755,Z1755⟩,⟨Z2683,Z6255,Z2683,Z2683⟩,⟨Z3353,Z7637,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3458,Z7674,(R u65 Z32 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4648,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1885 37),Z5352,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6472,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z429 u10 10),Z3691,(R Z7812 u104 104),(R Z429 u10 10)⟩,⟨Z1250,(R Z4856 u8 8),Z1250,Z1250⟩,⟨(R (R Z2217 u99 99) u108 108),Z5481,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R Z2910 u104 104),(R Z6620 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z3883,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1447,Z4997,Z1447,Z1447⟩,⟨Z2379,(R Z5771 u36 36),Z2379,Z2379⟩,⟨(R u57 Z3116 57),Z6844,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4304,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1580 91),Z5162,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2568,Z6010,Z2568,Z2568⟩,⟨Z3267,Z7031,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3548,Z7694,(R Z162 u8 8)⟩,⟨(R u82 Z1134 82),(R Z4712 u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1939 101),(R Z5377 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2781,(R Z6502 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3763,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u82 Z1344 82),(R Z4878 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z5546 u36 36),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2943 121),Z6680,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4024 u8 8),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1503,Z5044,Z1503,Z1503⟩,⟨Z2415,(R Z5807 u56 56),Z2415,Z2415⟩,⟨Z3166,Z6876,Z3166,Z3166⟩⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z4408 u56 56),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R Z1629 u16 16),Z5201,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2588,Z6064,Z2588,Z2588⟩,⟨Z3297,Z7347,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3593,Z7726,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u71 Z1184 71),(R Z4776 u8 8),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5409,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2824,(R Z6537 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z560,Z3814,Z560,Z560⟩,⟨(R u91 Z1382 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),(R Z5628 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2976 121),Z6728,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4112,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1521,Z5075,Z1521,Z1521⟩,⟨Z2443,(R Z5847 u56 56),Z2443,Z2443⟩,⟨Z3198,Z6977,Z3198,Z3198⟩⟩,⟨⟨Z989,Z4508,Z989,Z989⟩,⟨(R u80 Z1652 80),(R Z5288 u56 56),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2649,Z6092,Z2649,Z2649⟩,⟨Z3314,(R Z7375 u104 104),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),Z3639,Z7761,(R u71 (R Z348 u69 69) 71)⟩,⟨Z1231,(R Z4810 u8 8),Z1231,Z1231⟩,⟨(R u44 Z2128 44),(R Z5460 u56 56),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2857,Z6566,Z2857,Z2857⟩⟩,⟨⟨(R Z639 u5 5),Z3854,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1400 27),Z4945,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2352,(R Z5703 u56 56),Z2352,Z2352⟩,⟨Z3052,Z6823,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z815 80),Z4228,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1546,Z5120,Z1546,Z1546⟩,⟨(R u121 Z2525 121),Z5954,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3234,Z6999,Z3234,Z3234⟩⟩,⟨⟨(R u82 Z1026 82),(R Z4572 u36 36),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1763 u66 66),Z5327,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2687,Z6270,Z2687,Z2687⟩,⟨Z3373,Z7641,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3508,Z7679,(R u1 Z39 1)⟩,⟨(R u21 Z1097 21),Z4664,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1891 101),Z5360,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),Z6480,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u65 Z443 65),Z3697,(R Z7816 u104 104),(R u65 Z443 65)⟩,⟨Z1254,(R (R Z4861 u8 8) u36 36),Z1254,Z1254⟩,⟨(R u44 Z2224 44),(R Z5490 u56 56),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2930 121),(R Z6624 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z3976 u8 8),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1470,(R Z5014 u36 36),Z1470,Z1470⟩,⟨Z2386,(R Z5776 u36 36),Z2386,Z2386⟩,⟨(R u121 Z3132 121),(R Z6857 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u82 Z910 82),Z4328,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1590 91),Z5171,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2574 82),Z6018,(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3274,Z7035,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3564,(R Z7707 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨(R u82 Z1138 82),Z4728,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1958,(R Z5381 u36 36),Z1958,Z1958⟩,⟨Z2792,Z6512,Z2792,Z2792⟩⟩,⟨⟨(R u27 Z518 27),Z3780,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u82 Z1351 82),(R Z4883 u8 8),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u37 Z2281 37),Z5578,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2947 57),Z6696,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z717,(R Z4044 u8 8),Z717,Z717⟩,⟨Z1507,Z5049,Z1507,Z1507⟩,⟨Z2429,Z5818,Z2429,Z2429⟩,⟨Z3175,Z6920,Z3175,Z3175⟩⟩,⟨⟨(R u27 Z945 27),Z4428,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u80 Z1635 80),Z5215,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u35 Z2604 35),(R Z6072 u104 104),(R u35 Z2604 35),(R u35 Z2604 35)⟩,⟨Z3302,Z7351,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z289,Z3602,(R Z7742 u104 104),Z289⟩,⟨Z1201,(R Z4783 u8 8),Z1201,Z1201⟩,⟨(R u57 Z2067 57),Z5416,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2834,Z6545,Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z3820,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R u91 Z1387 91),Z4904,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,(R Z5664 u36 36),Z2329,Z2329⟩,⟨(R u121 Z2980 121),Z6768,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u71 Z768 71),Z4148,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1528,Z5079,Z1528,Z1528⟩,⟨(R u44 Z2452 44),(R Z5853 u56 56),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3202,Z6981,Z3202,Z3202⟩⟩,⟨⟨(R Z1010 u18 18),Z4524,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5296,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6098,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3321,Z7385,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 Z380 71),Z3645,Z7766,(R u71 Z380 71)⟩,⟨Z1236,(R Z4826 u8 8),Z1236,Z1236⟩,⟨(R u74 Z2152 74),(R Z5464 u36 36),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2889,(R Z6607 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R Z644 u5 5),Z3861,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1404 27),Z4958,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2356,(R Z5734 u56 56),Z2356,Z2356⟩,⟨Z3074,Z6828,Z3074,Z3074⟩⟩,⟨⟨(R u80 Z819 80),Z4252,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1550,Z5131,Z1550,Z1550⟩,⟨Z2542,Z5968,Z2542,Z2542⟩,⟨Z3245,(R Z7012 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u82 Z1030 82),(R Z4588 u36 36),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z5333,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨Z2691,Z6280,Z2691,Z2691⟩,⟨Z3380,Z7647,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R Z7661 u104 104),(R u1 Z10 1)⟩,⟨Z1035,Z4612,Z1035,Z1035⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z5340,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2697,Z6450,Z2697,Z2697⟩⟩,⟨⟨(R u80 (R u71 Z387 71) 80),Z3663,(R Z7805 u104 104),(R u80 (R u71 Z387 71) 80)⟩,⟨Z1242,(R Z4843 u8 8),Z1242,Z1242⟩,⟨(R Z2164 u108 108),(R Z5470 u36 36),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2898,(R Z6612 u104 104),Z2898,Z2898⟩⟩,⟨⟨(R Z669 u69 69),Z3874,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1425 91),Z4979,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,Z5752,Z2368,Z2368⟩,⟨(R Z3102 u108 108),Z6835,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z824 80),(R Z4276 u36 36),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u27 Z1559 27),(R Z5150 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2558,Z5992,Z2558,Z2558⟩,⟨Z3258,Z7023,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3517,Z7685,(R u35 (R u1 Z104 1) 35)⟩,⟨(R u21 Z1105 21),Z4684,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1898 101),Z5366,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2758,Z6490,Z2758,Z2758⟩⟩,⟨⟨(R u74 Z495 74),Z3745,Z7837,(R u74 Z495 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4866 u8 8) u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2233 44),(R Z5505 u56 56),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2935 121),Z6654,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z705,(R Z3996 u8 8),Z705,Z705⟩,⟨(R Z1495 u85 85),Z5029,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2395,(R (R Z5785 u36 36) u56 56),Z2395,Z2395⟩,⟨(R u121 Z3143 121),(R Z6862 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u82 Z920 82),(R Z4356 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u91 Z1598 91),Z5178,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2581,Z6038,Z2581,Z2581⟩,⟨(R Z3285 u56 56),Z7337,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3572,Z7718,(R Z188 u66 66)⟩,⟨Z1148,(R Z4760 u8 8),Z1148,Z1148⟩,⟨(R u37 (R u35 Z1970 35) 37),Z5394,(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨Z2801,Z6524,Z2801,Z2801⟩⟩,⟨⟨(R u91 Z544 91),Z3789,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1365 27),(R Z4888 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2299,Z5595,Z2299,Z2299⟩,⟨(R u57 Z2953 57),Z6719,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4076,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1512,Z5061,Z1512,Z1512⟩,⟨Z2434,(R Z5832 u56 56),Z2434,Z2434⟩,⟨Z3183,Z6928,Z3183,Z3183⟩⟩,⟨⟨(R u91 Z971 91),Z4468,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u80 Z1644 80),Z5244,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2627,Z6082,Z2627,Z2627⟩,⟨Z3307,Z7358,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3616,(R Z7747 u104 104),(R Z297 u69 69)⟩,⟨(R Z1223 u56 56),(R Z4796 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u121 Z2093 121),Z5431,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2847,Z6552,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z605 74),Z3830,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1393 91),Z4921,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2339,(R Z5670 u36 36),Z2339,Z2339⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6775,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4176 u56 56),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1539,Z5090,Z1539,Z1539⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5864 u56 56),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3207,Z6989,Z3207,Z3207⟩⟩,⟨⟨(R Z1015 u18 18),Z4544,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1749,(R Z5309 u56 56),Z1749,Z1749⟩,⟨Z2679,Z6251,Z2679,Z2679⟩,⟨Z3341,Z7395,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3449,(R Z7665 u104 104),(R u65 Z26 65)⟩,⟨(R u21 Z1051 21),(R Z4636 u56 56),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5349,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u37 Z2703 37),(R Z6462 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u80 Z396 80),Z3670,(R Z7809 u104 104),(R u80 Z396 80)⟩,⟨Z1246,(R Z4848 u8 8),Z1246,Z1246⟩,⟨(R u35 Z2181 35),Z5476,(R u35 Z2181 35),(R u35 Z2181 35)⟩,⟨Z2907,(R Z6617 u104 104),Z2907,Z2907⟩⟩,⟨⟨Z680,Z3880,Z680,Z680⟩,⟨(R u91 Z1429 91),Z4994,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2376,(R Z5763 u36 36),Z2376,Z2376⟩,⟨(R u57 Z3110 57),(R Z6840 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 Z828 80),Z4292,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u27 Z1570 27),(R Z5155 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2565 u18 18),(R Z6000 u104 104),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3263,Z7027,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3525,Z7691,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,Z4700,Z1115,Z1115⟩,⟨(R u101 Z1936 101),(R Z5373 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6495,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u74 Z504 74),Z3752,Z7851,(R u74 Z504 74)⟩,⟨Z1307,(R Z4874 u8 8),Z1307,Z1307⟩,⟨(R u44 Z2242 44),Z5516,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2940 121),Z6664,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),(R (R Z4012 u8 8) u36 36),(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1500,Z5037,Z1500,Z1500⟩,⟨Z2404,(R Z5792 u56 56),Z2404,Z2404⟩,⟨Z3155,Z6872,Z3155,Z3155⟩⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4380,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨Z1621,(R Z5188 u56 56),Z1621,Z1621⟩,⟨(R u82 Z2585 82),Z6058,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3293,Z7342,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3578,Z7723,(R Z193 u66 66)⟩,⟨Z1181,(R Z4766 u8 8),Z1181,Z1181⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5404 u56 56),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2805,Z6530,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z555 91),Z3810,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1379 91),(R Z4895 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),(R (R Z5613 u36 36) u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2973 121),Z6725,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u80 (R u71 Z755 71) 80),Z4096,(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨Z1518,Z5070,Z1518,Z1518⟩,⟨Z2438,(R Z5843 u56 56),Z2438,Z2438⟩,⟨Z3194,Z6972,Z3194,Z3194⟩⟩,⟨⟨(R u91 Z980 91),Z4488,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u80 Z1649 80),(R (R Z5273 u36 36) u56 56),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2645 u99 99),Z6089,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3311,(R Z7372 u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3633,Z7757,(R u71 Z334 71)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4806 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2117,(R Z5444 u36 36),Z2117,Z2117⟩,⟨Z2854,Z6560,Z2854,Z2854⟩⟩,⟨⟨Z625,Z3839,Z625,Z625⟩,⟨(R u27 Z1397 27),Z4935,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2348,Z5688,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6818,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z811 80),Z4192,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1543,Z5100,Z1543,Z1543⟩,⟨(R u57 Z2499 57),(R Z5871 u56 56),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3211,Z6996,Z3211,Z3211⟩⟩,⟨⟨Z1021,(R Z4560 u36 36),Z1021,Z1021⟩,⟨(R Z1760 u66 66),Z5315,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2684,Z6256,Z2684,Z2684⟩,⟨Z3357,Z7638,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3460,Z7675,(R u65 Z33 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4652,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R Z5353 u36 36),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6474,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3692,(R Z7813 u104 104),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1251,(R Z4857 u8 8),Z1251,Z1251⟩,⟨(R Z2219 u108 108),(R Z5484 u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R Z2911 u104 104),(R Z6621 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z3886,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u21 Z1455 21),Z4999,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2380,(R Z5772 u36 36),Z2380,Z2380⟩,⟨(R u57 Z3117 57),Z6845,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4308,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1584 91),Z5165,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2570,Z6012,Z2570,Z2570⟩,⟨Z3268,Z7032,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3550,Z7695,(R (R Z163 u8 8) u36 36)⟩,⟨Z1135,(R Z4716 u56 56),Z1135,Z1135⟩,⟨(R u101 Z1940 101),(R (R Z5378 u36 36) u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2784,(R Z6503 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3775,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u74 Z1345 74),(R (R Z4879 u8 8) u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5548 u36 36),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2944 121),Z6686,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4032 u8 8),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1504,Z5045,Z1504,Z1504⟩,⟨Z2418,Z5809,Z2418,Z2418⟩,⟨Z3172,Z6879,Z3172,Z3172⟩⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4412,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R Z1630 u16 16),Z5205,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2594,(R Z6069 u104 104),Z2594,Z2594⟩,⟨Z3298,Z7348,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3595,Z7727,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u71 Z1193 71),(R Z4777 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5412 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2827 u56 56),(R Z6538 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z565,Z3816,Z565,Z565⟩,⟨(R u91 Z1383 91),(R Z4901 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),Z5644,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2977 121),Z6729,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4116,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1524,Z5076,Z1524,Z1524⟩,⟨(R u44 Z2446 44),(R Z5848 u56 56),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3199,Z6978,Z3199,Z3199⟩⟩,⟨⟨Z995,Z4512,Z995,Z995⟩,⟨Z1654,Z5292,Z1654,Z1654⟩,⟨Z2651,Z6093,Z2651,Z2651⟩,⟨Z3315,(R Z7376 u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),Z3641,Z7763,(R u71 (R Z349 u69 69) 71)⟩,⟨Z1232,(R Z4812 u8 8),Z1232,Z1232⟩,⟨(R u44 Z2131 44),Z5461,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2858,Z6568,Z2858,Z2858⟩⟩,⟨⟨(R Z640 u5 5),Z3858,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1401 27),Z4947,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2353 u38 38),(R Z5712 u36 36),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u44 Z3066 44),Z6824,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z816 80),(R Z4240 u56 56),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1547,Z5122,Z1547,Z1547⟩,⟨(R u121 Z2529 121),Z5955,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3236,Z7000,Z3236,Z3236⟩⟩,⟨⟨(R u82 Z1027 82),(R (R Z4576 u36 36) u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u35 Z1782 35),Z5328,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨Z2688,Z6272,Z2688,Z2688⟩,⟨Z3375,Z7642,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3509,Z7680,(R u1 Z42 1)⟩,⟨(R u21 Z1098 21),Z4668,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1892 101),Z5361,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2738 101),Z6482,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3727,(R Z7817 u104 104),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4862 u8 8) u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2226 44),Z5491,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2931 121),(R Z6625 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z701 80),(R Z3980 u8 8),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1476,(R Z5018 u36 36),Z1476,Z1476⟩,⟨Z2388,(R (R Z5779 u36 36) u56 56),Z2388,Z2388⟩,⟨(R u121 Z3136 121),(R Z6858 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u82 Z911 82),(R Z4332 u36 36),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u91 Z1591 91),Z5172,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2577 82),Z6020,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3276,Z7036,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3566,(R Z7708 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨(R u82 Z1139 82),Z4732,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u37 (R u35 Z1959 35) 37),Z5382,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,⟨Z2794,Z6514,Z2794,Z2794⟩⟩,⟨⟨(R u27 Z522 27),Z3783,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u74 Z1352 74),(R Z4884 u8 8),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z2285 37),Z5579,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2948 57),Z6700,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,(R Z4048 u8 8),Z724,Z724⟩,⟨Z1508,(R Z5052 u56 56),Z1508,Z1508⟩,⟨Z2430,(R Z5819 u56 56),Z2430,Z2430⟩,⟨Z3178,Z6922,Z3178,Z3178⟩⟩,⟨⟨(R u27 Z954 27),(R Z4432 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u80 Z1640 80),Z5221,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u35 Z2606 35),Z6077,(R u35 Z2606 35),(R u35 Z2606 35)⟩,⟨Z3303,Z7352,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z293,Z3603,(R Z7743 u104 104),Z293⟩,⟨Z1202,(R Z4787 u8 8),Z1202,Z1202⟩,⟨(R u57 Z2070 57),Z5417,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2837,Z6546,Z2837,Z2837⟩⟩,⟨⟨(R u74 Z593 74),Z3821,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1388 91),Z4905,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2332,(R Z5665 u36 36),Z2332,Z2332⟩,⟨(R u121 Z2981 121),Z6769,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u71 Z770 71),(R Z4152 u36 36),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1532,Z5081,Z1532,Z1532⟩,⟨Z2464,Z5854,Z2464,Z2464⟩,⟨Z3203,Z6982,Z3203,Z3203⟩⟩,⟨⟨(R Z1011 u18 18),Z4528,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1712,Z5300,Z1712,Z1712⟩,⟨Z2674,Z6100,Z2674,Z2674⟩,⟨Z3322,Z7386,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u80 (R u71 Z381 71) 80),Z3647,Z7767,(R u80 (R u71 Z381 71) 80)⟩,⟨Z1237,(R (R Z4828 u8 8) u36 36),Z1237,Z1237⟩,⟨Z2160,(R Z5465 u36 36),Z2160,Z2160⟩,⟨Z2890,(R Z6608 u104 104),Z2890,Z2890⟩⟩,⟨⟨Z647,Z3864,Z647,Z647⟩,⟨(R u91 Z1421 91),Z4959,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2361,Z5735,Z2361,Z2361⟩,⟨Z3096,Z6829,Z3096,Z3096⟩⟩,⟨⟨(R u80 Z820 80),Z4256,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1551,Z5135,Z1551,Z1551⟩,⟨Z2544,Z5982,Z2544,Z2544⟩,⟨Z3246,(R Z7013 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u82 Z1031 82),Z4592,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R u35 (R Z1789 u33 33) 35) u36 36),Z5334,(R (R u35 (R Z1789 u33 33) 35) u36 36),(R (R u35 (R Z1789 u33 33) 35) u36 36)⟩,⟨Z2692,Z6282,Z2692,Z2692⟩,⟨Z3401,Z7648,Z3401,Z3401⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35501 ok35501)
